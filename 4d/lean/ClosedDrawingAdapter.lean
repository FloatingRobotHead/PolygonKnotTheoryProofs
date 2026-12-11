import ClosedVisitModel
import GlobalDrawingValue
namespace KnotRemanence.Oriented.PullValue
open GPVPositionedWord GPVPositionedWord.Weight GPVPositionedWord.BackwardSplit BackwardValue Set
open scoped ContDiff
noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] {B : DiagramData A} {K : Curve}
abbrev Present (B : DiagramData A) := {a : A // B.present a = true}

private def relabeledVisit (M : ClosedVisitModel B K) (j : Fin (Fintype.card (Present B)) × Bool) :=
  let a := (Fintype.equivFin (Present B)).symm j.1
  M.visit (a, j.2 ^^ flipBit B a.val)

/-- The two visits acquire their based first/second names while the spatial curve
and its parametrization are kept. -/
private def basedShadow (M : ClosedVisitModel B K) : OneHole.PeriodicShadow (Fintype.card (Present B)) := by
  let e := (Fintype.equivFin (Present B)).symm
  let sw (i : Fin (Fintype.card (Present B))) := flipBit B (e i).val
  refine ⟨pullProjection ∘ M.f,fun t => congrArg pullProjection (M.periodic t),?_,M.regular,
    relabeledVisit M,fun _ => M.inside _,?_,?_,?_,?_⟩
  · exact ((by unfold pullProjection; fun_prop : ContDiff ℝ ∞ pullProjection).comp M.smooth)
  · rintro ⟨i,b⟩ ⟨j,c⟩ h
    obtain ⟨idx,bits⟩ := Prod.mk.inj (M.distinct h)
    obtain rfl : i=j := e.injective idx
    have bits' : (b ^^ sw i) = (c ^^ sw i) := bits
    exact Prod.ext rfl (by cases h : sw i <;> simp_all)
  · intro j
    change pullProjection (M.f (M.visit (e j,false ^^ sw j))) = pullProjection (M.f (M.visit (e j,true ^^ sw j)))
    cases h : sw j
    · exact M.pair _
    · exact (M.pair _).symm
  · intro j
    change pullPlaneDet (deriv _ (M.visit (e j,false ^^ sw j))) (deriv _ (M.visit (e j,true ^^ sw j))) ≠ 0
    cases h : sw j
    · exact M.nonzero _
    · intro eq; apply M.nonzero (e j)
      change pullPlaneDet (deriv (pullProjection ∘ M.f) (M.visit (e j,true))) (deriv _ (M.visit (e j,false))) = 0 at eq
      unfold pullPlaneDet at *; nlinarith
  · intro s hs t ht ne eq
    obtain ⟨a,b,h₁,h₂⟩ := M.complete s hs t ht ne eq
    refine ⟨e.symm a,b ^^ flipBit B a.val,?_,?_⟩ <;>
      change _ = M.visit (e (e.symm a), _ ^^ sw (e.symm a)) <;>
      simp only [sw,e.apply_symm_apply] <;> cases hb : flipBit B a.val <;> cases b <;> assumption

/-- A literal periodic representative of a closed polygon, with all its signed
visits, realizes the polygon's value in the same relation used by the reducer. -/
theorem closed_model_drawing {G : Type*} [AddCommGroup G] (v : Curve → G) (inv : Invariant v)
    (M : ClosedVisitModel B K) {X : Node} (E : Encodes X B) :
    DrawingValue v X (extended (fun J => v J-v unknot) K) := by
  let n := Fintype.card (Present B)
  let e : Fin n ≃ Present B := (Fintype.equivFin (Present B)).symm
  let S := basedShadow M
  let W := X.1.1
  let sw (j : Fin n) := flipBit B (e j).val
  have active (j : Fin n) : (e j).val ∈ B.activeArrows :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(e j).property⟩
  have arrows (j : Fin n) : E.label (e j).val ∈ W.arrows := E.arrows ▸ Finset.mem_image_of_mem _ (active j)
  let J : Fin n ≃ W.ActiveLabel := Equiv.ofBijective
    (fun j => (⟨E.label (e j).val, Finset.mem_union_left _ (arrows j)⟩ : W.ActiveLabel))
    ⟨fun i j eq => e.injective (Subtype.ext (E.label.injective (congrArg Subtype.val eq))),by
      intro j
      have carrier : W.arrows ∪ W.chordLabels = B.activeArrows.image E.label := by
        change X.1.1.arrows ∪ X.1.1.chordLabels = _
        rw [E.pure,Finset.union_empty,E.arrows]
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (carrier.subset j.property)
      let b : Present B := ⟨a,(Finset.mem_filter.mp ha).2⟩
      refine ⟨e.symm b,Subtype.ext ?_⟩
      change E.label (e (e.symm b)).val = j.val
      simpa [b] using eq⟩
  have order (i j : Fin n) (u w : Bool) :
      W.pos ((J i).val,u) < W.pos ((J j).val,w) ↔ S.visit (i,u) < S.visit (j,w) := by
    have ord := M.before (e i,u ^^ sw i) (e j,w ^^ sw j)
    dsimp only at ord
    rw [← E.before _ (active i) _ (active j) u w] at ord
    change X.1.1.pos (E.label (e i).val,u) < X.1.1.pos (E.label (e j).val,w) ↔ M.visit (e i,u ^^ sw i) < M.visit (e j,w ^^ sw j)
    simpa only [decide_eq_true_eq] using ord
  have mark (j : Fin n) : (W.mixed X.2).mark (J j) =
      some (.arrow (W.forward (J j).val) (X.2 (J j).val)) := by
    change (if _ then _ else _) = _
    exact ite_eq_left (arrows j)
  let H (t : ℝ) := M.f t 2
  let gap (i : Present B) := H (M.visit (i,false))-H (M.visit (i,true))
  let det (i : Present B) := pullPlaneDet (deriv (pullProjection ∘ M.f) (M.visit (i,false)))
    (deriv (pullProjection ∘ M.f) (M.visit (i,true)))
  have nz (i : Present B) : gap i ≠ 0 := by
    intro z
    have he := sub_eq_zero.mp z
    have p := M.pair i
    have eq : M.f (M.visit (i,false)) = M.f (M.visit (i,true)) := by
      rw [←pullPoint_of_pullProjection (M.f (M.visit (i,false))), ←pullPoint_of_pullProjection (M.f (M.visit (i,true)))]
      rw [p,show M.f (M.visit (i,false)) 2 = M.f (M.visit (i,true)) 2 from he]
    exact Bool.false_ne_true (congrArg Prod.snd (M.distinct (M.embedding (M.inside _) (M.inside _) eq)))
  have dir (j : Fin n) : W.forward (J j).val = ((decide (0 < gap (e j))) ^^ sw j) :=
    (E.dir _ (active j)).trans (congrArg (fun b => b ^^ sw j) (M.direction (e j)))
  have delta (j : Fin n) : detBit S j = ((decide (0 < det (e j))) ^^ sw j) := by
    change decide (0 < pullPlaneDet (deriv (pullProjection ∘ M.f) (M.visit (e j,false ^^ sw j))) (deriv (pullProjection ∘ M.f) (M.visit (e j,true ^^ sw j)))) = _
    cases h : sw j
    · simp [det]
    · have skew : pullPlaneDet (deriv (pullProjection ∘ M.f) (M.visit (e j,true)))
          (deriv (pullProjection ∘ M.f) (M.visit (e j,false))) = -det (e j) := by
        unfold det pullPlaneDet; ring
      simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,skew]
      have negRule (a : ℝ) (h : a ≠ 0) : decide (0 < -a) = (decide (0<a) ^^ true) := by
        rcases lt_or_gt_of_ne h with hn|hp
        · simp [hn,not_lt_of_gt hn]
        · simp [hp,not_lt_of_gt hp]
      exact negRule _ (M.nonzero _)
  have display : Display W X.2 S J.symm := by
    constructor
    · intro i j u w; simpa using order (J.symm i) (J.symm j) u w
    · intro k; obtain ⟨j,rfl⟩ := J.surjective k
      rw [J.symm_apply_apply,mark]
      change X.2 (E.label (e j).val) = (W.forward (J j).val == detBit S j)
      rw [E.sign _ (active j),M.sign,dir,delta]
      change decide (0 < gap (e j)*det (e j)) = _
      have rule (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (b : Bool) :
          decide (0 < x*y) = ((decide (0 < x) ^^ b) == (decide (0 < y) ^^ b)) := by
        rcases lt_or_gt_of_ne hx with xneg|xpos <;> rcases lt_or_gt_of_ne hy with yneg|ypos <;>
          cases b <;> simp [*, mul_pos_iff, not_lt_of_gt]
      exact rule _ _ (nz _) (M.nonzero _) _
  refine ⟨⟨n,S,J.symm,display⟩,?_⟩
  let b := heightBits S J.symm (W.mixed X.2)
  have fit : fits S b H := by
    intro j
    have early := (order j j false true).mp (X.1.property.2.2 _ (Or.inl (arrows j)))
    have bit : b j = W.forward (J j).val := by
      unfold b heightBits rawBit
      rw [ite_eq_left early,Equiv.symm_symm,mark]; rfl
    rw [bit,dir]
    change (if (decide (0 < gap (e j)) ^^ sw j) then
      H (M.visit (e j,true ^^ sw j)) < H (M.visit (e j,false ^^ sw j))
      else H (M.visit (e j,false ^^ sw j)) < H (M.visit (e j,true ^^ sw j)))
    rcases lt_or_gt_of_ne (nz (e j)) with hn|hp
    · cases sw j <;> simp [not_lt_of_gt hn] <;> exact sub_neg.mp hn
    · cases sw j <;> simp [hp] <;> exact sub_pos.mp hp
  have ch := canonical_height S b H ((continuous_apply 2).comp M.smooth.continuous)
    (fun t => congrArg (fun p : PullSpace => p 2) (M.periodic t)) fit
  have shape : xyz S H = M.f := funext fun t => pullPoint_of_pullProjection _
  rw [shape] at ch
  have centered : Invariant (fun J => v J-v unknot) :=
    fun K J emb eq => congrArg (fun z => z-v unknot) (inv K J emb eq)
  have empty : (W.mixed X.2).chords = ∅ := Finset.card_eq_zero.mp
    ((mixed_chord_count W X.1.property X.2).trans (by rw [show W.chordLabels = ∅ from E.pure]; rfl))
  change wordValue W _ W X.2 = _
  unfold wordValue resolveAll
  rw [readOn_self,empty,Finset.toList_empty]
  exact (extended_ambient _ centered ch).symm.trans (extended_same _ centered M.same)

#print axioms closed_model_drawing
end
end KnotRemanence.Oriented.PullValue
