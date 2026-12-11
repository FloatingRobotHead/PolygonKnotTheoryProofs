import TrexagonCompat
import ExteriorCapCoordinates

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology
noncomputable section

noncomputable def BelowOnFibers (L U : Set XYZ) : Prop :=
  ∀ p ∈ L, ∀ q ∈ U, p.2=q.2 → p.1<q.1

private theorem uniform_order {L U : Set XYZ} (lc : IsCompact L) (uc : IsCompact U)
    (ordered : BelowOnFibers L U) :
    ∃ δ > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ p ∈ L, ∀ q ∈ U,
      p.1+δ ≤ q.1+M*dist p.2 q.2 := by
  let K := L ×ˢ U
  have kc : IsCompact K := lc.prod uc
  let gap (s : XYZ × XYZ) := max (s.2.1-s.1.1) (dist s.1.2 s.2.2)
  have cg : Continuous gap := by unfold gap; fun_prop
  have pos (s) (hs : s ∈ K) : 0 < gap s := by
    by_cases eq : s.1.2=s.2.2
    · exact lt_of_lt_of_le (sub_pos.mpr (ordered _ hs.1 _ hs.2 eq)) (le_max_left _ _)
    · exact lt_of_lt_of_le (dist_pos.mpr eq) (le_max_right _ _)
  obtain ⟨δ,dp,all⟩ := kc.exists_forall_le' cg.continuousOn pos
  obtain ⟨B,bp,bd⟩ := (kc.image (show Continuous (fun s : XYZ × XYZ => s.1.1-s.2.1) by fun_prop)).isBounded.subset_ball_lt 0 (0:ℝ)
  let M := (B+δ)/δ
  have mp : 0 ≤ M := div_nonneg (by linarith) dp.le
  refine ⟨δ,dp,M,mp,fun p hp q hq => ?_⟩
  have g := all (p,q) ⟨hp,hq⟩
  change δ ≤ max (q.1-p.1) (dist p.2 q.2) at g
  rcases le_max_iff.mp g with separated|far
  · linarith [mul_nonneg mp (dist_nonneg (x:=p.2) (y:=q.2))]
  · have b : |p.1-q.1| < B := by
      simpa [Real.dist_eq] using! (bd (mem_image_of_mem (fun s : XYZ × XYZ => s.1.1-s.2.1)
        (show (p,q) ∈ K from ⟨hp,hq⟩)))
    have prod : M*δ=B+δ := div_mul_cancel₀ _ dp.ne'
    linarith [mul_le_mul_of_nonneg_left far mp,(abs_lt.mp b).2]

private noncomputable def envelope (L : Set XYZ) (M δ : ℝ) (v : Plane) :=
  sSup ((fun p : XYZ => p.1+δ-M*dist p.2 v) '' L)

private theorem envelope_cont {L : Set XYZ} (lc : IsCompact L) (M δ : ℝ) :
    Continuous (envelope L M δ) := by
  have hc : Continuous (fun s : Plane × XYZ => s.2.1+δ-M*dist s.2.2 s.1) := by fun_prop
  have he := lc.continuous_sSup (f := fun (v : Plane) (p : XYZ) => p.1+δ-M*dist p.2 v) hc
  exact he

private theorem envelope_max {L : Set XYZ} (lc : IsCompact L) (ln : L.Nonempty) (M δ : ℝ) (v : Plane) :
    ∃ p ∈ L, envelope L M δ v = p.1+δ-M*dist p.2 v ∧
      ∀ q ∈ L, q.1+δ-M*dist q.2 v ≤ p.1+δ-M*dist p.2 v :=
  lc.exists_sSup_image_eq_and_ge ln (show ContinuousOn (fun p : XYZ => p.1+δ-M*dist p.2 v) L by fun_prop)

noncomputable def anchors : Set XYZ := {0} ×ˢ closedBall (0:Plane) 1

theorem pinned_graph_iff {L U : Set XYZ} (lc : IsCompact L) (uc : IsCompact U)
    (ln : L.Nonempty) :
    (∃ g : Plane → ℝ, Continuous g ∧ (∀ v, ‖v‖ ≤ 1 → g v=0) ∧
      (∀ p∈L, p.1 < g p.2) ∧ ∀ q∈U, g q.2 < q.1) ↔
      BelowOnFibers L U ∧ BelowOnFibers L anchors ∧ BelowOnFibers anchors U := by
  have anch (p : XYZ) : p ∈ anchors ↔ p.1=0 ∧ ‖p.2‖≤1 := by
    change _ ∧ p.2 ∈ closedBall 0 1 ↔ _
    rw [mem_closedBall_zero_iff]; rfl
  constructor
  · rintro ⟨g,_,pin,lower,upper⟩
    refine ⟨fun p hp q hq eq => (lower _ hp).trans (eq ▸ upper _ hq),?_,?_⟩
    · intro p hp q hq eq
      obtain ⟨x,y⟩ := (anch q).mp hq
      simpa [eq,pin _ y,x] using! lower _ hp
    · intro p hp q hq eq
      obtain ⟨x,y⟩ := (anch p).mp hp
      simpa [←eq,pin _ y,x] using! upper _ hq
  · rintro ⟨ord,leftPin,pinRight⟩
    have ac : IsCompact anchors := isCompact_singleton.prod (isCompact_closedBall _ _)
    have an : anchors.Nonempty := ⟨0,(anch 0).mpr ⟨rfl,by simp⟩⟩
    obtain ⟨a,ap,m,mp,h₁⟩ := uniform_order lc uc ord
    obtain ⟨b,bp,n,np,h₂⟩ := uniform_order lc ac leftPin
    obtain ⟨c,cp,k,kp,h₃⟩ := uniform_order ac uc pinRight
    let δ := min a b / 2
    let M := max m n
    have dp : 0 < δ := half_pos (lt_min ap bp)
    have da : δ < a := lt_of_lt_of_le (half_lt_self (lt_min ap bp)) (min_le_left _ _)
    have db : δ < b := lt_of_lt_of_le (half_lt_self (lt_min ap bp)) (min_le_right _ _)
    let g (v) := max (envelope L M δ v) (envelope anchors k 0 v)
    have relate (p q : XYZ) (h : p.1+a ≤ q.1+m*dist p.2 q.2) :
        p.1+δ-M*dist p.2 q.2 < q.1 := by
      linarith [mul_le_mul_of_nonneg_right (le_max_left m n) (dist_nonneg (x:=p.2) (y:=q.2))]
    refine ⟨g,(envelope_cont lc _ _).max (envelope_cont ac _ _),?_,?_,?_⟩
    · intro v hv
      have mem := (anch (0,v)).mpr ⟨rfl,hv⟩
      obtain ⟨p,hp,he,_⟩ := envelope_max lc ln M δ v
      obtain ⟨q,hq,hqv,all⟩ := envelope_max ac an k 0 v
      have ew : envelope anchors k 0 v=0 := by
        have ge := all (0,v) mem
        have qz := ((anch q).mp hq).1
        dsimp only at ge; simp only [dist_self,add_zero,mul_zero,sub_zero,qz] at ge hqv
        linarith [mul_nonneg kp (dist_nonneg (x:=q.2) (y:=v))]
      have pp : p.1+b ≤ 0+n*dist p.2 v := h₂ p hp (0,v) mem
      change max _ _ = 0
      rw [ew,he,max_eq_right]
      linarith [mul_le_mul_of_nonneg_right (le_max_right m n) (dist_nonneg (x:=p.2) (y:=v))]
    · intro p hp
      obtain ⟨q,_,eq,all⟩ := envelope_max lc ln M δ p.2
      have bound := all p hp
      simp only [dist_self,mul_zero,sub_zero] at bound
      exact lt_of_lt_of_le (show p.1 < envelope L M δ p.2 by linarith) (le_max_left _ _)
    · intro q hq
      obtain ⟨p,hp,eq,_⟩ := envelope_max lc ln M δ q.2
      obtain ⟨z,hz,eqz,_⟩ := envelope_max ac an k 0 q.2
      have high := h₃ z hz q hq
      exact max_lt (by rw [eq]; exact relate p q (h₁ p hp q hq)) (by rw [eqz]; linarith)

end
end TrexagonTransfer.MarkedBandBall
