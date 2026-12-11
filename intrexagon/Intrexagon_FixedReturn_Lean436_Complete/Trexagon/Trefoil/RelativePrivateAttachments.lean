import TrexagonCompat
import Trefoil.PrivateCutMotion
import Trefoil.AsymmetricSmoothing

namespace Trefoil.OneHole.Extraction
open Set Metric Filter
open scoped Topology
noncomputable section
open private compact_closed_arc from LoopPersistence

theorem convex_support_motion (F : Space ≃ₜ Space) {U : Set Space} (cv : Convex ℝ U)
    (bounded : Bornology.IsBounded U) {c : Space} (hc : c∈U)
    (fix : ∀ x, x∉U → F x=x) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ x,H 0 x=x) ∧
      H 1=F ∧ ∀ t x, x∉U → H t x=x := by
  let D := Homeomorph.subRight c
  let G := D.symm.trans (F.trans D)
  obtain ⟨r,rp,ball⟩ := bounded.subset_ball_lt 0 c
  have bound (x : Space) : ‖G x-x‖≤2*r := by
    let y := D.symm x
    have eq : G x-x=F y-y := by
      change (F (x+c)-c)-x=F (x+c)-(x+c)
      abel
    rw [eq]
    by_cases inside : y∈U
    · have next : F y∈U := by
        by_contra h
        exact h ((F.injective (fix _ h)).symm ▸ inside)
      have d := dist_triangle (F y) c y
      rw [←dist_eq_norm]
      linarith [mem_ball.mp (ball next),mem_ball.mp (ball inside),dist_comm y c]
    · simp [fix y inside,rp.le]
  obtain ⟨J,cf,ci,jz,jf,formula⟩ := dilation_motion G bound
  let H (t : Time) := D.trans ((J t).trans D.symm)
  have pre : Continuous (fun p : Time × Space => (p.1,D p.2)) :=
    continuous_fst.prodMk (D.continuous.comp continuous_snd)
  refine ⟨H,D.symm.continuous.comp (cf.comp pre),D.symm.continuous.comp (ci.comp pre),?_,?_,?_⟩
  · intro x; change D.symm (J 0 (D x))=x; rw [jz,D.symm_apply_apply]
  · apply Homeomorph.ext; intro x; change D.symm (J 1 (D x))=F x; rw [jf]; simp [G]
  · intro t x away
    change D.symm (J t (D x))=x
    rw [formula]
    by_cases zero : t.val=0
    · simp [zero]
    let y := t.val⁻¹ • (x-c)+c
    have outside : y∉U := by
      intro hy
      have inU := cv hc hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)
      apply away
      convert! inU using 1
      dsimp [y]; rw [smul_add,smul_inv_smul₀ zero]; module
    have stationary : G (t.val⁻¹ • D x)=t.val⁻¹ • D x := by
      change F y-c=_
      rw [fix y outside]
      exact add_sub_cancel_right _ _
    simp [stationary]

private theorem one_relative (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b)
    {R : Set Space} (closed : IsClosed R) (clear : Disjoint (edge (K.curve a) (K.curve b) '' Icc 0 1) R) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x,H 0 x=x) ∧
      H 1 '' closedArc K a b=closedArc K p.1 p.2 ∧ MapsClosureChord (H 1) K a b p.1 p.2 ∧
      ∀ t x, x∈R → H t x=x := by
  let A := K.curve a
  let B := K.curve b
  have seg : edge A B '' Icc 0 1=segment ℝ A B := by
    rw [Tangle.edge_interval A B zero_le_one]; simp [edge]
  rw [show edge (K.curve a) (K.curve b) '' Icc 0 1 = segment ℝ A B from seg] at clear
  have comp : IsCompact (segment ℝ A B) := seg ▸ isCompact_Icc.image (show Continuous (edge A B) by unfold edge; fun_prop)
  obtain ⟨δ,dp,sub⟩ := comp.exists_thickening_subset_open closed.isOpen_compl (disjoint_left.mp clear)
  let U := thickening δ (segment ℝ A B)
  have ub : segment ℝ A B ⊆ U := self_subset_thickening dp _
  have mapped := closed_arc_persistence_protecting_marks K np ab span simple
    (show IsOpen U from isOpen_thickening).isClosed_compl
    (disjoint_left.mpr (fun _ hx out => out (ub (seg ▸ hx))))
  filter_upwards [mapped] with p m
  intro simp'
  obtain ⟨F,fix,im,chord⟩ := m simp'
  obtain ⟨H,cf,ci,h0,h1,stay⟩ := convex_support_motion F ((convex_segment A B).thickening δ)
    comp.isBounded.thickening (ub (left_mem_segment ℝ A B)) fix
  exact ⟨H,cf,ci,h0,h1.symm ▸ im,h1.symm ▸ chord,fun t x hx => stay t x (fun u => sub u hx)⟩

theorem nearby_four_marks_relative {K : AnalyticKnot} (np : ¬LiesInPlane K) {a l r b : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (sc : simpleClosure K a l) (tc : simpleClosure K r b) (apart : Disjoint (closedArc K a l) (closedArc K r b))
    {M : Set Space} (closedM : IsClosed M)
    (firstClear : Disjoint (edge (K.curve a) (K.curve l) '' Icc 0 1) M)
    (lastClear : Disjoint (edge (K.curve r) (K.curve b) '' Icc 0 1) M) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 → simpleClosure K p.2.1 p.2.2 →
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' closedArc K a l = closedArc K p.1.1 p.1.2 ∧ H 1 '' closedArc K r b = closedArc K p.2.1 p.2.2
        ∧ MapsClosureChord (H 1) K a l p.1.1 p.1.2 ∧ MapsClosureChord (H 1) K r b p.2.1 p.2.2 ∧
        ∀ t x, x∈M → H t x=x := by
  let A := closedArc K a l
  let B := closedArc K r b
  have ac := compact_closed_arc K a l
  have bc := compact_closed_arc K r b
  obtain ⟨ρ,pos,inBall⟩ := (ac.union bc).isBounded.subset_ball_lt 0 (0 : Space)
  obtain ⟨U,V,ou,ov,su,sv,dis⟩ := normal_separation ac.isClosed bc.isClosed apart
  let P := U ∩ ball 0 ρ
  let Q := V ∩ ball 0 ρ
  have ap : A ⊆ P := fun _ hx => ⟨su hx,inBall (Or.inl hx)⟩
  have bq : B ⊆ Q := fun _ hx => ⟨sv hx,inBall (Or.inr hx)⟩
  have pq : Disjoint P Q := dis.mono inter_subset_left inter_subset_left
  have part (m n : ℝ) : edge (K.curve m) (K.curve n) '' Icc 0 1 ⊆ closedArc K m n := by
    rintro _ ⟨u,hu,rfl⟩
    exact Or.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩
  have first := one_relative K np al (by linarith) sc
    ((ou.inter isOpen_ball).isClosed_compl.union closedM)
    (Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr (fun _ hx out => out (ap (part _ _ hx))),firstClear⟩)
  have second := one_relative K np rb (by linarith) tc
    ((ov.inter isOpen_ball).isClosed_compl.union closedM)
    (Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr (fun _ hx out => out (bq (part _ _ hx))),lastClear⟩)
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) first,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) second] with p left right
  intro ls rs
  obtain ⟨HF,cf,ci,fz,imF,chordF,fixFUnion⟩ := left ls
  obtain ⟨HG,cg,cj,gz,imG,chordG,fixGUnion⟩ := right rs
  let F := HF 1
  let G := HG 1
  have fixF (x) (out : x∉P) := fixFUnion 1 x (.inl out)
  have fixG (x) (out : x∉Q) := fixGUnion 1 x (.inl out)
  let H (t : Time) := (HF t).trans (HG t)
  have fin : H 1=F.trans G := rfl
  have keep {x} (hx : x∈A) : F x ∈ P := by
    by_contra out
    have eq : F x=x := F.injective (fixF (F x) out)
    exact out (eq.symm ▸ ap hx)
  refine ⟨H,cg.comp (continuous_fst.prodMk cf),ci.comp (continuous_fst.prodMk cj),
    fun x => (congrArg (HG 0) (fz x)).trans (gz x),?_,?_,?_,?_,?_⟩
  · rw [fin]
    change (G ∘ F) '' A = _
    rw [show (G ∘ F) '' A=F '' A from image_congr (fun x hx => fixG _ (Set.disjoint_left.mp pq (keep hx))),imF]
  · rw [fin]
    change (G ∘ F) '' B = _
    rw [show (G ∘ F) '' B = G '' B from image_congr (fun x hx =>
      congrArg G (fixF x (Set.disjoint_left.mp pq.symm (bq hx)))),imG]

  · intro u hu
    rw [fin]
    change G (F _) = _
    have mem : edge (K.curve a) (K.curve l) u ∈ A := Or.inr
      ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩
    rw [fixG _ (Set.disjoint_left.mp pq (keep mem)),chordF u hu]
  · intro u hu
    rw [fin]
    change G (F _) = _
    have mem : edge (K.curve r) (K.curve b) u ∈ B := Or.inr
      ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩
    rw [fixF _ (Set.disjoint_left.mp pq.symm (bq mem)),chordG u hu]

  · intro t x hx
    exact (congrArg (HG t) (fixFUnion t x (Or.inr hx))).trans (fixGUnion t x (Or.inr hx))

end
end Trefoil.OneHole.Extraction
