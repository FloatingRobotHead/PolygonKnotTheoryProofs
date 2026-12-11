import TrexagonCompat
import Trefoil.SpanningArcCrossing
import Trefoil.CappedSmoothing

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private motion_of_ball_support from Trefoil.CappedSmoothing
open private strand_in_disk from CrossingBands

private theorem fill_crossing_cylinder {U : Set Space} (op : IsOpen U) (bounded : Bornology.IsBounded U)
    (H : Time → Space ≃ₜ Space) (cH : Continuous (fun z : Time × Space => H z.1 z.2))
    (iH : Continuous (fun z : Time × Space => (H z.1).symm z.2)) (start : ∀ x, H 0 x=x)
    (A : Space ≃ₜ Space) (sameRoom : A '' U=H 1 '' U) (boundary : EqOn A (H 1) (frontier U)) :
    ∃ G : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => G z.1 z.2) ∧
      Continuous (fun z : Time × Space => (G z.1).symm z.2) ∧ (∀ x, G 0 x=x) ∧
      EqOn (G 1) A (closure U) ∧ EqOn (G 1) (H 1) Uᶜ := by
  classical
  let J := A.trans (H 1).symm
  have same (x : Space) : J x∈U ↔ x∈U := by
    change (H 1).symm (A x)∈U ↔ x∈U
    have image_mem : (H 1).symm (A x) ∈ U ↔ A x ∈ H 1 '' U := by
      constructor
      · intro hx
        exact ⟨_, hx, (H 1).apply_symm_apply _⟩
      · rintro ⟨y, hy, eq⟩
        rwa [←eq, (H 1).symm_apply_apply]
    rw [image_mem, ←sameRoom, A.injective.mem_set_image]
  have fixed (x) (hx : x∈frontier U) : J x=x := (H 1).symm_apply_eq.mpr (boundary hx)
  have undo (x) (hx : x∈frontier U) : J.symm x=x := J.symm_apply_eq.mpr (fixed _ hx).symm
  let P : Space ≃ₜ Space := {
    toFun := U.piecewise J id
    invFun := U.piecewise J.symm id
    left_inv := fun x => by
      by_cases inside : x∈U
      · simp [inside,(same x).mpr inside]
      · simp [inside]
    right_inv := fun x => by
      by_cases inside : x∈U
      · have invIn := (same (J.symm x)).mp (by simpa using! inside)
        simp [inside,invIn]
      · simp [inside]
    continuous_toFun := J.continuous.piecewise fixed continuous_id
    continuous_invFun := J.symm.continuous.piecewise undo continuous_id }
  have extFix (x) (outside : x∉U) : P x=x := by change U.piecewise J id x=x; simp [outside]
  obtain ⟨R,rp,ball⟩ := bounded.subset_ball_lt 0 (0 : Space)
  obtain ⟨M,cm,im,mz,mp⟩ := motion_of_ball_support P 0 rp (fun x out => extFix _ (fun mem => out (ball mem)))
  let G (t : Time) := (M t).trans (H t)
  refine ⟨G,cH.comp (continuous_fst.prodMk cm),im.comp (continuous_fst.prodMk iH),
    fun x => (congrArg (H 0) (mz x)).trans (start x),?_,?_⟩
  · intro x hx
    change H 1 (M 1 x)=A x
    rw [mp]
    by_cases inside : x∈U
    · change H 1 (U.piecewise J id x)=A x
      rw [piecewise_eq_of_mem _ _ _ inside]; exact (H 1).apply_symm_apply _
    · rw [extFix _ inside]
      exact (boundary (show x∈frontier U from ⟨hx,by simpa [op.interior_eq] using! inside⟩)).symm
  · intro x hx
    change H 1 (M 1 x)=H 1 x
    rw [mp,extFix _ hx]

noncomputable def openCrossingCylinder : Set (ℝ × ℂ) := Ioo (0:ℝ) 1 ×ˢ ball 0 1

private theorem cylinder_of_boundary (J : (ℝ × ℂ) ≃ₜ (ℝ × ℂ))
    (fixed : ∀ p∈frontier openCrossingCylinder, J p=p) :
    ∀ p, J p∈openCrossingCylinder ↔ p∈openCrossingCylinder := by
  let g (p : ℝ × ℂ) := max |2*p.1-1| ‖p.2‖
  have cg : Continuous g := by dsimp [g]; fun_prop
  have inside (p : ℝ × ℂ) : p∈openCrossingCylinder ↔ g p<1 := by
    change (p.1∈Ioo (0:ℝ) 1 ∧ p.2∈ball 0 1) ↔ _
    simp only [mem_Ioo,mem_ball_zero_iff,g,max_lt_iff,abs_lt]
    constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> exact ⟨⟨by linarith,by linarith⟩,c⟩
  have cl : closure openCrossingCylinder = Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1 := by
    rw [openCrossingCylinder,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ)≠1),
      closure_ball _ (by norm_num : (1:ℝ)≠0)]
  have closedMem (p : ℝ × ℂ) : p∈closure openCrossingCylinder ↔ g p≤1 := by
    rw [cl]
    change (p.1∈Icc (0:ℝ) 1 ∧ p.2∈closedBall 0 1) ↔ _
    simp only [mem_Icc,mem_closedBall_zero_iff,g,max_le_iff,abs_le]
    constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> exact ⟨⟨by linarith,by linarith⟩,c⟩
  have atBoundary {p : ℝ × ℂ} (h : g p=1) : p∈frontier openCrossingCylinder := by
    have op : IsOpen openCrossingCylinder := isOpen_Ioo.prod isOpen_ball
    exact ⟨(closedMem _).mpr h.le,by rw [op.interior_eq,inside]; exact h.not_lt⟩
  have back (F : (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (fix : ∀ p∈frontier openCrossingCylinder, F p=p)
      (x : ℝ × ℂ) (hit : g (F x)<1) : g x<1 := by
    by_contra! out
    rcases out.eq_or_lt with eq|gt
    · rw [fix _ (atBoundary eq.symm),eq.symm] at hit
      exact (lt_irrefl _ hit)
    let ray (t : ℝ) : ℝ × ℂ := (1/2+t*(x.1-1/2),t • x.2)
    have cRay : Continuous ray := by dsimp [ray]; fun_prop
    have r1 : ray 1=x := by ext <;> simp [ray]
    have level (t : ℝ) (ht : 1≤t) : g (ray t)=t*g x := by
      have nt : 0≤t := zero_le_one.trans ht
      simp only [ray,g,show 2*(1/2+t*(x.1-1/2))-1=t*(2*x.1-1) by ring,
        abs_mul,abs_of_nonneg nt,norm_smul,Real.norm_of_nonneg nt]
      exact (mul_max_of_nonneg _ _ nt).symm
    have comp : IsCompact (closure openCrossingCylinder) := by
      rw [cl]; exact isCompact_Icc.prod (isCompact_closedBall ..)
    obtain ⟨B,bound⟩ := (F.isCompact_preimage.mpr comp).bddAbove_image cg.continuousOn
    let t := max 1 (B+1)
    have ht : 1≤t := le_max_left ..
    have gtB : B < t := (lt_add_one B).trans_le (le_max_right ..)
    have far : 1 < g (F (ray t)) := by
      by_contra! inner
      have ub := bound (mem_image_of_mem g ((closedMem _).mpr inner : ray t∈F ⁻¹' closure openCrossingCylinder))
      change g (ray t)≤B at ub
      rw [level _ ht] at ub
      linarith [le_mul_of_one_le_right (zero_le_one.trans ht) gt.le]
    let f (v : ℝ) := g (F (ray v))
    have cf : Continuous f := cg.comp (F.continuous.comp cRay)
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht cf.continuousOn
      (show (1:ℝ)∈Icc (f 1) (f t) from ⟨by simpa [f,r1] using! hit.le,far.le⟩)
    have uu := F.injective (fix _ (atBoundary eq))
    change F (ray u)=ray u at uu
    change g (F (ray u))=1 at eq
    rw [uu,level _ hu.1] at eq
    linarith [le_mul_of_one_le_left (zero_le_one.trans gt.le) hu.1]
  intro p
  rw [inside,inside]
  exact ⟨back J fixed p,fun hp => back J.symm
    (fun x hx => J.symm_apply_eq.mpr (fixed x hx).symm) (J p) (by simpa using! hp)⟩

theorem rail_closures_of_matched_boundary (D F : (ℝ × ℂ) ≃ₜ Space) (O Q : Set (ℝ × ℂ))
    (outside : Disjoint O openCrossingCylinder) {k : ℝ} (small : |k|<1/4)
    (H : Time → Space ≃ₜ Space) (cH : Continuous (fun z : Time × Space => H z.1 z.2))
    (iH : Continuous (fun z : Time × Space => (H z.1).symm z.2)) (start : ∀ x, H 0 x=x)
    (exterior : H 1 '' (D '' O)=F '' Q)
    (boundary : ∀ p∈frontier openCrossingCylinder, H 1 (D p)=F p) :
    AmbientIsotopic (railClosure D O k) (railClosure F Q k) := by
  let V := openCrossingCylinder
  let U := D '' V
  let A := D.symm.trans F
  have op : IsOpen U := D.isOpenMap V (isOpen_Ioo.prod isOpen_ball)
  have cl : closure V=Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1 := by
    rw [show V=Ioo (0:ℝ) 1 ×ˢ ball (0:ℂ) 1 from rfl,closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ)≠1),closure_ball _ (by norm_num : (1:ℝ)≠0)]
  have bounded : Bornology.IsBounded U := ((show IsCompact (D '' closure V) by
    rw [cl]; exact (isCompact_Icc.prod (isCompact_closedBall ..)).image D.continuous).isBounded).subset (image_mono subset_closure)
  have eqOn (p) : A (D p)=F p := congrArg F (D.symm_apply_apply _)
  have room' : A '' U=H 1 '' U := by
    let J := (D.trans (H 1)).trans F.symm
    have mem := cylinder_of_boundary J (fun p hp => F.symm_apply_eq.mpr (boundary p hp))
    ext y
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      have h := (mem (J.symm p)).mp (by simpa using! hp)
      exact ⟨_,⟨_,h,rfl⟩,(F.symm_apply_eq.mp (J.apply_symm_apply p)).trans (eqOn p).symm⟩
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨_,⟨_,(mem p).mpr hp,rfl⟩,(eqOn _).trans (F.apply_symm_apply _)⟩
  have matchB : EqOn A (H 1) (frontier U) := by
    rw [show U=D '' V from rfl,←D.image_frontier]
    rintro _ ⟨p,hp,rfl⟩
    exact (eqOn p).trans (boundary p hp).symm
  obtain ⟨G,cg,ig,z,inside,off⟩ := fill_crossing_cylinder op bounded H cH iH start A room' matchB
  have maps : G 1 '' (D '' O)=F '' Q := by
    rw [←exterior]; apply image_congr
    rintro _ ⟨p,hp,rfl⟩
    exact off (fun mem => Set.disjoint_left.mp outside hp (D.injective.mem_set_image.mp mem))
  have rails (e : Bool) (v : Time) : G 1 (D (boundaryRail k e v))=F (boundaryRail k e v) := by
    have h : boundaryRail k e v∈closure V := by
      rw [cl]
      refine ⟨v.property,?_⟩
      cases e
      · simp [boundaryRail,chordBand]
      · simpa [boundaryRail,chordBand] using! (strand_in_disk small v).le
    have mem : D (boundaryRail k e v)∈closure U := by rw [←D.image_closure]; exact mem_image_of_mem _ h
    exact (inside mem).trans (eqOn _)
  refine ⟨G,cg,ig,z,?_⟩
  change G 1 '' railClosure D O k = railClosure F Q k
  unfold railClosure
  rw [image_union,maps,image_iUnion]
  congr 1
  apply iUnion_congr; intro e
  rw [←range_comp]
  exact congrArg range (funext (rails e))

theorem unknot_iff_of_spanning_arc_and_matched_exterior
    (D F : (ℝ × ℂ) ≃ₜ Space) {S T : Set Space} (cs : IsCompact S)
    (W : Space ≃ₜ Space) {k j r : ℝ} (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (minus : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (plus : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (F (z.val,w)∈T ↔ w=0 ∨ w=crossingStrand j z))
    (rp : 0<r) (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖W x‖≠r)
    (P : SpanningBandIntersection (D.trans W) k r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D p)‖) L ((P.arc 0).1.val,0))
    (trans : L (1,0)≠0)
    (H : Time → Space ≃ₜ Space) (cH : Continuous (fun z : Time × Space => H z.1 z.2))
    (iH : Continuous (fun z : Time × Space => (H z.1).symm z.2)) (start : ∀ x, H 0 x=x)
    (exterior : H 1 '' (D '' cylinderExterior D S)=F '' cylinderExterior F T)
    (boundary : ∀ p∈frontier openCrossingCylinder, H 1 (D p)=F p) :
    IsUnknot S ↔ IsUnknot T := by
  have dis : Disjoint (cylinderExterior D S) openCrossingCylinder := by
    apply Set.disjoint_left.mpr
    rintro p ⟨_,outside⟩ ⟨z,w⟩
    have size : ‖p.2‖<1 := mem_ball_zero_iff.mp w
    rcases outside with a|b|c
    · exact (not_lt_of_ge a) z.1
    · exact (not_lt_of_ge b) z.2
    · exact (not_lt_of_ge c) size
  have switched := crossing_on_original_exterior_of_spanning_arc D cs W nk sk sj lo hi minus rp clear P der trans
  have glued := rail_closures_of_matched_boundary D F _ _ dis sj H cH iH start exterior boundary
  rw [railClosure_of_cylinder_trace F T sj plus] at glued
  have iso := switched.trans glued
  exact ⟨fun unk => iso.symm.trans unk,fun unk => iso.trans unk⟩

end
end Trefoil.Tangle
