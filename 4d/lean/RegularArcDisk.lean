import CappedArc
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric Bornology Oriented.EdgeStrip
open scoped Pointwise ContDiff
noncomputable section

private theorem strict_jac {C : P→P} (smooth : ContDiff ℝ ∞ C) (p : P) (rank : jac C p≠0) :
    ∃ T : P ≃L[ℝ] P, HasStrictFDerivAt C T.toContinuousLinearMap p := by
  let D := fderiv ℝ C p
  let T := crossingTangentFrame (D (1,0)) (D (0,1)) rank
  have e : D = T.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    have h : x=x.1 • ((1,0):P)+x.2 • ((0,1):P) := by ext <;> simp
    conv_lhs => arg 2; rw [h]
    rw [map_add,map_smul,map_smul]
    ext <;> simp [T,crossingTangentFrame]
  exact ⟨T,(smooth.contDiffAt.hasStrictFDerivAt (smooth.differentiable (by simp) p).hasFDerivAt (by simp)).congr_fderiv e⟩

theorem capsule_roundable {a b r : ℝ} (ab : a≤b) (hr : 0<r) :
    ∃ G : P ≃ₜ P, G '' capsule a b r = roundDisk (1,0) 1 := by
  have kin : (interior (capsule a b r)).Nonempty :=
    ⟨(a,0),capsule_contains hr ⟨left_mem_Icc.mpr ab,rfl⟩⟩
  have tin : (interior (roundDisk (1,0) 1)).Nonempty :=
    ⟨(1,0),mem_interior_iff_mem_nhds.mpr (roundDisk_nhds _ (by norm_num))⟩
  obtain ⟨G,_,cl,_⟩ := exists_homeomorph_image_eq (capsule_convex a b r) kin
    (NormedSpace.isVonNBounded_of_isBounded ℝ (capsule_compact a b r).isBounded)
    (roundDisk_convex (1,0) 1) tin (NormedSpace.isVonNBounded_of_isBounded ℝ (roundDisk_compact (1,0) 1).isBounded)
  exact ⟨G,by simpa only [(capsule_compact a b r).isClosed.closure_eq,(roundDisk_compact (1,0) 1).isClosed.closure_eq] using cl⟩

/-- A global disk chart with the actual core, both endpoint fibers, and a
second global plane homeomorphism sending its entire disk to the unit disk
centered at (1,0). The chart capsule has literal semicircular end caps. -/
structure ArcDisk (a b : ℝ) (f g h : ℝ→P) (U : Set P) where
  radius : ℝ
  positive : 0<radius
  frame : P ≃ₜ P
  straighten : P ≃ₜ P
  outside : frame '' capsule a b radius ⊆ U
  axis : ∀ s∈Icc a b, frame (s,0) = f s
  left : ∀ y, |y|≤radius → frame (a,y) = g y
  right : ∀ y, |y|≤radius → frame (b,y) = h y
  round : straighten '' (frame '' capsule a b radius) = roundDisk (1,0) 1

theorem ArcDisk.core_interior {a b : ℝ} {f g h : ℝ→P} {U : Set P} (D : ArcDisk a b f g h U) :
    f '' Icc a b ⊆ interior (D.frame '' capsule a b D.radius) := by
  rintro _ ⟨t,ht,rfl⟩
  rw [←D.axis _ ht,←D.frame.image_interior]
  exact ⟨(t,0),capsule_contains D.positive ⟨ht,rfl⟩,rfl⟩

/-- The regular neighborhood can be confined to any open neighborhood U of
the embedded edge, including the complement of compact exterior-arc portions. -/
theorem regular_arc_disk {f g h : ℝ→P} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) {a b : ℝ} (ab : a<b)
    (reg : ∀ s∈Icc a b, deriv f s≠0) (inj : InjOn f (Icc a b))
    (left : f a=g 0) (right : f b=h 0)
    (sides : 0 < pullPlaneDet (deriv f a) (deriv g 0)*pullPlaneDet (deriv f b) (deriv h 0))
    {U : Set P} (uo : IsOpen U) (cover : f '' Icc a b ⊆ U) : Nonempty (ArcDisk a b f g h U) := by
  obtain ⟨C,chart,inc,rank,_,axis,l,r⟩ := two_ended_chart hf hg hh ab reg inj left right sides
  have sm : ContDiff ℝ ∞ (C : P→P) := chart ▸ smooth hf hg hh _ _
  let V := C.source ∩ (C ⁻¹' U)
  have vo : IsOpen V := C.open_source.inter (uo.preimage sm.continuous)
  have sv : axisSegment a b ⊆ V := by
    rintro ⟨s,y⟩ ⟨hi,hy⟩
    obtain rfl : y=0 := hy
    exact ⟨inc ⟨hi,rfl⟩,by change C (s,0)∈U;rw [axis];exact cover ⟨s,hi,rfl⟩⟩
  obtain ⟨δ,pos,narrow⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open vo sv
  have cin := (capsule_near (a:=a) (b:=b) pos.le).trans narrow
  let p : P := (a,0)
  have base : p∈axisSegment a b := ⟨left_mem_Icc.mpr ab.le,rfl⟩
  have hp := interior_subset (capsule_contains pos base)
  have src : capsule a b δ ⊆ C.source := cin.trans inter_subset_left
  obtain ⟨T,der⟩ := strict_jac sm p (rank _ (src hp))
  obtain ⟨F,agrees⟩ := extend_regular_convex_chart (capsule_compact a b δ) (capsule_convex a b δ) hp C src T der
  obtain ⟨G,round⟩ := capsule_roundable ab.le pos
  refine ⟨⟨δ,pos,F,F.symm.trans G,?_,?_,?_,?_,?_⟩⟩
  · rintro _ ⟨x,hx,rfl⟩; rw [agrees _ hx]; exact (cin hx).2
  · intro s hs; rw [agrees _ (interior_subset (capsule_contains (a:=a) (b:=b) pos (show (s,(0:ℝ))∈axisSegment a b from ⟨hs,rfl⟩))),axis]
  · intro u hu
    rw [agrees _ ((capsule_middle pos.le (a,u) (left_mem_Icc.mpr ab.le)).mpr hu),l]
  · intro u hu
    rw [agrees _ ((capsule_middle pos.le (b,u) (right_mem_Icc.mpr ab.le)).mpr hu),r]
  · simpa only [image_image,Function.comp_def,Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using round

#print axioms regular_arc_disk
end
end KnotRemanence.MarkedPlane
