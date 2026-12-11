import EndpointStrip
namespace KnotRemanence.Oriented.EdgeStrip
open Set Filter Topology
open scoped ContDiff
noncomputable section

def jac (F : Plane → Plane) (p : Plane) :=
  pullPlaneDet (fderiv ℝ F p (1,0)) (fderiv ℝ F p (0,1))

private theorem frame_eq (D : Plane →L[ℝ] Plane) (h : pullPlaneDet (D (1,0)) (D (0,1)) ≠ 0) :
    D = (crossingTangentFrame _ _ h : Plane →L[ℝ] Plane) := by
  apply ContinuousLinearMap.ext
  intro p
  have decomp : p = p.1 • ((1,0):Plane) + p.2 • ((0,1):Plane) := by ext <;> simp
  conv_lhs => arg 2; rw [decomp]
  rw [map_add,map_smul,map_smul]
  ext <;> simp [crossingTangentFrame]

private theorem jac_open {F : Plane → Plane} (hs : ContDiff ℝ ∞ F) : IsOpen {p | jac F p ≠ 0} := by
  have cont := hs.continuous_fderiv (by simp)
  apply (isOpen_ne (x := (0:ℝ))).preimage (f := jac F)
  unfold jac pullPlaneDet
  fun_prop

private theorem strict_frame {F : Plane → Plane} (hs : ContDiff ℝ ∞ F) {p : Plane} (h : jac F p ≠ 0) :
    HasStrictFDerivAt F (crossingTangentFrame _ _ h : Plane →L[ℝ] Plane) p := by
  have hd := (hs.differentiable (by simp) p).hasFDerivAt
  exact (hs.contDiffAt.hasStrictFDerivAt hd (by simp)).congr_fderiv (frame_eq _ h)

theorem compact_chart {F : Plane → Plane} (hs : ContDiff ℝ ∞ F) {K : Set Plane}
    (hk : IsCompact K) (inj : InjOn F K) (rank : ∀ p ∈ K, jac F p ≠ 0) :
    ∃ C : OpenPartialHomeomorph Plane Plane, (C : Plane → Plane) = F ∧ K ⊆ C.source ∧
      (∀ p ∈ C.source, jac F p ≠ 0) ∧ ∀ q ∈ C.target, ContDiffAt ℝ ∞ (C.symm : Plane → Plane) q := by
  obtain ⟨u,uo,ku,iu⟩ := inj.exists_isOpen_superset hk (fun _ _ => hs.continuous.continuousAt)
    (fun p hp => by
      have d := strict_frame hs (rank p hp)
      let H := d.toOpenPartialHomeomorph F
      exact ⟨H.source,H.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source,H.injOn⟩)
  let v := u ∩ {p | jac F p ≠ 0}
  have vo : IsOpen v := uo.inter (jac_open hs)
  have iv : InjOn F v := iu.mono inter_subset_left
  have op : IsOpenMap (v.domRestrict F) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro x
    have d := strict_frame hs x.property.2
    have key : Filter.map F (𝓝 x.val) = 𝓝 (F x.val) := d.map_nhds_eq_of_equiv
    change 𝓝 (F x.val) ≤ Filter.map (F ∘ (Subtype.val : v → Plane)) (𝓝 x)
    rw [← Filter.map_map,vo.isOpenEmbedding_subtypeVal.map_nhds_eq,key]
  let C := OpenPartialHomeomorph.ofContinuousOpenRestrict iv.toPartialEquiv hs.continuous.continuousOn op vo
  refine ⟨C,rfl,fun p hp => ⟨ku hp,rank p hp⟩,fun p hp => hp.2,fun q hq => ?_⟩
  have d := strict_frame hs (C.map_target hq).2
  exact C.contDiffAt_symm hq d.hasFDerivAt hs.contDiffAt

/-- A single smooth chart, invertible on an open neighborhood of the
entire closed arc and including both actual transverse germs. -/
theorem two_ended_chart {f g h : ℝ → Plane} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) {a b : ℝ} (hab : a < b)
    (reg : ∀ s ∈ Icc a b, deriv f s ≠ 0) (inj : InjOn f (Icc a b))
    (left : f a = g 0) (right : f b = h 0)
    (sides : 0 < pullPlaneDet (deriv f a) (deriv g 0) * pullPlaneDet (deriv f b) (deriv h 0)) :
    ∃ C : OpenPartialHomeomorph Plane Plane, (C : Plane → Plane) = map f g h a b ∧
      Icc a b ×ˢ ({0} : Set ℝ) ⊆ C.source ∧
      (∀ p ∈ C.source, jac C p ≠ 0) ∧ (∀ q ∈ C.target, ContDiffAt ℝ ∞ (C.symm : Plane → Plane) q) ∧
      (∀ x, C (x,0) = f x) ∧ (∀ u, C (a,u) = g u) ∧ (∀ u, C (b,u) = h u) := by
  let F := map f g h a b
  have rank (x : ℝ) (hx : x ∈ Icc a b) : jac F (x,0) ≠ 0 := by
    have d := derivative_frame hf hg hh hab hx reg sides
    have ne := field_det (u := deriv g 0) (v := deriv h 0) hab hx reg sides
    simpa [jac,F,d.hasFDerivAt.fderiv,crossingTangentFrame,pullPlaneDet] using ne
  have core : InjOn F (Icc a b ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩ ⟨y,w⟩ ⟨hy,hw⟩ eq
    obtain rfl : u = 0 := hu
    obtain rfl : w = 0 := hw
    exact Prod.ext (inj hx hy (by simpa [F,axis] using eq)) rfl
  obtain ⟨C,eq,inc,hr,inv⟩ := compact_chart (smooth hf hg hh a b) (isCompact_Icc.prod isCompact_singleton)
    core (fun ⟨x,u⟩ ⟨hx,hu⟩ => by obtain rfl : u = 0 := hu; exact rank _ hx)
  exact ⟨C,eq,inc,by simpa [eq] using hr,inv,fun x => by rw [eq,axis],
    fun u => by rw [eq,left_fiber (reg _ (left_mem_Icc.mpr hab.le)) left],
    fun u => by rw [eq,right_fiber hab (reg _ (right_mem_Icc.mpr hab.le)) right]⟩

end
end KnotRemanence.Oriented.EdgeStrip
