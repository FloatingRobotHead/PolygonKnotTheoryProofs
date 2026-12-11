import SmoothChordPull
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
namespace KnotRemanence.CompactChartMotion
open Set Filter Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
variable (C : OpenPartialHomeomorph X Y) (H : AmbientIsotopy X) (K : Set X)
def Supported : Prop := ∀ t x, x ∉ K → H.homeomorph t x = x

omit [T2Space Y] in
private theorem maps (hk : K ⊆ C.source) (hf : Supported H K) (t) :
    MapsTo (H.homeomorph t) C.source C.source := by
  intro x hx
  by_contra bad
  have h := hf t _ (fun y => bad (hk y))
  exact bad (((H.homeomorph t).injective h).symm ▸ hx)

theorem symm_supported (hf : Supported H K) : Supported H.symm K := by
  intro t x hx
  change (H.homeomorph t).symm x = x
  apply (H.homeomorph t).injective
  rw [Homeomorph.apply_symm_apply,hf t x hx]

private def act (t : unitInterval) (y : Y) := by
  classical
  exact if y ∈ C.target then C (H.homeomorph t (C.symm y)) else y

omit [T2Space Y] in
private theorem act_in (t : unitInterval) {y : Y} (hy : y ∈ C.target) :
   act C H t y = C (H.homeomorph t (C.symm y)) := by classical simp [act,hy]

omit [T2Space Y] in
private theorem fixed (hf : Supported H K) (t : unitInterval) {y : Y} (hy : y ∉ C '' K) :
    act C H t y = y := by
  classical
  by_cases h : y ∈ C.target
  · rw [act_in C H t h,hf t _ (fun k => hy ⟨C.symm y,k,C.right_inv h⟩),C.right_inv h]
  · simp [act,h]

private theorem act_cont (kc : IsCompact K) (hk : K ⊆ C.source) (hf : Supported H K) :
    Continuous (fun p : unitInterval × Y => act C H p.1 p.2) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hy : p.2 ∈ C.target
  · have hy' := C.continuousAt_symm hy
    have hm := maps C H K hk hf p.1 (C.map_target hy)
    have inner : ContinuousAt (fun q : unitInterval × Y => H.homeomorph q.1 (C.symm q.2)) p :=
      H.continuous.continuousAt.comp (continuousAt_fst.prodMk (hy'.comp continuousAt_snd))
    have d : ContinuousAt (fun q : unitInterval × Y => C (H.homeomorph q.1 (C.symm q.2))) p :=
      (C.continuousAt hm).comp (f := fun q : unitInterval × Y => H.homeomorph q.1 (C.symm q.2)) inner
    apply d.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (C.open_target.mem_nhds hy)] with q hq
    exact act_in C H q.1 hq
  · have kc' := (kc.image_of_continuousOn (C.continuousOn.mono hk)).isClosed
    have out : p.2 ∈ (C '' K)ᶜ := by
      rintro ⟨x,hx,eq⟩
      exact hy (eq ▸ C.map_source (hk hx))
    apply (continuousAt_snd : ContinuousAt (fun q : unitInterval × Y => q.2) p).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (kc'.isOpen_compl.mem_nhds out)] with q hq
    exact fixed C H K hf q.1 hq

omit [T2Space Y] in
private theorem cancel_act (hk : K ⊆ C.source) (hf : Supported H K) (t : unitInterval) (y : Y) :
    act C H.symm t (act C H t y) = y := by
  classical
  by_cases hy : y ∈ C.target
  · rw [act_in C H t hy]
    have h := maps C H K hk hf t (C.map_target hy)
    rw [act_in C H.symm t (C.map_source h),C.left_inv h]
    exact ((congrArg C ((H.homeomorph t).symm_apply_apply _))).trans (C.right_inv hy)
  · simp [act,hy]

/-- Extend the conjugated motion by the identity outside the chart. Every time
slice is a homeomorphism, and its inverse is jointly continuous in time and space. -/
def transplant (kc : IsCompact K) (hk : K ⊆ C.source) (hf : Supported H K) : AmbientIsotopy Y where
  homeomorph t :=
    { toFun := act C H t
      invFun := act C H.symm t
      left_inv := cancel_act C H K hk hf t
      right_inv := cancel_act C H.symm K hk (symm_supported H K hf) t
      continuous_toFun := (act_cont C H K kc hk hf).comp
         ((continuous_const (y:=t)).prodMk (continuous_id : Continuous (id : Y → Y)))
      continuous_invFun := (act_cont C H.symm K kc hk (symm_supported H K hf)).comp
         ((continuous_const (y:=t)).prodMk (continuous_id : Continuous (id : Y → Y))) }
  continuous := act_cont C H K kc hk hf
  continuous_symm := act_cont C H.symm K kc hk (symm_supported H K hf)
  start := by
    ext y
    classical
    change act C H 0 y=y
    by_cases hy : y ∈ C.target
    · rw [act_in C H _ hy,H.start]; exact C.right_inv hy
    · simp [act,hy]

theorem transplant_on (kc : IsCompact K) (hk : K ⊆ C.source) (hf : Supported H K) (t) {x} (hx : x ∈ C.source) :
    (transplant C H K kc hk hf).homeomorph t (C x) = C (H.homeomorph t x) := by
  change act C H t (C x) = _
  rw [act_in C H t (C.map_source hx),C.left_inv hx]

theorem transplant_off (kc : IsCompact K) (hk : K ⊆ C.source) (hf : Supported H K) (t) {y} (hy : y ∉ C '' K) :
    (transplant C H K kc hk hf).homeomorph t y=y := fixed C H K hf t hy

end
end KnotRemanence.CompactChartMotion
