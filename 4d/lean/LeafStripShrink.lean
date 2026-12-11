import CompactChartMotion
import ActualStrip
import KnotRemanence.DescendingStripAlignment
import KnotRemanence.LongCutSphereRotation
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric CompactChartMotion
noncomputable section

private def bump (w y : ℝ) := min 1 (max 0 (2-|y|/w))

private theorem bump_bound (w y : ℝ) : bump w y ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private theorem bump_plateau {w y : ℝ} (hw : 0 < w) (hy : |y| ≤ w) : bump w y = 1 := by
  apply min_eq_left
  apply le_trans _ (le_max_right _ _)
  linarith [(div_le_one hw).mpr hy]

private theorem bump_vanish {w y : ℝ} (hw : 0 < w) (hy : 2*w ≤ |y|) : bump w y = 0 := by
  have h := (le_div_iff₀ hw).mpr hy
  simp [bump,max_eq_left (show 2-|y|/w ≤ 0 by linarith)]

/-- A fixed affine parameter compression along the interior of a leaf edge.
An initial collar remains pointwise fixed. -/
def leafClock (l α x : ℝ) := if x ≤ l then x else l+α*(x-l)

private def slider (l m n r w : ℝ) (hm : m ∈ Ioo l r) (hn : n ∈ Ioo l r) : DescendingStrip where
  lower := fun _ => l
  upper := fun _ => r
  src := fun _ => m
  dst := fun y => (1-bump w y)*m+bump w y*n
  hLower := continuous_const
  hUpper := continuous_const
  hSrc := continuous_const
  hDst := by dsimp [bump]; fun_prop
  interior y _ := ⟨hm,(convex_Ioo l r) hm hn (sub_nonneg.mpr (bump_bound w y).2)
    (bump_bound w y).1 (by ring)⟩

private def slide (l m n r w : ℝ) (hm : m ∈ Ioo l r) (hn : n ∈ Ioo l r) :=
  (slider l m n r w hm hn).isotopy.conjugate (Homeomorph.prodComm ℝ ℝ)

private theorem slide_supported {l m n r w : ℝ} (hm : m ∈ Ioo l r) (hn : n ∈ Ioo l r) (hw : 0<w) :
    Supported (slide l m n r w hm hn) (Icc l r ×ˢ Icc (-(2*w)) (2*w)) := by
  intro t p out
  let S := slider l m n r w hm hn
  have ne : (p.2,p.1) ∉ S.region := by
    rintro ⟨diff,lo,hi⟩
    change l < p.1 at lo; change p.1 < r at hi
    apply out
    refine ⟨⟨lo.le,hi.le⟩,?_⟩
    apply abs_le.mp
    by_contra! hy
    apply diff
    simp [S,slider,bump_vanish hw hy.le]
  exact congrArg Prod.swap (S.isotopy_fixed t _ ne)

private theorem slide_plateau {l m n r w x y : ℝ} (hm : m ∈ Ioo l r) (hn : n ∈ Ioo l r)
    (hw : 0<w) (hy : |y| ≤ w) (hx : x ≤ m) (α : ℝ) (hn' : n = l+α*(m-l)) :
    (slide l m n r w hm hn).homeomorph 1 (x,y) = (leafClock l α x,y) := by
  change (stripMove l m ((1-(1:ℝ))*m+1*((1-bump w y)*m+bump w y*n)) r x,y) = _
  simp only [bump_plateau hw hy,sub_self,zero_mul,one_mul,zero_add]
  by_cases xl : x ≤ l
  · rw [stripMove_fixed hm.1.le hm.2.le (Or.inl xl),leafClock,ite_eq_left xl]
  · rw [stripMove_lower hm ⟨le_of_not_ge xl,hx⟩,leafClock,ite_eq_right xl,hn']
    congr 1
    field_simp [sub_ne_zero.mpr hm.1.ne']; ring

/-- For any chart along the leaf and any open allowed region containing its
active subarc, the plane motion is supported in that region and compresses
the whole axis by the same clock. Its action near the free tip is exactly
affine in chart coordinates, including on the transverse fibers. -/
theorem shrink_in_chart (C : OpenPartialHomeomorph ProjectionPlane ProjectionPlane)
    {a l b α : ℝ} (al : a < l) (lb : l < b) (αpos : 0<α) (αle : α≤1)
    (axis : Icc a b ×ˢ ({0}:Set ℝ) ⊆ C.source)
    {U : Set ProjectionPlane} (uo : IsOpen U) (allowed : C '' (Icc l b ×ˢ ({0}:Set ℝ)) ⊆ U) :
    ∃ H : AmbientIsotopy ProjectionPlane, Supported H U ∧
      (∀ x ∈ Icc a b, H.homeomorph 1 (C (x,0)) = C (leafClock l α x,0)) ∧
      ∀ᶠ z : ProjectionPlane in 𝓝 (b,0), H.homeomorph 1 (C z) = C (l+α*(z.1-l),z.2) := by
  let A := C.source ∩ C ⁻¹' U
  have openA : IsOpen A := C.isOpen_inter_preimage uo
  have inA : Icc l b ×ˢ ({0} : Set ℝ) ⊆ A := by
    intro z hz
    exact ⟨axis ⟨⟨al.le.trans hz.1.1,hz.1.2⟩,hz.2⟩,allowed (mem_image_of_mem _ hz)⟩
  obtain ⟨P,Q,popen,qopen,pin,qin,rectangle⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton openA inA
  obtain ⟨d,hd,ballP⟩ := Metric.mem_nhds_iff.mp (popen.mem_nhds (pin ⟨lb.le,le_rfl⟩))
  obtain ⟨e,he,ballQ⟩ := Metric.mem_nhds_iff.mp (qopen.mem_nhds (qin (mem_singleton _)))
  let r := b+d/2
  let m := b+d/4
  let w := e/4
  let n := l+α*(m-l)
  have bm : b < m := by dsimp [m]; linarith
  have mr : m < r := by dsimp [m,r]; linarith
  have hm : m ∈ Ioo l r := ⟨lb.trans bm,mr⟩
  have hn : n ∈ Ioo l r := ⟨by dsimp [n]; nlinarith [mul_pos αpos (sub_pos.mpr hm.1)],
    by dsimp [n]; nlinarith [mul_nonneg (sub_nonneg.mpr αle) (sub_nonneg.mpr hm.1.le)]⟩
  have hw : 0 < w := by dsimp [w]; positivity
  let K := Icc l r ×ˢ Icc (-(2*w)) (2*w)
  have sub : K ⊆ A := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply rectangle
    constructor
    · by_cases h : x ≤ b
      · exact pin ⟨hx.1,h⟩
      · apply ballP; rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (by linarith)]
        have hxR : x ≤ b+d/2 := hx.2
        linarith
    · apply ballQ; rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      have bound := abs_le.mpr hy
      change |y| ≤ 2*(e/4) at bound
      linarith
  let H := slide l m n r w hm hn
  have sup : Supported H K := slide_supported hm hn hw
  have src : K ⊆ C.source := fun _ h => (sub h).1
  have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let G := transplant C H K compact src sup
  have act (z : ProjectionPlane) (hz : z ∈ C.source) : G.homeomorph 1 (C z) = C (H.homeomorph 1 z) :=
    transplant_on C H K compact src sup 1 hz
  refine ⟨G,fun t x hx => transplant_off C H K compact src sup t (fun ⟨z,hz,e⟩ => hx (e ▸ (sub hz).2)),?_,?_⟩
  · intro x hx
    rw [act (x,0) (axis ⟨hx,rfl⟩),slide_plateau hm hn hw (by simpa using hw.le) (hx.2.trans bm.le) α rfl]
  · have zsrc := C.open_source.mem_nhds (axis (show (b,0) ∈ Icc a b ×ˢ ({0}:Set ℝ) from ⟨⟨al.le.trans lb.le,le_rfl⟩,rfl⟩))
    have lo : ∀ᶠ z : ProjectionPlane in 𝓝 (b,0), l < z.1 := continuous_fst.continuousAt.eventually (lt_mem_nhds lb)
    have hi : ∀ᶠ z : ProjectionPlane in 𝓝 (b,0), z.1 < m := continuous_fst.continuousAt.eventually (gt_mem_nhds bm)
    have ysm : ∀ᶠ z : ProjectionPlane in 𝓝 (b,0), |z.2| < w :=
      continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using hw))
    filter_upwards [zsrc,lo,hi,ysm] with z hz hzlo hzhi hzy
    rw [act z hz,show H.homeomorph 1 z = (leafClock l α z.1,z.2) from
      slide_plateau hm hn hw hzy.le hzhi.le α rfl,leafClock,ite_eq_right (not_le.mpr hzlo)]

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.shrink_in_chart
