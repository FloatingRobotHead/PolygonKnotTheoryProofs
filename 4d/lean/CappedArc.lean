import ConvexChartExtension
import Mathlib.Analysis.Complex.Basic
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric Bornology
open scoped Pointwise
noncomputable section

/-- A Euclidean disk, using the proof's ordinary product-plane coordinates. -/
def roundDisk (c : P) (r : ℝ) := (Homeomorph.addLeft c) '' (Complex.equivRealProdCLM '' closedBall (0:ℂ) r)

theorem roundDisk_iff {c p : P} {r : ℝ} (hr : 0≤r) :
    p∈roundDisk c r ↔ (p.1-c.1)^2+(p.2-c.2)^2≤r^2 := by
  let z : ℂ := ⟨p.1-c.1,p.2-c.2⟩
  have eq : p∈roundDisk c r ↔ ‖z‖≤r := by
    constructor
    · rintro ⟨_,⟨w,mem,rfl⟩,eq⟩
      have hz : w=z := by
        apply Complex.ext
        · have a := congrArg Prod.fst eq
          change c.1+w.re=p.1 at a
          change w.re=p.1-c.1; linarith
        · have a := congrArg Prod.snd eq
          change c.2+w.im=p.2 at a
          change w.im=p.2-c.2; linarith
      simpa [←hz,mem_closedBall] using mem
    · intro h
      refine ⟨_,⟨z,by simpa [mem_closedBall] using h,rfl⟩,?_⟩
      apply Prod.ext
      · change c.1+(p.1-c.1)=p.1; ring
      · change c.2+(p.2-c.2)=p.2; ring
  rw [eq,←sq_le_sq₀ (norm_nonneg _) hr,←Complex.normSq_eq_norm_sq]
  change (p.1-c.1)*(p.1-c.1)+(p.2-c.2)*(p.2-c.2)≤_ ↔ _
  simp [sq]

theorem roundDisk_compact (c : P) (r : ℝ) : IsCompact (roundDisk c r) :=
  ((isCompact_closedBall _ _).image Complex.equivRealProdCLM.continuous).image (Homeomorph.addLeft c).continuous

theorem roundDisk_convex (c : P) (r : ℝ) : Convex ℝ (roundDisk c r) := by
  have h := (convex_closedBall (0:ℂ) r).linear_image Complex.equivRealProdCLM.toLinearMap
  exact (convex_vadd c).mpr h

theorem roundDisk_nhds (c : P) {r : ℝ} (hr : 0<r) : roundDisk c r ∈ 𝓝 c := by
  have h := Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ (isOpen_ball (x:=(0:ℂ)) (ε:=r))
  let U := (Homeomorph.addLeft c) '' (Complex.equivRealProdCLM '' ball (0:ℂ) r)
  have op : IsOpen U := (Homeomorph.addLeft c).isOpenMap _ h
  have mem : c∈U := ⟨0,⟨0,mem_ball_self hr,by simp⟩,by simp⟩
  exact mem_of_superset (op.mem_nhds mem) (image_mono (image_mono ball_subset_closedBall))

def axisSegment (a b : ℝ) : Set P := Icc a b ×ˢ ({0}:Set ℝ)
def capsule (a b r : ℝ) : Set P := axisSegment a b + roundDisk 0 r

theorem capsule_compact (a b r : ℝ) : IsCompact (capsule a b r) := 
  (isCompact_Icc.prod isCompact_singleton).add (roundDisk_compact 0 r)

theorem capsule_convex (a b r : ℝ) : Convex ℝ (capsule a b r) :=
  ((convex_Icc a b).prod (convex_singleton (0:ℝ))).add (roundDisk_convex 0 r)

theorem capsule_contains {a b r : ℝ} (hr : 0<r) : axisSegment a b ⊆ interior (capsule a b r) := by
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have h := (Homeomorph.addLeft x).isOpenMap.image_mem_nhds (roundDisk_nhds 0 hr)
  have h' : (Homeomorph.addLeft x) '' roundDisk 0 r ∈ 𝓝 x := by simpa using h
  exact mem_of_superset h' (by rintro _ ⟨z,hz,rfl⟩;exact ⟨x,hx,z,hz,rfl⟩)

theorem capsule_near {a b r : ℝ} (hr : 0≤r) : capsule a b r ⊆ cthickening r (axisSegment a b) := by
  rintro _ ⟨x,hx,z,hz,rfl⟩
  apply mem_cthickening_of_dist_le _ _ _ _ hx
  rw [dist_eq_norm,add_sub_cancel_left]
  rcases hz with ⟨_,⟨v,hv,rfl⟩,rfl⟩
  change ‖(0:P)+Complex.equivRealProdCLM v‖ ≤ r
  rw [zero_add]
  exact (Complex.equivRealProd_apply_le v).trans (by simpa [mem_closedBall] using hv)

theorem capsule_iff {a b r : ℝ} {p : P} (hr : 0≤r) :
    p∈capsule a b r ↔ ∃ t∈Icc a b, (p.1-t)^2+p.2^2 ≤ r^2 := by
  constructor
  · rintro ⟨⟨t,s⟩,⟨ht,hs⟩,z,hz,rfl⟩
    obtain rfl : s=0 := hs
    refine ⟨t,ht,?_⟩
    simpa using (roundDisk_iff hr).mp hz
  · rintro ⟨t,ht,h⟩
    refine ⟨(t,0),⟨ht,rfl⟩,(p.1-t,p.2),(roundDisk_iff hr).mpr (by simpa using h),?_⟩
    apply Prod.ext <;> simp

theorem capsule_left_cap {a b r : ℝ} (ab : a≤b) (hr : 0≤r) (p : P) (left : p.1≤a) :
    p∈capsule a b r ↔ (p.1-a)^2+p.2^2 ≤ r^2 := by
  rw [capsule_iff hr]
  constructor
  · rintro ⟨t,ht,h⟩
    nlinarith [sq_le_sq₀ (by linarith : 0≤a-p.1) (by linarith [ht.1] : 0≤t-p.1) |>.mpr (by linarith [ht.1])]
  · exact fun h => ⟨a,left_mem_Icc.mpr ab,h⟩

theorem capsule_right_cap {a b r : ℝ} (ab : a≤b) (hr : 0≤r) (p : P) (right : b≤p.1) :
    p∈capsule a b r ↔ (p.1-b)^2+p.2^2 ≤ r^2 := by
  rw [capsule_iff hr]
  constructor
  · rintro ⟨t,ht,h⟩
    nlinarith [sq_le_sq₀ (by linarith : 0≤p.1-b) (by linarith [ht.2] : 0≤p.1-t) |>.mpr (by linarith [ht.2])]
  · exact fun h => ⟨b,right_mem_Icc.mpr ab,h⟩

theorem capsule_middle {a b r : ℝ} (hr : 0≤r) (p : P) (mid : p.1∈Icc a b) :
    p∈capsule a b r ↔ |p.2|≤r := by
  rw [capsule_iff hr,←sq_le_sq₀ (abs_nonneg _) hr,sq_abs]
  constructor
  · rintro ⟨t,ht,h⟩; nlinarith [sq_nonneg (p.1-t)]
  · exact fun h => ⟨p.1,mid,by simpa using h⟩
end
end KnotRemanence.MarkedPlane
