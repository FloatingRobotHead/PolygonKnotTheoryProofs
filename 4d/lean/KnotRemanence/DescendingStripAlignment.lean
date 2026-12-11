module

public import KnotRemanence.DescendingLayerIsotopy
public import KnotRemanence.DescendingAlignedShadows

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- The factor is a triangular tent between two boundary graphs. -/
def stripFactor (l m r y : ℝ) := layerRamp (m-l) (y-l) * layerRamp (r-m) (r-y)

def stripMove (l m n r y : ℝ) := y + (n-m)*stripFactor l m r y

theorem stripMove_center {l m n r : ℝ} (hl : l < m) (hr : m < r) :
    stripMove l m n r m = n := by
  simp [stripMove,stripFactor,layerRamp_of_le (sub_pos.mpr hl) le_rfl,
    layerRamp_of_le (sub_pos.mpr hr) le_rfl]

theorem stripMove_fixed {l m n r y : ℝ} (hl : l ≤ m) (hr : m ≤ r)
    (h : y ≤ l ∨ r ≤ y) : stripMove l m n r y = y := by
  rcases h with h|h
  · simp [stripMove,stripFactor,layerRamp_of_nonpos (sub_nonneg.mpr hl) (sub_nonpos.mpr h)]
  · simp [stripMove,stripFactor,layerRamp_of_nonpos (sub_nonneg.mpr hr) (sub_nonpos.mpr h)]

theorem stripMove_lower {l m n r y : ℝ} (hm : m ∈ Ioo l r) (hy : y ∈ Icc l m) :
    stripMove l m n r y = l + (n-l)*((y-l)/(m-l)) := by
  rw [stripMove,stripFactor,layerRamp_of_le (sub_pos.mpr hm.2) (by linarith [hy.2]),
    layerRamp_of_middle (sub_pos.mpr hm.1) (sub_nonneg.mpr hy.1) (by linarith [hy.2])]
  field_simp [sub_ne_zero.mpr hm.1.ne']; ring

theorem stripMove_upper {l m n r y : ℝ} (hm : m ∈ Ioo l r) (hy : y ∈ Icc m r) :
    stripMove l m n r y = r - (r-n)*((r-y)/(r-m)) := by
  rw [stripMove,stripFactor,layerRamp_of_le (sub_pos.mpr hm.1) (by linarith [hy.1]),
    layerRamp_of_middle (sub_pos.mpr hm.2) (sub_nonneg.mpr hy.2) (by linarith [hy.1])]
  field_simp [sub_ne_zero.mpr hm.2.ne']; ring

theorem stripMove_inverse {l m n r : ℝ} (hm : m ∈ Ioo l r) (hn : n ∈ Ioo l r) (y : ℝ) :
    stripMove l n m r (stripMove l m n r y) = y := by
  by_cases h : y ≤ l ∨ r ≤ y
  · rw [stripMove_fixed hm.1.le hm.2.le h,stripMove_fixed hn.1.le hn.2.le h]
  push_neg at h
  rcases le_total y m with hy|hy
  · let s := (y-l)/(m-l)
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [h.1]) (by linarith [hm.1]),
      (div_le_one (by linarith [hm.1])).mpr (by linarith)⟩
    rw [stripMove_lower hm ⟨h.1.le,hy⟩]
    change stripMove l n m r (l+(n-l)*s) = y
    rw [stripMove_lower hn ⟨by nlinarith [hs.1,hn.1],by nlinarith [hs.2,hn.1]⟩]
    dsimp [s]; field_simp [sub_ne_zero.mpr hm.1.ne',sub_ne_zero.mpr hn.1.ne']; ring
  · let s := (r-y)/(r-m)
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith [h.2]) (by linarith [hm.2]),
      (div_le_one (by linarith [hm.2])).mpr (by linarith)⟩
    rw [stripMove_upper hm ⟨hy,h.2.le⟩]
    change stripMove l n m r (r-(r-n)*s) = y
    rw [stripMove_upper hn ⟨by nlinarith [hs.2,hn.2],by nlinarith [hs.1,hn.2]⟩]
    dsimp [s]; field_simp [sub_ne_zero.mpr hm.2.ne',sub_ne_zero.mpr hn.2.ne']; ring

/-- Cross-sections may collapse or meet a boundary wherever the two
marked curves agree. -/
structure DescendingStrip where
  lower : ℝ → ℝ
  upper : ℝ → ℝ
  src : ℝ → ℝ
  dst : ℝ → ℝ
  hLower : Continuous lower
  hUpper : Continuous upper
  hSrc : Continuous src
  hDst : Continuous dst
  interior : ∀ x, src x ≠ dst x → src x ∈ Ioo (lower x) (upper x) ∧ dst x ∈ Ioo (lower x) (upper x)

namespace DescendingStrip
variable (S : DescendingStrip)
def mid (t : unitInterval) (x : ℝ) := (1-(t:ℝ))*S.src x + (t:ℝ)*S.dst x

theorem mid_inside (t : unitInterval) {x : ℝ} (hx : S.src x ≠ S.dst x) :
    S.mid t x ∈ Ioo (S.lower x) (S.upper x) := by
  have h := S.interior x hx
  exact (convex_Ioo (S.lower x) (S.upper x)) h.1 h.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

theorem mid_eq (t : unitInterval) {x : ℝ} (hx : S.src x = S.dst x) : S.mid t x = S.src x := by
  unfold mid; rw [← hx]; ring

def motion (back : Bool) (t : unitInterval) (p : ProjectionPlane) : ProjectionPlane :=
  let a := if back then S.mid t p.1 else S.src p.1
  let b := if back then S.src p.1 else S.mid t p.1
  (p.1,stripMove (S.lower p.1) a b (S.upper p.1) p.2)

theorem motion_continuous (back : Bool) :
    Continuous (fun z : unitInterval × ProjectionPlane => S.motion back z.1 z.2) := by
  let X := unitInterval × ProjectionPlane
  let x (z : X) := z.2.1
  let y (z : X) := z.2.2
  have hx : Continuous x := continuous_fst.comp continuous_snd
  have hy : Continuous y := continuous_snd.comp continuous_snd
  let a (z : X) := if back then S.mid z.1 (x z) else S.src (x z)
  let b (z : X) := if back then S.src (x z) else S.mid z.1 (x z)
  have ht : Continuous (fun z : X => (z.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have hm : Continuous (fun z : X => S.mid z.1 (x z)) :=
    ((continuous_const.sub ht).mul (S.hSrc.comp hx)).add (ht.mul (S.hDst.comp hx))
  have ha : Continuous a := by cases back; exact S.hSrc.comp hx; exact hm
  have hb : Continuous b := by cases back; exact hm; exact S.hSrc.comp hx
  have hzero (z : X) (h : a z = S.lower (x z) ∨ a z = S.upper (x z)) : b z-a z = 0 := by
    by_cases he : S.src (x z) = S.dst (x z)
    · cases back <;> simp [a,b,S.mid_eq _ he]
    · have hi : a z ∈ Ioo (S.lower (x z)) (S.upper (x z)) := by
        cases back; exact (S.interior _ he).1; exact S.mid_inside _ he
      exact (h.elim hi.1.ne' hi.2.ne).elim
  have h₁ := continuous_layerDisplacement (fun z => a z-S.lower (x z))
    (fun z => y z-S.lower (x z)) (fun z => b z-a z)
    (ha.sub (S.hLower.comp hx)) (hy.sub (S.hLower.comp hx)) (hb.sub ha)
    (fun z h => hzero z (.inl (sub_eq_zero.mp h)))
  have h₂ := continuous_layerDisplacement (fun z => S.upper (x z)-a z)
    (fun z => S.upper (x z)-y z) _ ((S.hUpper.comp hx).sub ha) ((S.hUpper.comp hx).sub hy) h₁
    (fun z h => by rw [hzero z (.inr (sub_eq_zero.mp h).symm),zero_mul])
  simpa only [motion,stripMove,stripFactor,mul_assoc,Pi.add_apply,a,b,x,y] using hx.prodMk (hy.add h₂)

theorem motion_inverse (back : Bool) (t : unitInterval) (p : ProjectionPlane) :
    S.motion (!back) t (S.motion back t p) = p := by
  refine Prod.ext ?_ ?_ <;> try rfl
  by_cases he : S.src p.1 = S.dst p.1
  · cases back <;> simp [motion,S.mid_eq _ he,stripMove]
  · cases back
    · exact stripMove_inverse (S.interior _ he).1 (S.mid_inside t he) _
    · exact stripMove_inverse (S.mid_inside t he) (S.interior _ he).1 _

def isotopy : AmbientIsotopy ProjectionPlane where
  homeomorph t := {
    toFun := S.motion false t
    invFun := S.motion true t
    left_inv := S.motion_inverse false t
    right_inv := S.motion_inverse true t
    continuous_toFun := (S.motion_continuous false).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (S.motion_continuous true).comp (continuous_const.prodMk continuous_id) }
  continuous := S.motion_continuous false
  continuous_symm := S.motion_continuous true
  start := by
    apply Homeomorph.ext
    intro p
    refine Prod.ext ?_ ?_ <;> try rfl
    change (S.motion false 0 p).2 = p.2
    simp [motion,mid,stripMove]

theorem isotopy_center (x : ℝ) :
    S.isotopy.homeomorph 1 (x,S.src x) = (x,S.dst x) := by
  refine Prod.ext ?_ ?_ <;> try rfl
  change stripMove _ _ (S.mid 1 x) _ _ = _
  have hm : S.mid 1 x = S.dst x := by simp [mid]
  rw [hm]
  by_cases h : S.src x = S.dst x
  · simp [← h,stripMove]
  · exact stripMove_center (S.interior _ h).1.1 (S.interior _ h).1.2

def region : Set ProjectionPlane := {p | S.src p.1 ≠ S.dst p.1 ∧ p.2 ∈ Ioo (S.lower p.1) (S.upper p.1)}

theorem isotopy_fixed (t : unitInterval) (p : ProjectionPlane) (hp : p ∉ S.region) :
    S.isotopy.homeomorph t p = p := by
  refine Prod.ext ?_ ?_ <;> try rfl
  change stripMove _ _ (S.mid t p.1) _ _ = p.2
  by_cases he : S.src p.1 = S.dst p.1
  · simp [S.mid_eq _ he,stripMove]
  · apply stripMove_fixed (S.interior _ he).1.1.le (S.interior _ he).1.2.le
    by_contra! hc
    exact hp ⟨he,hc⟩

end DescendingStrip
end
end KnotRemanence
