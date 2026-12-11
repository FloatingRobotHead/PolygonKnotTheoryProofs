import TrexagonCompat
import DirectBandObstruction
import Mathlib.Analysis.Convex.GaugeRescale

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

abbrev XYZ := ℝ × (ℝ × ℝ)

noncomputable def material : XYZ ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.equivRealProdCLM.symm

noncomputable def chart (J : (ℝ × ℂ) ≃ₜ Space) := material.toHomeomorph.trans J

noncomputable def core (q : Time × Time) : XYZ := (q.1.val, q.2.val, 0)

theorem material_core (q : Time × Time) : material (core q) = coord q := by
  apply Prod.ext rfl
  apply Complex.ext <;> rfl

noncomputable def box (d : ℝ) : Set XYZ :=
  Icc (-d) (1+d) ×ˢ (Icc (-d) (1+d) ×ˢ Icc (-d) d)

noncomputable def inside (d : ℝ) : Set XYZ :=
  Ioo (-d) (1+d) ×ˢ (Ioo (-d) (1+d) ×ˢ Ioo (-d) d)

theorem box_interior (d : ℝ) : interior (box d) = inside d := by
  simp only [box, inside, interior_prod_eq, interior_Icc]

theorem box_compact (d : ℝ) : IsCompact (box d) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem core_inside {d : ℝ} (hd : 0 < d) (q : Time × Time) : core q ∈ inside d := by
  obtain ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩ := q
  change (_ < x ∧ x < _) ∧ (_ < y ∧ y < _) ∧ (-d < 0 ∧ 0 < d)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, hd⟩

private noncomputable def clip (x : ℝ) : Time := ⟨max 0 (min 1 x), le_max_left _ _,
  max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_dist {d x : ℝ} (hd : 0 ≤ d) (hx : x ∈ Icc (-d) (1+d)) :
    dist x (clip x).val ≤ d := by
  obtain ⟨lo, hi⟩ := hx
  simp only [Real.dist_eq, clip, abs_le, min_def, max_def]
  split_ifs <;> constructor <;> linarith

theorem small_box {U : Set (ℝ × ℂ)} (op : IsOpen U) (cover : ∀ q, coord q ∈ U) :
    ∃ d > (0 : ℝ), ∀ p ∈ box d, material p ∈ U := by
  have cc : Continuous core :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)
  have incl : range core ⊆ material ⁻¹' U := by
    rintro _ ⟨q,rfl⟩
    change material (core q) ∈ U
    rw [material_core]
    exact cover q
  obtain ⟨ε,hε,near⟩ := (isCompact_range cc).exists_thickening_subset_open
    (op.preimage material.continuous) incl
  refine ⟨ε/2,by linarith,fun p hp => near ?_⟩
  obtain ⟨hx,hy,hz⟩ := hp
  refine mem_thickening_iff.mpr ⟨_,mem_range_self (f := core) (clip p.1,clip p.2.1),?_⟩
  change max (dist p.1 (clip p.1).val)
    (max (dist p.2.1 (clip p.2.1).val) (dist p.2.2 0)) < ε
  have hhalf : 0 ≤ ε/2 := by linarith
  have h := clip_dist hhalf hx
  have k := clip_dist hhalf hy
  have z : dist p.2.2 0 ≤ ε/2 := by
    simpa [Real.dist_eq, abs_le] using! hz
  exact lt_of_le_of_lt (max_le h (max_le k z)) (by linarith)

theorem round_ball (J : (ℝ × ℂ) ≃ₜ Space) {d : ℝ} (hd : 0 < d) :
    ∃ W : Space ≃ₜ Space, W '' (chart J '' box d) = closedBall 0 1 ∧
      W '' (chart J '' inside d) = ball 0 1 ∧
      W '' (chart J '' frontier (box d)) = sphere 0 1 := by
  let F := material.trans packLinear
  have cv : Convex ℝ (box d) := (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have compact := (box_compact d).image F.continuous
  have interior_eq : interior (F '' box d) = F '' inside d := by
    exact (F.toHomeomorph.image_interior _).symm.trans (congrArg (Set.image F) (box_interior d))
  obtain ⟨H,hin,hclosed,hwall⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (cv.linear_image F.toLinearMap) (interior_eq ▸ ⟨_,mem_image_of_mem F (core_inside hd (0,0))⟩)
    compact.isBounded
  change H '' closure (F '' box d) = _ at hclosed
  change H '' interior (F '' box d) = _ at hin
  change H '' frontier (F.toHomeomorph '' box d) = _ at hwall
  rw [compact.isClosed.closure_eq] at hclosed
  rw [interior_eq] at hin
  rw [← F.toHomeomorph.image_frontier] at hwall
  let W := ((chart J).symm.trans F.toHomeomorph).trans H
  have cancel (T : Set XYZ) : W '' (chart J '' T) = H '' (F '' T) := by
    rw [image_image,image_image]
    apply congrArg (fun f : XYZ → Space => f '' T)
    funext p
    change H (F ((chart J).symm (chart J p))) = H (F p)
    rw [Homeomorph.symm_apply_apply]
  exact ⟨W,(cancel _).trans hclosed,(cancel _).trans hin,(cancel _).trans hwall⟩

noncomputable def rails : Set XYZ := {p | p.2 = (0,0) ∨ p.2 = (1,0)}

noncomputable def caps : Set XYZ := {p | (p ∈ rails ∧ p.1 ∉ Icc 0 1) ∨
  ((p.1 = 0 ∨ p.1 = 1) ∧ p.2.1 ∈ Icc 0 1 ∧ p.2.2 = 0)}

private theorem plane_eq (q : ℝ × ℝ) (a : ℝ) :
    Complex.equivRealProdCLM.symm q = (a : ℂ) ↔ q = (a,0) := by
  constructor
  · intro h
    exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  · rintro rfl
    apply Complex.ext <;> rfl

private theorem rails_iff (p : XYZ) :
    ((material p).2 = 0 ∨ (material p).2 = 1) ↔ p ∈ rails := by
  change (Complex.equivRealProdCLM.symm p.2 = 0 ∨ _) ↔ _
  simpa [rails] using! (or_congr (plane_eq p.2 0) (plane_eq p.2 1))

private theorem real_segment (p : XYZ) :
    (∃ u : Time, (material p).2 = (u.val : ℂ)) ↔ p.2.1 ∈ Icc 0 1 ∧ p.2.2 = 0 := by
  constructor
  · rintro ⟨u,hu⟩
    have e := (plane_eq p.2 u.val).mp hu
    exact ⟨(congrArg Prod.fst e).symm ▸ u.property, congrArg Prod.snd e⟩
  · rintro ⟨hu,hz⟩
    exact ⟨⟨_,hu⟩,(plane_eq _ _).mpr (Prod.ext rfl hz)⟩

noncomputable def exterior (J : (ℝ × ℂ) ≃ₜ Space) (d : ℝ) (S : Set Space) := S \ (chart J '' inside d)

theorem two_fillings (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rn : RailNeighborhood S J) :
    ∃ d > (0 : ℝ),
      (∀ p ∈ box d, (chart J p ∈ S ↔ p ∈ rails) ∧
        (chart J p ∈ range (A false) ∪ range (A true) ↔ p ∈ caps)) ∧
      exterior J d S = exterior J d (range (A false) ∪ range (A true)) ∧
      S = exterior J d S ∪ chart J '' (box d ∩ rails) ∧
      range (A false) ∪ range (A true) = exterior J d S ∪ chart J '' (box d ∩ caps) := by
  obtain ⟨U,op,cover,near⟩ := rn
  obtain ⟨d,hd,hs⟩ := small_box op cover
  have localTrace (p) (hp : p ∈ box d) :
      (chart J p ∈ S ↔ p ∈ rails) ∧
      (chart J p ∈ range (A false) ∪ range (A true) ↔ p ∈ caps) := by
    have t := local_surgery_coordinates std.forward_surgery J U (fun _ => rfl) near
      (material p) (hs p hp)
    exact ⟨(near _ (hs p hp)).trans (rails_iff p), t.trans (or_congr
      (and_congr_left fun _ => rails_iff p) (and_congr_right fun _ => real_segment p))⟩
  have extEq : exterior J d S = exterior J d (range (A false) ∪ range (A true)) := by
    ext x
    by_cases hx : x ∈ chart J '' inside d
    · simp [exterior,hx]
    · have off : x ∉ range (J ∘ coord) := by
        rintro ⟨q,rfl⟩
        exact hx ⟨core q,core_inside hd q,congrArg J (material_core q)⟩
      obtain ⟨V,_,hxV,_,eq⟩ := exterior_neighborhood_of_surgery std.band_embedded.continuous
        std.forward_surgery off
      have h := Set.ext_iff.mp eq x
      simpa [exterior,hx,hxV] using! h
  have assemble (K : Set Space) (T : Set XYZ)
      (tr : ∀ p ∈ box d, chart J p ∈ K ↔ p ∈ T) :
      K = exterior J d K ∪ chart J '' (box d ∩ T) := by
    ext x
    constructor
    · intro hx
      by_cases hi : x ∈ chart J '' inside d
      · obtain ⟨p,hp,rfl⟩ := hi
        have b := interior_subset (box_interior d ▸ hp : p ∈ interior (box d))
        exact Or.inr ⟨p,⟨b,(tr p b).mp hx⟩,rfl⟩
      · exact Or.inl ⟨hx,hi⟩
    · rintro (h | ⟨p,⟨hp,ht⟩,rfl⟩)
      · exact h.1
      · exact (tr p hp).mpr ht
  exact ⟨d,hd,localTrace,extEq,assemble S rails (fun p h => (localTrace p h).1),
    by rw [extEq]; exact assemble _ caps (fun p h => (localTrace p h).2)⟩

end
end TrexagonTransfer.MarkedBandBall
