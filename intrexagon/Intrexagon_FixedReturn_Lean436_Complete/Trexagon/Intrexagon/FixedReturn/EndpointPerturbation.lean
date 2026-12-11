import Intrexagon.FixedReturn.GraphFamilyMotion
import Intrexagon.FixedReturn.HeightGraph
import Intrexagon.FixedReturn.OriginalResolution

/-!
# Moving the left endpoint of an existing private chord

On a fixed height interval the shortened chord retains the original graph
before its new left endpoint, then follows the literal chord to the fixed
right endpoint.  Restricting the moving endpoint below an interior level
keeps the denominator nonzero and requires only continuity of the graph.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric
open scoped Topology
noncomputable section

/-- Restore the original prefix before `c` and keep the chord from `g c`
to the fixed right endpoint `g d`. -/
def shortenedChord (g : ℝ → Space) (d c x : ℝ) : Space :=
  if x ≤ c then g x else edge (g c) (g d) ((x-c)/(d-c))

theorem shortenedChord_before (g : ℝ → Space) (d : ℝ) {c x : ℝ} (xc : x ≤ c) :
    shortenedChord g d c x = g x := by
  simp only [shortenedChord,ite_eq_left xc]

theorem shortenedChord_on_chord (g : ℝ → Space) (d : ℝ) {c x : ℝ} (cx : c ≤ x) :
    shortenedChord g d c x = edge (g c) (g d) ((x-c)/(d-c)) := by
  rcases cx.eq_or_lt with same | after
  · subst x
    simp [shortenedChord,edge]
  · simp only [shortenedChord,ite_eq_right (not_le_of_gt after)]

theorem shortenedChord_endpoints (g : ℝ → Space) {l c d : ℝ}
    (lc : l ≤ c) (cd : c < d) :
    shortenedChord g d c l = g l ∧ shortenedChord g d c d = g d := by
  refine ⟨shortenedChord_before g d lc,?_⟩
  rw [shortenedChord_on_chord g d cd.le,div_self (sub_pos.mpr cd).ne']
  simp [edge]

/-- The actual piecewise family is jointly continuous in its moving
left endpoint and in the fixed source-height coordinate. -/
theorem shortenedChord_joint_continuous {g : ℝ → Space} (cg : Continuous g)
    {l m d : ℝ} (md : m < d) :
    Continuous (fun z : Icc l m × Icc l d => shortenedChord g d z.1 z.2) := by
  have cc : Continuous (fun z : Icc l m × Icc l d => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have cx : Continuous (fun z : Icc l m × Icc l d => (z.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have fraction : Continuous (fun z : Icc l m × Icc l d =>
      ((z.2 : ℝ)-(z.1 : ℝ))/(d-(z.1 : ℝ))) :=
    (cx.sub cc).div (continuous_const.sub cc)
      (fun z => (sub_pos.mpr (z.1.property.2.trans_lt md)).ne')
  have chord : Continuous (fun z : Icc l m × Icc l d =>
      edge (g z.1) (g d) (((z.2 : ℝ)-(z.1 : ℝ))/(d-(z.1 : ℝ)))) := by
    unfold edge
    exact ((continuous_const.sub fraction).smul (cg.comp cc)).add
      (fraction.smul continuous_const)
  apply (cg.comp cx).if_le chord cx cc
  intro z same
  change g z.2 = edge (g z.1) (g d) (((z.2 : ℝ)-(z.1 : ℝ))/(d-(z.1 : ℝ)))
  rw [same]
  simp [edge]

/-- The shortened chord retains the exact original private height. -/
theorem shortenedChord_height (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {l c d x : ℝ} (lc : l ≤ c) (cd : c < d) (hx : x ∈ Icc l d)
    (height : ∀ y ∈ Icc l d, p (g y) = y) :
    p (shortenedChord g d c x) = x := by
  by_cases before : x ≤ c
  · rw [shortenedChord_before g d before]
    exact height x hx
  · rw [shortenedChord_on_chord g d (lt_of_not_ge before).le]
    have hc := height c ⟨lc,cd.le⟩
    have hd := height d ⟨lc.trans cd.le,le_rfl⟩
    simp only [edge,map_add,map_smul,smul_eq_mul,hc,hd]
    field_simp [(sub_pos.mpr cd).ne']
    ring

theorem shortenedChord_injOn (g : ℝ → Space) (p : Space →L[ℝ] ℝ)
    {l c d : ℝ} (lc : l ≤ c) (cd : c < d)
    (height : ∀ y ∈ Icc l d, p (g y) = y) :
    InjOn (shortenedChord g d c) (Icc l d) := by
  intro x hx y hy same
  have heights := congrArg p same
  simpa only [shortenedChord_height g p lc cd hx height,
    shortenedChord_height g p lc cd hy height] using heights

/-- Exact trace: the restored original prefix and the shorter literal
chord, with both common endpoints included. -/
theorem shortenedChord_image (g : ℝ → Space) {l c d : ℝ}
    (lc : l ≤ c) (cd : c < d) :
    shortenedChord g d c '' Icc l d =
      g '' Icc l c ∪ edge (g c) (g d) '' Icc (0 : ℝ) 1 := by
  have positive : 0 < d-c := sub_pos.mpr cd
  ext Y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases before : x ≤ c
    · exact Or.inl ⟨x,⟨hx.1,before⟩,(shortenedChord_before g d before).symm⟩
    · have after : c ≤ x := (lt_of_not_ge before).le
      exact Or.inr ⟨(x-c)/(d-c),
        ⟨div_nonneg (sub_nonneg.mpr after) positive.le,
          (div_le_one positive).mpr (sub_le_sub_right hx.2 c)⟩,
        (shortenedChord_on_chord g d after).symm⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨u,hu,rfl⟩)
    · exact ⟨x,⟨hx.1,hx.2.trans cd.le⟩,shortenedChord_before g d hx.2⟩
    · let x := c+u*(d-c)
      have cx : c ≤ x := by dsimp [x]; nlinarith [hu.1,positive]
      have xd : x ≤ d := by dsimp [x]; nlinarith [hu.2,positive]
      refine ⟨x,⟨lc.trans cx,xd⟩,?_⟩
      rw [shortenedChord_on_chord g d cx]
      have fraction : (x-c)/(d-c)=u := by
        dsimp only [x]
        rw [add_sub_cancel_left,mul_div_cancel_right₀ _ positive.ne']
      rw [fraction]

theorem shortenedChord_original_cut_image (g : ℝ → Space) {l d : ℝ} (ld : l < d) :
    shortenedChord g d l '' Icc l d = edge (g l) (g d) '' Icc (0 : ℝ) 1 := by
  rw [shortenedChord_image g le_rfl ld]
  apply union_eq_right.mpr
  rintro Y ⟨x,hx,rfl⟩
  have same : x=l := le_antisymm hx.2 hx.1
  subst x
  exact ⟨0,by simp,by simp [edge]⟩

/-- Moving the left endpoint slightly to the right gives a genuine
relative ambient isotopy. Only clearance of the original full chord is
assumed; compactness supplies clearance of the actual displacement tracks. -/
theorem shortenedChord_nearby_ambient (g : ℝ → Space) (cg : Continuous g)
    (p : Space →L[ℝ] ℝ) {l m d : ℝ} (lm : l ≤ m) (md : m < d)
    (height : ∀ x ∈ Icc l d, p (g x) = x)
    (R : Set Space) (closedR : IsClosed R)
    (clear : Disjoint (edge (g l) (g d) '' Icc (0 : ℝ) 1) R) :
    ∀ᶠ c : Icc l m in 𝓝 ⟨l,left_mem_Icc.mpr lm⟩,
      AmbientIsotopicFixing (R ∪ {Y : Space | p Y ≤ l ∨ d ≤ p Y})
        (edge (g l) (g d) '' Icc (0 : ℝ) 1)
        (g '' Icc l c ∪ edge (g c) (g d) '' Icc (0 : ℝ) 1) := by
  let F (c : Icc l m) (x : Icc l d) := shortenedChord g d c x
  let initial : Icc l m := ⟨l,left_mem_Icc.mpr lm⟩
  have ld : l < d := lm.trans_lt md
  have rangeF (c : Icc l m) : range (F c) =
      g '' Icc l c ∪ edge (g c) (g d) '' Icc (0 : ℝ) 1 := by
    rw [show range (F c) = shortenedChord g d c '' Icc l d from
      (image_eq_range _ _).symm]
    exact shortenedChord_image g c.property.1 (c.property.2.trans_lt md)
  have initialRange : range (F initial) = edge (g l) (g d) '' Icc (0 : ℝ) 1 := by
    rw [show range (F initial) = shortenedChord g d l '' Icc l d from
      (image_eq_range _ _).symm]
    exact shortenedChord_original_cut_image g ld
  have motion := height_graphs_nearby_ambient ld.le p F initial
    (shortenedChord_joint_continuous cg md)
    (fun c x => shortenedChord_height g p c.property.1
      (c.property.2.trans_lt md) x.property height)
    (fun c => ⟨(shortenedChord_endpoints g c.property.1 (c.property.2.trans_lt md)).1.trans
        (shortenedChord_endpoints g le_rfl ld).1.symm,
      (shortenedChord_endpoints g c.property.1 (c.property.2.trans_lt md)).2.trans
        (shortenedChord_endpoints g le_rfl ld).2.symm⟩)
    R closedR (fun x outside => disjoint_left.mp clear
      (initialRange ▸ mem_range_self x) outside)
  filter_upwards [motion] with c hc
  simpa only [initialRange,rangeF] using hc

namespace HeightCoordinates

/-- The one-sided endpoint perturbation for the actual original curve.
The restored part is precisely the original source arc, not a new graph
chosen independently of the original embedding. -/
theorem left_endpoint_nearby_ambient
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c m d : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (hd : d ∈ Icc l r)
    (cm : c ≤ m) (md : m < d)
    (R : Set Space) (closedR : IsClosed R) (clear : Disjoint (chordTrace K.curve c d) R) :
    ∀ᶠ s : Icc c m in 𝓝 ⟨c,left_mem_Icc.mpr cm⟩,
      AmbientIsotopicFixing
        (R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y})
        (chordTrace K.curve c d)
        (K.curve '' Icc c s ∪ chordTrace K.curve s d) := by
  have hm : m ∈ Icc l r := ⟨hc.1.trans cm,md.le.trans hd.2⟩
  have heightCM : p (K.curve c) ≤ p (K.curve m) := H.increasing.monotoneOn hc hm cm
  have heightMD : p (K.curve m) < p (K.curve d) := H.increasing hm hd md
  have source (s : Icc c m) : (s : ℝ) ∈ Icc l r :=
    ⟨hc.1.trans s.property.1,s.property.2.trans hm.2⟩
  let toHeight (s : Icc c m) : Icc (p (K.curve c)) (p (K.curve m)) :=
    ⟨p (K.curve s),H.increasing.monotoneOn hc (source s) s.property.1,
      H.increasing.monotoneOn (source s) hm s.property.2⟩
  have continuousHeight : Continuous toHeight :=
    (p.continuous.comp (K.analytic.continuous.comp continuous_subtype_val)).subtype_mk _
  have graphHeight (x : ℝ) (hx : x ∈ Icc (p (K.curve c)) (p (K.curve d))) :
      p (H.graph x)=x := H.graph_height
    ⟨(H.increasing.monotoneOn (left_mem_Icc.mpr H.order.le) hc hc.1).trans hx.1,
      hx.2.trans (H.increasing.monotoneOn hd (right_mem_Icc.mpr H.order.le) hd.2)⟩
  have graphClear : Disjoint
      (edge (H.graph (p (K.curve c))) (H.graph (p (K.curve d))) '' Icc (0 : ℝ) 1) R := by
    simpa only [H.graph_at hc,H.graph_at hd,chordTrace] using clear
  have near := shortenedChord_nearby_ambient H.graph H.continuous_graph p
    heightCM heightMD graphHeight R closedR graphClear
  have motion := (continuousHeight.continuousAt (x:=⟨c,left_mem_Icc.mpr cm⟩)).eventually near
  filter_upwards [motion] with s hs
  change AmbientIsotopicFixing
    (R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y})
    (edge (H.graph (p (K.curve c))) (H.graph (p (K.curve d))) '' Icc (0 : ℝ) 1)
    (H.graph '' Icc (p (K.curve c)) (p (K.curve s)) ∪
      edge (H.graph (p (K.curve s))) (H.graph (p (K.curve d))) '' Icc (0 : ℝ) 1) at hs
  rw [H.graph_image hc (source s) s.property.1,H.graph_at hc,H.graph_at hd,H.graph_at (source s)] at hs
  exact hs

/-- The same genuine ambient motion fixes and preserves every retained
piece covered by the closed obstacle or the exterior private heights. -/
theorem left_endpoint_nearby_ambient_union
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c m d : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (hd : d ∈ Icc l r)
    (cm : c ≤ m) (md : m < d)
    (R : Set Space) (closedR : IsClosed R) (clear : Disjoint (chordTrace K.curve c d) R)
    (S : Set Space)
    (fixed : S ⊆ R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y}) :
    ∀ᶠ s : Icc c m in 𝓝 ⟨c,left_mem_Icc.mpr cm⟩,
      AmbientIsotopicFixing
        (R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y})
        (S ∪ chordTrace K.curve c d)
        (S ∪ (K.curve '' Icc c s ∪ chordTrace K.curve s d)) := by
  filter_upwards [H.left_endpoint_nearby_ambient hc hd cm md R closedR clear] with s hs
  exact relative_isotopy_union_preserving hs fixed

/-- There is an actual nonempty right-hand source interval in which every
new left endpoint gives the stated relative ambient equivalence. -/
theorem left_endpoint_interval_ambient
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (hd : d ∈ Icc l r)
    (cd : c < d)
    (R : Set Space) (closedR : IsClosed R) (clear : Disjoint (chordTrace K.curve c d) R) :
    ∃ e ∈ Ioo c d, ∀ s ∈ Icc c e,
      AmbientIsotopicFixing
        (R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y})
        (chordTrace K.curve c d)
        (K.curve '' Icc c s ∪ chordTrace K.curve s d) := by
  let m := (c+d)/2
  have cm : c < m := by dsimp [m]; linarith
  have md : m < d := by dsimp [m]; linarith
  obtain ⟨ε,positive,near⟩ := Metric.mem_nhds_iff.mp
    (H.left_endpoint_nearby_ambient hc hd cm.le md R closedR clear)
  let η := min ((m-c)/2) (ε/2)
  have ηpos : 0 < η := lt_min (half_pos (sub_pos.mpr cm)) (half_pos positive)
  have ηsmall : η < ε := (min_le_right _ _).trans_lt (half_lt_self positive)
  have ηmid : η < m-c := (min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr cm))
  refine ⟨c+η,⟨by linarith,by linarith⟩,?_⟩
  intro s hs
  have sm : s ≤ m := by linarith [hs.2]
  apply near (a:=⟨s,hs.1,sm⟩)
  change dist s c < ε
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
  linarith [hs.2]

/-- The open interval version for a full retained trace.  All retained
points remain fixed throughout each constructed ambient isotopy. -/
theorem left_endpoint_interval_ambient_union
    {K : AnalyticKnot} {p : Space →L[ℝ] ℝ} {l r c d : ℝ}
    (H : HeightCoordinates K p l r) (hc : c ∈ Icc l r) (hd : d ∈ Icc l r)
    (cd : c < d)
    (R : Set Space) (closedR : IsClosed R) (clear : Disjoint (chordTrace K.curve c d) R)
    (S : Set Space)
    (fixed : S ⊆ R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y}) :
    ∃ e ∈ Ioo c d, ∀ s ∈ Icc c e,
      AmbientIsotopicFixing
        (R ∪ {Y : Space | p Y ≤ p (K.curve c) ∨ p (K.curve d) ≤ p Y})
        (S ∪ chordTrace K.curve c d)
        (S ∪ (K.curve '' Icc c s ∪ chordTrace K.curve s d)) := by
  obtain ⟨e,inside,motion⟩ := H.left_endpoint_interval_ambient hc hd cd R closedR clear
  exact ⟨e,inside,fun s hs => relative_isotopy_union_preserving (motion s hs) fixed⟩

end HeightCoordinates

end
end Trefoil.FixedReturn
