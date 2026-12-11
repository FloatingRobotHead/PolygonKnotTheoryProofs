module

public import KnotRemanence.PolygonCrossing

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

/-- A spatial crossing at a polygon wall, with its two labelled strands and
height measured in a fixed projection direction. -/
structure PolygonCrossingEvent {I : Type*} [Fintype I] (P : CyclicPolygon I Point3)
    (p : ℝ → I → Point3) (τ : ℝ) where
  left : I
  right : I
  nonadjacent : (P.withPoints (p τ)).Nonadjacent left right
  collision : (P.withPoints (p τ)).EdgeCollision left right
  uniqueEdges : ∀ i j, (P.withPoints (p τ)).Nonadjacent i j →
    (P.withPoints (p τ)).EdgeCollision i j →
    (i = left ∧ j = right) ∨ (i = right ∧ j = left)
  transverseDirections : crossProduct (p τ (P.next left)-p τ left)
    (p τ (P.next right)-p τ right) ≠ 0
  normal : Point3
  normal_ne : normal ≠ 0
  normal_eq_cross : normal = crossProduct (p τ (P.next left)-p τ left)
    (p τ (P.next right)-p τ right)
  leftPosition : ℝ → ℝ
  rightPosition : ℝ → ℝ
  height : ℝ → ℝ
  slope : ℝ
  slope_ne : slope ≠ 0
  height_zero : height τ = 0
  localModel : ∀ᶠ t in 𝓝 τ,
    leftPosition t ∈ Ioo 0 1 ∧ rightPosition t ∈ Ioo 0 1 ∧
    p t left + leftPosition t • (p t (P.next left)-p t left) =
      p t right + rightPosition t • (p t (P.next right)-p t right) + height t • normal
  changesSign : ∀ᶠ t in 𝓝 τ, (τ < t → 0 < slope * height t) ∧
    (t < τ → slope * height t < 0) ∧ (height t = 0 ↔ t = τ)
  regularNearby : ∀ᶠ t in 𝓝 τ, t ≠ τ → (P.withPoints (p t)).HasSimpleEdges

/-- If none of the finitely many wall functions has a stationary zero at τ,
there are no further wall times in a punctured neighborhood of τ. -/
theorem eventual_off_walls_of_transverse_zeros {n : ℕ}
    (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (τ : ℝ)
    (hc : ∀ q : Fin 4 → Fin n, ContinuousAt (fun t => configurationVolume γ q (u t)) τ)
    (hd : ∀ q : Fin 4 → Fin n, Function.Injective q → configurationVolume γ q (u τ) = 0 →
      ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun t => configurationVolume γ q (u t)) b τ) :
    ∀ᶠ t in 𝓝 τ, t ≠ τ → u t ∉ coplanarityWalls γ n := by
  classical
  have hq (q : QuadrupleIndex n) : ∀ᶠ t in 𝓝 τ, t ≠ τ → configurationVolume γ q.val (u t) ≠ 0 := by
    by_cases hz : configurationVolume γ q.val (u τ) = 0
    · obtain ⟨b,hb,hder⟩ := hd q.val q.property hz
      filter_upwards [nonzero_derivative_crossing hder hb hz] with t ht hne
      exact fun he => hne (ht.2.2.mp he)
    · exact ((hc q.val).eventually_ne hz).mono (fun _ h _ => h)
  filter_upwards [eventually_all.mpr hq] with t ht hne
  rintro ⟨q,hq,hz⟩
  exact ht ⟨q,hq⟩ hne hz

/-- Classify a regular coplanarity event of a polygon with at least four
vertices. Harmless events preserve the ambient knot class on a whole
neighborhood. An actual collision gives an isolated transverse double point
with opposite over/under heights on the two sides. -/
theorem regular_polygon_event {n : ℕ} (P : CyclicPolygon (Fin n) Point3) (hn : 4 ≤ n)
    (γ : ℝ → Point3) (u : ℝ → Fin n → ℝ) (τ : ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hu : Continuous u)
    (hinj : Function.Injective (fun i => γ (u τ i)))
    (hb : u τ ∉ badConfigurations γ n)
    (hd : ∀ q : Fin 4 → Fin n, Function.Injective q → configurationVolume γ q (u τ) = 0 →
      ∃ b : ℝ, b ≠ 0 ∧ HasDerivAt (fun t => configurationVolume γ q (u t)) b τ) :
    let p := fun t i => γ (u t i)
    (∀ᶠ t in 𝓝 τ, AmbientRelated (P.withPoints (p τ)).realization
      (P.withPoints (p t)).realization) ∨ Nonempty (PolygonCrossingEvent P p τ) := by
  classical
  let p (t : ℝ) (i : Fin n) := γ (u t i)
  let Q (t : ℝ) := P.withPoints (p t)
  change (∀ᶠ t in 𝓝 τ, AmbientRelated (Q τ).realization (Q t).realization) ∨
    Nonempty (PolygonCrossingEvent P p τ)
  have hp (i : Fin n) : Continuous (fun t => p t i) := by
    have hγ₀ : Continuous γ := continuous_pi (fun j =>
      continuous_iff_continuousAt.mpr (fun t => (hγ j t).continuousAt))
    exact hγ₀.comp ((continuous_apply i).comp hu)
  have htr : ∀ q : Fin 3 → Fin n, Function.Injective q → AffineIndependent ℝ ((Q τ).point ∘ q) :=
    off_bad_affineIndependent_triples γ (u τ) hb
  by_cases hs : (Q τ).HasSimpleEdges
  · left
    obtain ⟨ε,hε,h⟩ := (Q τ).ambientRelated_of_nearby_vertices hs
    have hnear (i : Fin n) : ∀ᶠ t in 𝓝 τ, ‖p t i-p τ i‖ ≤ ε := by
      have hc : Continuous (fun t => ‖p t i-p τ i‖) := ((hp i).sub continuous_const).norm
      have he : ‖p τ i-p τ i‖ < ε := by simpa
      exact (hc.continuousAt.eventually_lt continuousAt_const he).mono (fun _ h => h.le)
    exact (eventually_all.mpr hnear).mono (fun t ht => h (p t) ht)
  · right
    have hbad : ∃ i j, (Q τ).Nonadjacent i j ∧ (Q τ).EdgeCollision i j := by
      by_contra! hh
      exact hs (((Q τ).simple_iff_no_collision hinj htr).2 hh)
    obtain ⟨i,j,hij,hcol⟩ := hbad
    let q : Fin 4 → Fin n := ![i,P.next i,j,P.next j]
    have hq : Function.Injective q := (Q τ).nonadjacent_indices_injective hij
    obtain ⟨s₀,t₀,hs₀,ht₀,he⟩ := (Q τ).collision_in_edge_interiors htr hij hcol
    have htr' : crossProduct (p τ (P.next i)-p τ i) (p τ j-p τ i) ≠ 0 :=
      off_bad_triple_normal_ne_zero γ (u τ) hb _ (hq.comp (Fin.castSucc_injective 3))
    have hcross : crossProduct (p τ (P.next i)-p τ i) (p τ (P.next j)-p τ j) ≠ 0 :=
      crossing_directions_independent _ _ _ _ s₀ t₀ he ht₀.1.ne' htr'
    have hz : configurationVolume γ q (u τ) = 0 := by
      obtain ⟨z,hzi,hzj⟩ := hcol
      exact (Q τ).collision_zero_volume γ (u τ) rfl i j z hzi hzj
    obtain ⟨b,hb',hder⟩ := hd q hq hz
    obtain ⟨N,s,t,h,δ,hN,hNe,_,_,_,_,_,_,hcoord⟩ := local_projected_crossing
      (fun t => p t i) (fun t => p t (P.next i)) (fun t => p t j)
      (fun t => p t (P.next j)) τ (hp i) (hp _) (hp j) (hp _) s₀ t₀ hs₀ ht₀ he hcross
    have hsigned : ∀ᶠ w in 𝓝 τ, (τ < w → 0 < b*h w) ∧
        (w < τ → b*h w < 0) ∧ (h w = 0 ↔ w = τ) := by
      filter_upwards [hcoord,nonzero_derivative_crossing hder hb' hz] with w hw hs
      have hvol : h w * δ w = configurationVolume γ q (u w) := hw.2.2.2.2
      have hrel : (b*h w)*δ w = b*configurationVolume γ q (u w) := by
        rw [mul_assoc,hvol]
      refine ⟨fun ht => ?_,fun ht => ?_,?_⟩
      · rw [← mul_pos_iff_of_pos_right hw.2.2.1,hrel]
        exact hs.1 ht
      · have hh : (b*h w)*δ w < 0 := hrel ▸ hs.2.1 ht
        by_contra! hn
        exact (not_lt_of_ge (mul_nonneg hn hw.2.2.1.le)) hh
      · rw [← hs.2.2,← hvol,mul_eq_zero]
        simp [hw.2.2.1.ne']
    refine ⟨{ left := i
              right := j
              nonadjacent := hij
              collision := hcol
              uniqueEdges := ?_
              transverseDirections := hcross
              normal := N
              normal_ne := hN
              normal_eq_cross := hNe
              leftPosition := s
              rightPosition := t
              height := h
              slope := b
              slope_ne := hb'
              height_zero := (hsigned.self_of_nhds.2.2).mpr rfl
              localModel := hcoord.mono (fun _ hw => ⟨hw.1,hw.2.1,hw.2.2.2.1⟩)
              changesSign := hsigned
              regularNearby := ?_ }⟩
    · intro k l hkl hkl'
      exact polygon_collision_pair_unique_of_off_bad (Q τ) γ (u τ) rfl hb hij hkl hcol hkl'
    · have hoff := eventual_off_walls_of_transverse_zeros γ u τ
        (fun q => ((continuous_configurationVolume γ hγ q).comp hu).continuousAt) hd
      exact hoff.mono (fun w hw hne => (Q w).simple_edges_of_off_walls γ (u w)
        rfl (by omega) (hw hne))

/-- The hypotheses of the local crossing classification are obtained from the
actual coordinate steps used in certified source motions. -/
theorem coordinate_step_polygon_event {m n : ℕ} (P : CyclicPolygon (Fin n) Point3)
    (hn : 4 ≤ n) (γ : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (left right : Fin m) (j : Fin n) (anchors : (Fin m × Fin n) → ℝ) (τ : ℝ)
    (hstart : corner left right j.val anchors ∉ coplanarityWalls γ n)
    (hinj : Function.Injective (fun i => γ (coordinateStep left right j anchors τ i)))
    (hb : coordinateStep left right j anchors τ ∉ badConfigurations γ n) :
    let p := fun t i => γ (coordinateStep left right j anchors t i)
    (∀ᶠ t in 𝓝 τ, AmbientRelated (P.withPoints (p τ)).realization
      (P.withPoints (p t)).realization) ∨ Nonempty (PolygonCrossingEvent P p τ) := by
  apply regular_polygon_event P hn γ (coordinateStep left right j anchors) τ hγ
    (coordinateStep_continuous left right j anchors) hinj hb
  intro q hq hzero
  exact ⟨_,stepVolume_event_derivative_ne_zero γ left right j anchors hstart q hq τ hb hzero,
    stepVolume_hasDerivAt γ hγ left right j anchors q τ⟩

/-- A continuous polygon motion simple on the real interval between a and b
gives ambient equivalence of these two slices. -/
theorem CyclicPolygon.ambientRelated_of_simple_interval {I : Type*}
    [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    (P : CyclicPolygon I Point3) (p : ℝ → I → Point3) (a b : ℝ) (hab : a ≤ b)
    (hp : ∀ i, Continuous (fun t => p t i))
    (hs : ∀ t ∈ Icc a b, (P.withPoints (p t)).HasSimpleEdges) :
    AmbientRelated (P.withPoints (p a)).realization (P.withPoints (p b)).realization := by
  let c : Path a b := Path.segment a b
  have hmem (t : unitInterval) : c t ∈ Icc a b := by
    rw [← segment_eq_Icc hab]
    exact lineMap_mem_segment ℝ a b t.property
  have h := P.ambientRelated_of_simple_motion (fun t => p (c t))
    (fun i => (hp i).comp c.continuous) (fun t => hs (c t) (hmem t))
  change AmbientRelated (P.withPoints (p (c 0))).realization (P.withPoints (p (c 1))).realization at h
  have h₀ : c 0 = a := c.source
  have h₁ : c 1 = b := c.target
  rw [h₀,h₁] at h
  exact h

/-- The two resolutions are well-defined ambient equivalence classes on
sufficiently short left and right intervals of a certified crossing. -/
theorem PolygonCrossingEvent.stable_sided_resolutions {I : Type*}
    [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    {P : CyclicPolygon I Point3} {p : ℝ → I → Point3} {τ : ℝ}
    (e : PolygonCrossingEvent P p τ) (hp : ∀ i, Continuous (fun t => p t i)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ a b : ℝ, a ≤ b →
        ((τ-ε < a ∧ b < τ) ∨ (τ < a ∧ b < τ+ε)) →
        AmbientRelated (P.withPoints (p a)).realization (P.withPoints (p b)).realization := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp e.regularNearby
  refine ⟨ε,hε,fun a b hab hside => P.ambientRelated_of_simple_interval p a b hab hp ?_⟩
  intro x hx
  have hball : x ∈ Metric.ball τ ε := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    rcases hside with h | h <;> constructor <;> linarith [hx.1,hx.2,h.1,h.2]
  exact hsub hball (by
    rcases hside with h | h
    · exact ne_of_lt (hx.2.trans_lt h.2)
    · exact ne_of_gt (h.1.trans_le hx.1))

end
end KnotRemanence
