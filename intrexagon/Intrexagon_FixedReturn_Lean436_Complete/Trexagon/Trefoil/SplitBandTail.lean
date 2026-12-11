import TrexagonCompat
import Trefoil.BandLongitudinalSlide
import Trefoil.SplitComponentDisk

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩
open private nonzero_of_model from Trefoil.IsolatedBandSphere

noncomputable def bandTail (D : (ℝ × ℂ) ≃ₜ Space) (k a : ℝ) : Set Space :=
  (D ∘ chordBand k) '' {p : Time × Time | a≤p.1.val}

theorem separate_band_tail (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (outside : ∀ p∈O, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) {k : ℝ} (nk : k≠0) (sk : |k|<1/4)
    {S T : Set Space} (labels : S∪T=bandSmoothing (D ∘ chordBand k) (railClosure D O k))
    (cap : ∀ u : Time, D (chordBand k (1,u))∈T) (split : SphereSeparated S T)
    {a : ℝ} (ha : a∈Ioo (0:ℝ) 1) : SphereSeparated S (T∪bandTail D k a) := by
  obtain ⟨W,r,rp,inner,outer⟩ := split
  let B (p : Time × Time) := D (chordBand k p)
  have cont : Continuous B := by unfold B chordBand; fun_prop
  have near : ∀ᶠ z : Time in 𝓝 1, ∀ u∈(univ : Set Time), W (B (z,u))∈(closedBall 0 r)ᶜ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    exact (W.continuous.comp cont).continuousAt.eventually (isClosed_closedBall.isOpen_compl.mem_nhds (outer (cap u)))
  obtain ⟨d,dp,around⟩ := Metric.eventually_nhds_iff.mp near
  let b := max (1-d/2) (1/2)
  have hb : b∈Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_right ..),
    max_lt (by linarith) (by norm_num)⟩
  have tail {z : Time} (h : b≤z.val) (u : Time) : W (B (z,u))∈(closedBall 0 r)ᶜ := by
    apply around _ _ (mem_univ u)
    change dist z.val 1 < d
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr z.property.2)]
    linarith [le_max_left (1-d/2) (1/2:ℝ)]
  obtain ⟨J,f,inc,mark,fixed,act⟩ := band_slide_mark nk sk ha hb
  let H := D.symm.trans (J.trans D)
  have eq (p : ℝ × ℂ) : H (D p)=D (J p) := by change D (J (D.symm (D p)))=_; rw [D.symm_apply_apply]
  have keep : EqOn H id (S∪T) := by
    rw [labels,surgery_on_fixed_exterior D O outside sk]
    rintro _ (⟨p,hp,rfl⟩|⟨⟨z,u⟩,hz,rfl⟩)
    · rw [eq,fixed _ (outside _ hp)]; rfl
    · change H (D (chordBand 0 (z,u)))=D (chordBand 0 (z,u))
      rw [eq,fixed]
      rcases (show z=0 ∨ z=1 from hz) with rfl|rfl
      · exact .inl (by rfl)
      · exact .inr (.inl (by rfl))
  refine ⟨H.trans W,r,rp,fun x hx => ?_,fun x hx => ?_⟩
  · change W (H x)∈_; rw [keep (Or.inl hx)]; exact inner hx
  · change W (H x)∈_
    rcases hx with ht|⟨⟨z,u⟩,hz,rfl⟩
    · rw [keep (Or.inr ht)]; exact outer ht
    · change W (H (D (chordBand k (z,u))))∈_
      rw [eq,act]
      have ub := inc.monotone (show (⟨a,Ioo_subset_Icc_self ha⟩ : Time)≤z from hz)
      exact tail ((mark ⟨a,Ioo_subset_Icc_self ha⟩ rfl) ▸ ub) u

theorem MarkedCrossingChart.splitting_sphere_avoids_band_tail {K : AnalyticKnot}
    {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, SphereSeparated (range (C.smoothingCircle s true))
      (range (C.smoothingCircle s false)) → ∀ a∈Ioo (0:ℝ) 1,
      SphereSeparated (range (C.smoothingCircle s true))
        (range (C.smoothingCircle s false)∪bandTail (C.box s) (C.height s) a) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.local_tangle,C.common_oriented_surgery,small.filter_mono nhdsWithin_le_nhds] with s model surgery sk
  intro sep a ha
  obtain ⟨same,_,feet⟩ := surgery (C.height s) sk
  exact separate_band_tail (C.box s) (cylinderExterior (C.box s) (E.D.family s)) (fun _ h => h.2)
    (nonzero_of_model model) sk ((union_comm ..).trans same.symm)
    (fun u => (feet false (1,u)).mpr rfl) sep ha

theorem MarkedCrossingChart.unknot_component_disk_avoids_band_tail {K : AnalyticKnot}
    {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, SphereSeparated (range (C.smoothingCircle s true))
      (range (C.smoothingCircle s false)) → IsUnknot (range (C.smoothingCircle s true)) →
      ∀ a∈Ioo (0:ℝ) 1, ∃ F : Space ≃ₜ Space, F '' range (C.smoothingCircle s true)=roundCircle ∧
        Disjoint (F ⁻¹' equatorialDisk) (range (C.smoothingCircle s false)∪bandTail (C.box s) (C.height s) a) := by
  filter_upwards [C.splitting_sphere_avoids_band_tail,C.smoothingCircles_trace.filter_mono nhdsWithin_le_nhds]
    with s sep tr
  exact fun split unk a ha => split_unknot_spanning_disk unk (isCompact_range (tr.1 true).1.continuous) (sep split a ha)

end
end Trefoil.Tangle
