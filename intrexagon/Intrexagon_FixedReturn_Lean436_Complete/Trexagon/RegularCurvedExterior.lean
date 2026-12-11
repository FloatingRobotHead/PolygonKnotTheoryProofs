import TrexagonCompat
import Trefoil.CutMovie
import PhysicalEventApproximation
import RegularSourceGraphs

namespace Trefoil.RegularResolution
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def curvedRetainedParams {n : ℕ} (a : ℝ) (cuts : Fin n → ℝ × ℝ) (s : ℝ) : Set ℝ :=
  {u ∈ Icc a s | ∀ j, u ∉ Ioo (cuts j).1 (cuts j).2}

theorem curvedRetainedParams_compact {n : ℕ} (a : ℝ) (cuts : Fin n → ℝ × ℝ) (s : ℝ) :
    IsCompact (curvedRetainedParams a cuts s) := by
  have eq : curvedRetainedParams a cuts s =
      Icc a s ∩ ⋂ j, (Ioo (cuts j).1 (cuts j).2)ᶜ := by
    ext u
    simp only [curvedRetainedParams, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_iInter fun _ => isOpen_Ioo.isClosed_compl)

theorem curved_source_decomposition {n : ℕ} (K : AnalyticKnot) (a s : ℝ)
    (cuts : Fin n → ℝ × ℝ)
    (inside : ∀ j, a ≤ (cuts j).1 ∧ (cuts j).2 ≤ s) :
    K.curve '' Icc a s = K.curve '' curvedRetainedParams a cuts s ∪
      ⋃ j, K.curve '' Icc (cuts j).1 (cuts j).2 := by
  classical
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    by_cases kept : ∀ j, u ∉ Ioo (cuts j).1 (cuts j).2
    · exact Or.inl ⟨u, ⟨hu, kept⟩, rfl⟩
    · push_neg at kept
      obtain ⟨j, hj⟩ := kept
      exact Or.inr (mem_iUnion.mpr ⟨j, u, Ioo_subset_Icc_self hj, rfl⟩)
  · rintro (⟨u, hu, rfl⟩ | hx)
    · exact ⟨u, hu.1, rfl⟩
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp hx
      exact ⟨u, ⟨(inside j).1.trans hu.1, hu.2.trans (inside j).2⟩, rfl⟩

end
end Trefoil.RegularResolution

namespace Trefoil.Slide.SourceFan
open Set Filter Metric RegularResolution OneHole.Extraction
open scoped Topology
noncomputable section

theorem curved_cuts_marked_motion {K : AnalyticKnot} {a b : ℝ} {n : ℕ}
    (F : SourceFan K a b) (ha : a ∈ Ico (0 : ℝ) 1)
    (cuts : Fin n → ℝ × ℝ) (ends : ∀ j, (cuts j).2 < b)
    (cover : ∀ u ∈ physicalSites K a b, ∃ j, u ∈ Ioo (cuts j).1 (cuts j).2)
    (T : Set Space) (compactT : IsCompact T)
    (missT : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ c : ℝ, a < c ∧ c < b ∧ (∀ j, (cuts j).2 ≤ c) ∧
      ∀ᶠ s in 𝓝 b, MarkedReturnMotion
        (K.curve '' curvedRetainedParams a cuts c ∪ T)
        (K.curve '' curvedRetainedParams a cuts b)
        (K.curve '' curvedRetainedParams a cuts s)
        (K.curve a) (K.curve b) (K.curve s) := by
  classical
  let allEnds : Finset ℝ := insert a (Finset.univ.image (fun j => (cuts j).2))
  have nonempty : allEnds.Nonempty := ⟨a, Finset.mem_insert_self ..⟩
  have below {x : ℝ} (hx : x ∈ allEnds) : x < b := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact F.al.trans F.lb
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ends j
  obtain ⟨G, hG⟩ := F.shrink_left (below (allEnds.max'_mem nonempty))
  have upper (j : Fin n) : (cuts j).2 ≤ G.l :=
    (allEnds.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))).trans hG
  let U := curvedRetainedParams a cuts G.l
  let S := K.curve '' U ∪ T
  have pars {s : ℝ} (hs : s ∈ Icc G.l G.r) :
      curvedRetainedParams a cuts s = U ∪ Icc G.l s := by
    ext u
    constructor
    · rintro ⟨hu, kept⟩
      rcases le_total u G.l with low | high
      · exact Or.inl ⟨⟨hu.1, low⟩, kept⟩
      · exact Or.inr ⟨high, hu.2⟩
    · rintro (⟨hu, kept⟩ | hu)
      · exact ⟨⟨hu.1, hu.2.trans hs.1⟩, kept⟩
      · exact ⟨⟨G.al.le.trans hu.1, hu.2⟩,
          fun j hit => (not_lt_of_ge ((upper j).trans hu.1)) hit.2⟩
  have safe (u : ℝ) (hu : u ∈ U) (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1)
      (hit : K.curve u = edge (K.curve a) (K.curve b) w) : False := by
    by_cases atAnchor : u = a
    · subst u
      have zero : w • (K.curve b - K.curve a) = 0 := by
        calc
          _ = edge (K.curve a) (K.curve b) w - K.curve a := by unfold edge; module
          _ = 0 := by rw [← hit, sub_self]
      exact (sub_ne_zero.mpr (Cap.distinct_anchor K ha
        ⟨G.al.trans G.lb, G.br.trans G.ra⟩))
        ((smul_eq_zero.mp zero).resolve_left hw.1.ne')
    · have site : u ∈ physicalSites K a b :=
        ⟨⟨lt_of_le_of_ne hu.1.1 (Ne.symm atAnchor), hu.1.2.trans_lt G.lb⟩, w, hw, hit⟩
      obtain ⟨j, inside⟩ := cover u site
      exact hu.2 j inside
  obtain ⟨d, dp, sourceClear⟩ := Slide.remote_clearance_on G ha
    (curvedRetainedParams_compact a cuts G.l) (fun u hu => hu.1) safe
  obtain ⟨e, ep, compactClear⟩ := G.compact_clearance compactT missT
  have motion := G.marked_motion_fixing_exterior S (lt_min dp ep) (by
    rintro x (⟨u, hu, rfl⟩ | hx) nz angle scale error
    · exact sourceClear u hu nz (angle.trans_le (min_le_left ..))
        (scale.trans_le (min_le_left ..)) (error.trans_le (min_le_left ..))
    · exact compactClear x hx nz (angle.trans_le (min_le_right ..))
        (scale.trans_le (min_le_right ..)) (error.trans_le (min_le_right ..)))
  refine ⟨G.l, G.al, G.lb, upper, ?_⟩
  filter_upwards [motion, isOpen_Ioo.mem_nhds
    (show b ∈ Ioo G.l G.r from ⟨G.lb, G.br⟩)] with s m hs
  obtain ⟨H, forward, inverse, start, fixed, cap, chord⟩ := m
  refine ⟨H, forward, inverse, start, fixed, ?_, chord⟩
  rw [pars ⟨G.lb.le, G.br.le⟩, pars (Ioo_subset_Icc_self hs)]
  simp only [image_union, cap, EqOn.image_eq_self
    (show EqOn (H 1) id (K.curve '' U) from fun x hx => fixed 1 x (Or.inl hx))]

theorem MarkedReturnMotion.chord_subintervals {fixed U V : Set Space} {A B C : Space}
    (m : MarkedReturnMotion fixed U V A B C) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧ (∀ t x, x ∈ fixed → H t x = x) ∧ H 1 '' U = V ∧
      (∀ k ∈ Icc (0 : ℝ) 1, H 1 (edge A B k) = edge A C k) ∧
      ∀ l r : ℝ, 0 ≤ l → r ≤ 1 →
        H 1 '' (edge A B '' Icc l r) = edge A C '' Icc l r := by
  obtain ⟨H, forward, inverse, start, fixed, source, chord⟩ := m
  refine ⟨H, forward, inverse, start, fixed, source, chord, ?_⟩
  intro l r low high
  rw [image_image]
  exact image_congr (fun k hk => chord k ⟨low.trans hk.1, hk.2.trans high⟩)

end
end Trefoil.Slide.SourceFan

namespace Trefoil.Cone
open Set Slide
noncomputable section

theorem LateralHit.sourceFan {K : AnalyticKnot} {a t p : ℝ}
    (terminal : LateralHit K t 1 p) (anchor : K.curve a = 0)
    (ha : a ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ioo a (a + 1)) (exposed : Exposed K a) :
    Nonempty (SourceFan K a t) := by
  have at0 := terminal.germ.self_of_nhds
  have y0 : K.curve t 1 = 0 := by simpa using! at0.1
  have actual : HasDerivAt (fun s => K.curve s 1) ((deriv K.curve t) 1) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp_hasDerivAt t
      (K.analytic t trivial).differentiableAt.hasDerivAt
  have derivative : (deriv K.curve t) 1 = terminal.velocity 0 :=
    actual.unique terminal.hasDerivAt_transverse
  have nontangent : ¬ endpointTangent K a t := by
    rintro ⟨k, tangent⟩
    have eq := congrArg (fun x : Space => x 1) tangent
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, anchor, PiLp.zero_apply, y0,
      sub_zero, derivative] at eq
    have zero : k = 0 := (mul_eq_zero.mp eq.symm).resolve_right terminal.transverse
    have impossible := congrArg (fun x : Space => x 0) tangent
    simp only [zero, zero_smul, sub_zero, anchor, PiLp.zero_apply, terminal.level] at impossible
    norm_num at impossible
  exact sourceFan_exists K ha ht exposed
    (odd_jet_of_nontangent K (Cap.distinct_anchor K ha ht) nontangent)

end
end Trefoil.Cone
