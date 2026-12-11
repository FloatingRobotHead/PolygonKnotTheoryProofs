import TrexagonCompat
import RegularCurvedExterior

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology
noncomputable section

theorem masked_maps_path (F : Fan) {L R c δ : ℝ} (hδ : 0 < δ)
    (hc : c ∈ Ioo L R) (d : C(Time, ℝ)) (d0 : d 0 = c)
    (hd : ∀ t, d t ∈ Ioo L R)
    (valid : ∀ h ∈ Ioo L R, F.N (F.V h) = h * F.D (F.V h)) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      ∀ t x, H t x = F.move x
        (bend L R c (c + limitWeight (F.scale x) (F.err x) δ * (d t - c)) (F.angle x)) := by
  let dst (t : Time) (k : ℝ) (e : Space) := c + limitWeight k e δ * (d t - c)
  have ok (t k e) : dst t k e ∈ Ioo L R := by
    have A := (weight_mem hδ k e).1
    have B := (weight_mem hδ k e).2
    dsimp [dst]
    rcases le_total c (d t) with cd | dc
    · constructor <;> nlinarith [hc.1, (hd t).2,
        mul_nonneg A (sub_nonneg.mpr cd),
        mul_nonneg (sub_nonneg.mpr B) (sub_nonneg.mpr cd)]
    · constructor <;> nlinarith [(hd t).1, hc.2,
        mul_nonneg A (sub_nonneg.mpr dc),
        mul_nonneg (sub_nonneg.mpr B) (sub_nonneg.mpr dc)]
  let g (t : Time) (k : ℝ) (e : Space) : ℝ ≃ₜ ℝ := {
    toFun := bend L R c (dst t k e)
    invFun := bend L R (dst t k e) c
    left_inv := undo hc (ok t k e)
    right_inv := undo (ok t k e) hc
    continuous_toFun := continuous_bend L R continuous_const continuous_const continuous_id (fun _ => hc)
    continuous_invFun := continuous_bend L R continuous_const continuous_const continuous_id (fun _ => ok t k e) }
  have destinationContinuous : Continuous (fun p : Time × ℝ × ℝ × Space =>
      dst p.1 p.2.2.1 p.2.2.2) := by
    exact continuous_const.add (((weight_cont δ).comp (continuous_snd.comp continuous_snd)).mul
      ((d.continuous.comp continuous_fst).sub continuous_const))
  exact F.lift_maps L R valid g
    (fun t k e h off => outside hc _ _ (by
      by_cases low : L < h
      · exact Or.inr (le_of_not_gt (fun high => off ⟨low, high⟩))
      · exact Or.inl (le_of_not_gt low)))
    (fun t k e h hin => inside hc (ok t k e) hin)
    (fun k e h => by change bend _ _ _ (dst 0 k e) h = h; simp [dst, d0])
    (continuous_bend L R continuous_const destinationContinuous
      (continuous_fst.comp continuous_snd) (fun _ => hc))
    (continuous_bend L R destinationContinuous continuous_const
      (continuous_fst.comp continuous_snd) (fun _ => ok _ _ _))

private theorem image_interval_mono {f : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b)
    (cont : ContinuousOn f (Icc a b)) (mono : MonotoneOn f (Icc a b)) :
    f '' Icc a b = Icc (f a) (f b) := by
  apply Subset.antisymm _ (intermediate_value_Icc ab cont)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨mono (left_mem_Icc.mpr ab) hs hs.1, mono hs (right_mem_Icc.mpr ab) hs.2⟩

namespace SourceFan
variable {K : AnalyticKnot} {a b : ℝ}

theorem marked_movie_fixing_exterior_formula (F : SourceFan K a b) (S : Set Space)
    {δ : ℝ} (hδ : 0 < δ)
    (clear : ∀ x ∈ S, F.D (x - F.O) ≠ 0 → |F.angle x - F.h b| < δ →
      |F.scale x - clipScale (F.scale x)| < δ → ‖F.err x‖ < δ → False) :
    ∃ L R : ℝ, F.h b ∈ Ioo L R ∧ ∃ η : ℝ, 0 < η ∧ ∀ path : C(Time, ℝ),
      (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ u x, x ∈ S → H u x = x) ∧
        (∀ u, H u '' (K.curve '' Icc F.l (path 0)) = K.curve '' Icc F.l (path u)) ∧
        (∀ u k, k ∈ Icc (0 : ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ u x, H u x=F.move x (bend L R (F.h (path 0))
          (F.h (path 0)+limitWeight (F.scale x) (F.err x) δ*
            (F.h (path u)-F.h (path 0))) (F.angle x)) := by
  let center := F.h b
  let L := max (F.h F.l) (center - δ)
  let R := min (F.h F.r) (center + δ)
  have lr := F.lb.trans F.br
  have hb : b ∈ Icc F.l F.r := ⟨F.lb.le, F.br.le⟩
  have before : F.h F.l < center := F.ordered (left_mem_Icc.mpr lr.le) hb F.lb
  have after : center < F.h F.r := F.ordered hb (right_mem_Icc.mpr lr.le) F.br
  have atCenter : center ∈ Ioo L R :=
    ⟨max_lt before (by linarith), lt_min after (by linarith)⟩
  have valid (q : ℝ) (hq : q ∈ Ioo L R) :=
    F.angular q ⟨(le_max_left ..).trans hq.1.le, hq.2.le.trans (min_le_left ..)⟩
  have near := ((F.cont_at ⟨F.al.trans F.lb, F.br.trans F.ra⟩).eventually
    (isOpen_Ioo.mem_nhds atCenter)).and
    (isOpen_Ioo.mem_nhds (show b ∈ Ioo F.l F.r from ⟨F.lb, F.br⟩))
  obtain ⟨η, positive, neighborhood⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨L,R,atCenter,η,positive,?_⟩
  intro path small
  have angular (u : Time) : F.h (path u) ∈ Ioo L R := (neighborhood (small u)).1
  have source (u : Time) : path u ∈ Ioo F.l F.r := (neighborhood (small u)).2
  let d : C(Time, ℝ) := ⟨fun u => F.h (path u), by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (F.cont_at ⟨F.al.trans (source u).1, (source u).2.trans F.ra⟩).comp
      path.continuous.continuousAt⟩
  let c := d 0
  have hc : c ∈ Ioo L R := angular 0
  obtain ⟨H, forward, inverse, start, action⟩ :=
    masked_maps_path F.toFan hδ hc d rfl angular valid
  have fixed (u : Time) (x : Space) (hx : x ∈ S) : H u x = x := by
    rw [action]
    by_cases zero : F.D (x - F.O) = 0
    · exact F.move_plane zero _
    by_cases inside : F.angle x ∈ Ioo L R
    · have angleClose : |F.angle x - center| < δ := abs_lt.mpr ⟨by
          linarith [(le_max_right (F.h F.l) (center - δ)).trans_lt inside.1], by
          linarith [inside.2.trans_le (min_le_right (F.h F.r) (center + δ))]⟩
      have weightZero : limitWeight (F.scale x) (F.err x) δ = 0 := by
        by_contra nonzero
        exact clear x hx zero angleClose (weight_active hδ nonzero).1
          (weight_active hδ nonzero).2
      rw [weightZero, zero_mul, add_zero, bend_self, Fan.move_same]
    · have off : F.angle x ≤ L ∨ R ≤ F.angle x := by
        by_cases low : L < F.angle x
        · exact Or.inr (le_of_not_gt (fun high => inside ⟨low, high⟩))
        · exact Or.inl (le_of_not_gt low)
      rw [outside hc _ _ off, Fan.move_same]
  have onRay (u : Time) {q k : ℝ}
      (vq : F.N (F.V q) = q * F.D (F.V q)) (hk : k ∈ Icc (0 : ℝ) 1) :
      H u (F.O + k • F.V q) = F.O + k • F.V (bend L R c (d u) q) := by
    rw [action]
    by_cases zero : k = 0
    · subst k
      simp only [zero_smul, add_zero]
      exact F.move_plane (by simp) _
    obtain ⟨angle, scale, error⟩ := F.at_ray zero vq
    rw [angle, scale, error, weight_full hk, one_mul, add_sub_cancel]
    exact F.move_ray vq _ _
  refine ⟨H, forward, inverse, start, fixed, ?_, ?_, action⟩
  · intro u
    have low : F.h F.l < c := (le_max_left ..).trans_lt hc.1
    have left : bend L R c (d u) (F.h F.l) = F.h F.l :=
      outside hc _ _ (Or.inl (le_max_left ..))
    have dest : bend L R c (d u) c = d u := mark hc _
    have image := image_interval_mono low.le
      (continuous_bend L R continuous_const continuous_const continuous_id (fun _ => hc)).continuousOn
      ((strict hc (angular u)).monotone.monotoneOn _)
    change (bend L R c (d u)) '' Icc (F.h F.l) c =
      Icc (bend L R c (d u) (F.h F.l)) (bend L R c (d u) c) at image
    rw [left, dest] at image
    rw [(F.moving_pieces (Ioo_subset_Icc_self (source 0))).1,
      (F.moving_pieces (Ioo_subset_Icc_self (source u))).1]
    change H u '' ((fun q => F.O + F.V q) '' Icc (F.h F.l) c) =
      (fun q => F.O + F.V q) '' Icc (F.h F.l) (d u)
    rw [← image, image_image, image_image]
    apply image_congr
    intro q hq
    simpa only [one_smul] using! onRay u
      (F.angular q ⟨hq.1, hq.2.trans ((angular 0).2.trans_le (min_le_left ..)).le⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  · intro u k hk
    have point (v : Time) : edge (K.curve a) (K.curve (path v)) k =
        F.O + k • F.V (d v) := by
      rw [show d v = F.h (path v) from rfl, h,
        F.point (path v) (Ioo_subset_Icc_self (source v)), F.origin]
      unfold edge
      module
    rw [point 0, point u]
    have hit := onRay u (valid c hc) hk
    simpa only [mark hc] using! hit

theorem marked_movie_fixing_exterior (F : SourceFan K a b) (S : Set Space)
    {δ : ℝ} (hδ : 0 < δ)
    (clear : ∀ x ∈ S, F.D (x - F.O) ≠ 0 → |F.angle x - F.h b| < δ →
      |F.scale x - clipScale (F.scale x)| < δ → ‖F.err x‖ < δ → False) :
    ∃ η : ℝ, 0 < η ∧ ∀ path : C(Time, ℝ),
      (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ u x, x ∈ S → H u x = x) ∧
        (∀ u, H u '' (K.curve '' Icc F.l (path 0)) = K.curve '' Icc F.l (path u)) ∧
        ∀ u k, k ∈ Icc (0 : ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k := by
  obtain ⟨L,R,hc,η,ηpos,movie⟩ := F.marked_movie_fixing_exterior_formula S hδ clear
  refine ⟨η,ηpos,?_⟩
  intro path small
  obtain ⟨H,cf,ci,zero,fixed,cap,chord,formula⟩ := movie path small
  exact ⟨H,cf,ci,zero,fixed,cap,chord⟩

open RegularResolution OneHole.Extraction

theorem curved_cuts_cleared_fan {n : ℕ} (F : SourceFan K a b)
    (ha : a ∈ Ico (0 : ℝ) 1) (cuts : Fin n → ℝ × ℝ)
    (ends : ∀ j, (cuts j).2 < b)
    (cover : ∀ u ∈ physicalSites K a b, ∃ j, u ∈ Ioo (cuts j).1 (cuts j).2)
    (T : Set Space) (compactT : IsCompact T)
    (missT : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ (G : SourceFan K a b) (δ : ℝ), 0 < δ ∧ (∀ j, (cuts j).2 ≤ G.l) ∧
      ∀ x ∈ K.curve '' curvedRetainedParams a cuts G.l ∪ T,
        G.D (x - G.O) ≠ 0 → |G.angle x - G.h b| < δ →
        |G.scale x - clipScale (G.scale x)| < δ → ‖G.err x‖ < δ → False := by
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
    · obtain ⟨j, inside⟩ := cover u
        ⟨⟨lt_of_le_of_ne hu.1.1 (Ne.symm atAnchor), hu.1.2.trans_lt G.lb⟩, w, hw, hit⟩
      exact hu.2 j inside
  obtain ⟨d, dp, sourceClear⟩ := Slide.remote_clearance_on G ha
    (curvedRetainedParams_compact a cuts G.l) (fun u hu => hu.1) safe
  obtain ⟨e, ep, compactClear⟩ := G.compact_clearance compactT missT
  refine ⟨G, min d e, lt_min dp ep, upper, ?_⟩
  rintro x (⟨u, hu, rfl⟩ | hx) nz angle scale error
  · exact sourceClear u hu nz (angle.trans_le (min_le_left ..))
      (scale.trans_le (min_le_left ..)) (error.trans_le (min_le_left ..))
  · exact compactClear x hx nz (angle.trans_le (min_le_right ..))
      (scale.trans_le (min_le_right ..)) (error.trans_le (min_le_right ..))

theorem curved_cuts_marked_movie {n : ℕ} (F : SourceFan K a b)
    (ha : a ∈ Ico (0 : ℝ) 1) (cuts : Fin n → ℝ × ℝ)
    (ends : ∀ j, (cuts j).2 < b)
    (cover : ∀ u ∈ physicalSites K a b, ∃ j, u ∈ Ioo (cuts j).1 (cuts j).2)
    (T : Set Space) (compactT : IsCompact T)
    (missT : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ c η : ℝ, a < c ∧ c < b ∧ (∀ j, (cuts j).2 ≤ c) ∧ 0 < η ∧
      ∀ path : C(Time, ℝ), (∀ u, dist (path u) b < η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x = x) ∧
        (∀ u x, x ∈ K.curve '' curvedRetainedParams a cuts c ∪ T → H u x = x) ∧
        (∀ u, H u '' (K.curve '' curvedRetainedParams a cuts (path 0)) =
          K.curve '' curvedRetainedParams a cuts (path u)) ∧
        (∀ u k, k ∈ Icc (0 : ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k) =
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ u (J : Set ℝ), J ⊆ Icc (0 : ℝ) 1 →
          H u '' (edge (K.curve a) (K.curve (path 0)) '' J) =
            edge (K.curve a) (K.curve (path u)) '' J := by
  obtain ⟨G, δ, positive, upper, clear⟩ :=
    F.curved_cuts_cleared_fan ha cuts ends cover T compactT missT
  let U := curvedRetainedParams a cuts G.l
  let S := K.curve '' U ∪ T
  obtain ⟨η, ηpos, movie⟩ := G.marked_movie_fixing_exterior S positive clear
  let ε := min η (min (b - G.l) (G.r - b))
  have εpos : 0 < ε := lt_min ηpos (lt_min (sub_pos.mpr G.lb) (sub_pos.mpr G.br))
  refine ⟨G.l, ε, G.al, G.lb, upper, εpos, ?_⟩
  intro path small
  have inside (u : Time) : path u ∈ Icc G.l G.r := by
    have close := small u
    rw [Real.dist_eq, abs_lt] at close
    have left : ε ≤ b - G.l := (min_le_right ..).trans (min_le_left ..)
    have right : ε ≤ G.r - b := (min_le_right ..).trans (min_le_right ..)
    constructor <;> linarith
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
  obtain ⟨H, forward, inverse, start, fixed, cap, chord⟩ :=
    movie path (fun u => (small u).trans_le (min_le_left ..))
  refine ⟨H, forward, inverse, start, fixed, ?_, chord, ?_⟩
  · intro u
    rw [pars (inside 0), pars (inside u)]
    simp only [image_union, cap, EqOn.image_eq_self
      (show EqOn (H u) id (K.curve '' U) from fun x hx => fixed u x (Or.inl hx))]
  · intro u J subset
    rw [image_image]
    exact image_congr (fun k hk => chord u k (subset hk))

end SourceFan
end
end Trefoil.Slide
