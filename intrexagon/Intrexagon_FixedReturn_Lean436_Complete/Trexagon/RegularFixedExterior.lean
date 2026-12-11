import TrexagonCompat
import RegularCurvedInverse

namespace Trefoil.Slide.SourceFan
open Set Filter Metric RegularResolution OneHole.Extraction
open scoped Topology NNReal
noncomputable section
variable {K : AnalyticKnot} {a b : ℝ}

theorem physicalSite_before_left (F : SourceFan K a b) {s : ℝ}
    (site : s∈physicalSites K a b) : s<F.l := by
  obtain ⟨hs,w,hw,hit⟩ := site
  have mid : b∈Icc F.l F.r := ⟨F.lb.le,F.br.le⟩
  have cb : F.h b∈Icc (F.h F.l) (F.h F.r) :=
    ⟨F.ordered.monotoneOn (left_mem_Icc.mpr (F.lb.trans F.br).le) mid F.lb.le,
      F.ordered.monotoneOn mid (right_mem_Icc.mpr (F.lb.trans F.br).le) F.br.le⟩
  have repr : K.curve s=F.O+w • F.V (F.h b) := by
    change K.curve s=F.O+w • F.V (F.angle (K.curve b))
    rw [F.point b mid,F.origin,hit]
    unfold edge
    module
  have same : F.h s=F.h b := by
    change F.angle (K.curve s)=F.h b
    rw [repr]
    exact (F.at_ray hw.1.ne' (F.angular _ cb)).1
  by_contra notBefore
  have inside : s∈Icc F.l F.r := ⟨le_of_not_gt notBefore,hs.2.le.trans F.br.le⟩
  exact (F.ordered inside mid hs.2).ne same

theorem curved_cuts_clear_fixed_fan {n : ℕ} (F : SourceFan K a b)
    (ha : a∈Ico (0:ℝ) 1) (cuts : Fin n → ℝ × ℝ)
    (cover : ∀ u∈physicalSites K a b, ∃ j, u∈Ioo (cuts j).1 (cuts j).2)
    (T : Set Space) (compactT : IsCompact T)
    (missT : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ δ : ℝ, 0<δ ∧
      ∀ x∈K.curve '' curvedRetainedParams a cuts F.l ∪ T,
        F.D (x-F.O)≠0 → |F.angle x-F.h b|<δ →
        |F.scale x-clipScale (F.scale x)|<δ → ‖F.err x‖<δ → False := by
  let U := curvedRetainedParams a cuts F.l
  have safe (u : ℝ) (hu : u∈U) (w : ℝ) (hw : w∈Ioo (0:ℝ) 1)
      (hit : K.curve u=edge (K.curve a) (K.curve b) w) : False := by
    by_cases atAnchor : u=a
    · subst u
      have zero : w • (K.curve b-K.curve a)=0 := by
        calc
          _ = edge (K.curve a) (K.curve b) w-K.curve a := by unfold edge; module
          _ = 0 := by rw [←hit,sub_self]
      exact (sub_ne_zero.mpr (Cap.distinct_anchor K ha
        ⟨F.al.trans F.lb,F.br.trans F.ra⟩))
        ((smul_eq_zero.mp zero).resolve_left hw.1.ne')
    · obtain ⟨j,inside⟩ := cover u
        ⟨⟨lt_of_le_of_ne hu.1.1 (Ne.symm atAnchor),hu.1.2.trans_lt F.lb⟩,w,hw,hit⟩
      exact hu.2 j inside
  obtain ⟨d,dp,sourceClear⟩ := Slide.remote_clearance_on F ha
    (curvedRetainedParams_compact a cuts F.l) (fun u hu => hu.1) safe
  obtain ⟨e,ep,compactClear⟩ := F.compact_clearance compactT missT
  refine ⟨min d e,lt_min dp ep,?_⟩
  rintro x (⟨u,hu,rfl⟩|hx) nz angle scale error
  · exact sourceClear u hu nz (angle.trans_le (min_le_left ..))
      (scale.trans_le (min_le_left ..)) (error.trans_le (min_le_left ..))
  · exact compactClear x hx nz (angle.trans_le (min_le_right ..))
      (scale.trans_le (min_le_right ..)) (error.trans_le (min_le_right ..))

theorem curved_cuts_marked_movie_preselected {m : ℕ} (F : SourceFan K a b)
    (ordinary : deriv F.h b≠0) (ha : a∈Ico (0:ℝ) 1)
    (q : Fin m → ℝ) (qn : ∀ j, q j≠0) :
    ∃ radius : Fin m → ℝ, (∀ j, 0<radius j) ∧
      ∀ (n : ℕ) (cuts : Fin n → ℝ × ℝ),
      (∀ j, (cuts j).2≤F.l) →
      (∀ u∈physicalSites K a b, ∃ j, u∈Ioo (cuts j).1 (cuts j).2) →
      ∀ (T : Set Space), IsCompact T →
      Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1) →
      ∀ ε : ℝ, 0<ε → ∃ η : ℝ, 0<η ∧
      ∀ path : C(Time,ℝ), (∀ u, dist (path u) b<η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ u x, x∈K.curve '' curvedRetainedParams a cuts F.l ∪ T → H u x=x) ∧
        (∀ u, H u '' (K.curve '' curvedRetainedParams a cuts (path 0)) =
          K.curve '' curvedRetainedParams a cuts (path u)) ∧
        (∀ u k, k∈Icc (0:ℝ) 1 →
          H u (edge (K.curve a) (K.curve (path 0)) k)=
            edge (K.curve a) (K.curve (path u)) k) ∧
        ∀ j, ∃ d : ℝ≥0, (d:ℝ)<ε ∧ ∀ u,
          LipschitzOnWith d (fun x => H u x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j)) ∧
          LipschitzOnWith d (fun x => (H u).symm x-x)
            (ball (F.O+q j • F.V (F.h b)) (radius j/8)) ∧
          ∀ x∈ball (F.O+q j • F.V (F.h b)) (radius j/8),
            ‖(H u).symm x-x‖<ε := by
  obtain ⟨radius,positive,allMovies⟩ := F.marked_movie_fixing_exterior_inverse_small_fixed ordinary q qn
  refine ⟨radius,positive,?_⟩
  intro n cuts upper cover T compactT missT ε εpos
  obtain ⟨δ,δpos,clear⟩ := F.curved_cuts_clear_fixed_fan ha cuts cover T compactT missT
  let U := curvedRetainedParams a cuts F.l
  let S := K.curve '' U ∪ T
  obtain ⟨η,ηpos,movie⟩ := allMovies S δ δpos clear ε εpos
  let ν := min η (min (b-F.l) (F.r-b))
  have νpos : 0<ν := lt_min ηpos (lt_min (sub_pos.mpr F.lb) (sub_pos.mpr F.br))
  refine ⟨ν,νpos,?_⟩
  intro path small
  have inside (u : Time) : path u∈Icc F.l F.r := by
    have close := small u
    rw [Real.dist_eq,abs_lt] at close
    have left : ν≤b-F.l := (min_le_right ..).trans (min_le_left ..)
    have right : ν≤F.r-b := (min_le_right ..).trans (min_le_right ..)
    constructor <;> linarith
  have pars {s : ℝ} (hs : s∈Icc F.l F.r) :
      curvedRetainedParams a cuts s=U ∪ Icc F.l s := by
    ext u
    constructor
    · rintro ⟨hu,kept⟩
      rcases le_total u F.l with low|high
      · exact Or.inl ⟨⟨hu.1,low⟩,kept⟩
      · exact Or.inr ⟨high,hu.2⟩
    · rintro (⟨hu,kept⟩|hu)
      · exact ⟨⟨hu.1,hu.2.trans hs.1⟩,kept⟩
      · exact ⟨⟨F.al.le.trans hu.1,hu.2⟩,
          fun j hit => (not_lt_of_ge ((upper j).trans hu.1)) hit.2⟩
  obtain ⟨H,cf,ci,zero,fixed,cap,chord,estimates⟩ :=
    movie path (fun u => (small u).trans_le (min_le_left ..))
  refine ⟨H,cf,ci,zero,fixed,?_,chord,estimates⟩
  intro u
  rw [pars (inside 0),pars (inside u)]
  simp only [image_union,cap,EqOn.image_eq_self
    (show EqOn (H u) id (K.curve '' U) from fun x hx => fixed u x (Or.inl hx))]

end
end Trefoil.Slide.SourceFan
