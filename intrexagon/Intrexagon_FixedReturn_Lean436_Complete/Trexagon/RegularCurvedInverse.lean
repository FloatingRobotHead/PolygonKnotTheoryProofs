import TrexagonCompat
import RegularFanInverseMovie

namespace Trefoil.Slide.SourceFan
open Set Filter Metric RegularResolution OneHole.Extraction
open scoped Topology NNReal
noncomputable section
variable {K : AnalyticKnot} {a b : ℝ}

theorem shrink_left_preserving (F : SourceFan K a b) {m : ℝ} (hm : m<b) :
    ∃ G : SourceFan K a b, m≤G.l ∧ G.toFan=F.toFan := by
  let s := max m F.l
  have ls : F.l≤s := le_max_right ..
  have sb : s<b := max_lt hm F.lb
  have sr : s∈Icc F.l F.r := ⟨ls,(sb.trans F.br).le⟩
  refine ⟨{ F with
    l := s
    al := F.al.trans_le ls
    lb := sb
    ordered := F.ordered.mono (Icc_subset_Icc_left ls)
    point := fun x hx => F.point x ((Icc_subset_Icc_left ls) hx)
    angular := fun q hq => F.angular q ⟨?_,hq.2⟩},le_max_left ..,rfl⟩
  exact (F.ordered.monotoneOn (left_mem_Icc.mpr (F.lb.trans F.br).le) sr ls).trans hq.1

theorem curved_cuts_cleared_fan_preserving {n : ℕ} (F : SourceFan K a b)
    (ha : a ∈ Ico (0:ℝ) 1) (cuts : Fin n → ℝ × ℝ)
    (ends : ∀ j, (cuts j).2 < b)
    (cover : ∀ u ∈ physicalSites K a b, ∃ j, u ∈ Ioo (cuts j).1 (cuts j).2)
    (T : Set Space) (compactT : IsCompact T)
    (missT : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ (G : SourceFan K a b) (δ : ℝ), G.toFan=F.toFan ∧ 0<δ ∧
      (∀ j, (cuts j).2≤G.l) ∧
      ∀ x ∈ K.curve '' curvedRetainedParams a cuts G.l ∪ T,
        G.D (x-G.O)≠0 → |G.angle x-G.h b|<δ →
        |G.scale x-clipScale (G.scale x)|<δ → ‖G.err x‖<δ → False := by
  classical
  let allEnds : Finset ℝ := insert a (Finset.univ.image (fun j => (cuts j).2))
  have nonempty : allEnds.Nonempty := ⟨a,Finset.mem_insert_self ..⟩
  have below {x : ℝ} (hx : x∈allEnds) : x<b := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact F.al.trans F.lb
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      exact ends j
  obtain ⟨G,hG,same⟩ := F.shrink_left_preserving (below (allEnds.max'_mem nonempty))
  have upper (j : Fin n) : (cuts j).2≤G.l :=
    (allEnds.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩))).trans hG
  let U := curvedRetainedParams a cuts G.l
  have safe (u : ℝ) (hu : u∈U) (w : ℝ) (hw : w∈Ioo (0:ℝ) 1)
      (hit : K.curve u=edge (K.curve a) (K.curve b) w) : False := by
    by_cases atAnchor : u=a
    · subst u
      have zero : w • (K.curve b-K.curve a)=0 := by
        calc
          _ = edge (K.curve a) (K.curve b) w-K.curve a := by unfold edge; module
          _ = 0 := by rw [←hit,sub_self]
      exact (sub_ne_zero.mpr (Cap.distinct_anchor K ha
        ⟨G.al.trans G.lb,G.br.trans G.ra⟩))
        ((smul_eq_zero.mp zero).resolve_left hw.1.ne')
    · obtain ⟨j,inside⟩ := cover u
        ⟨⟨lt_of_le_of_ne hu.1.1 (Ne.symm atAnchor),hu.1.2.trans_lt G.lb⟩,w,hw,hit⟩
      exact hu.2 j inside
  obtain ⟨d,dp,sourceClear⟩ := Slide.remote_clearance_on G ha
    (curvedRetainedParams_compact a cuts G.l) (fun u hu => hu.1) safe
  obtain ⟨e,ep,compactClear⟩ := G.compact_clearance compactT missT
  refine ⟨G,min d e,same,lt_min dp ep,upper,?_⟩
  rintro x (⟨u,hu,rfl⟩|hx) nz angle scale error
  · exact sourceClear u hu nz (angle.trans_le (min_le_left ..))
      (scale.trans_le (min_le_left ..)) (error.trans_le (min_le_left ..))
  · exact compactClear x hx nz (angle.trans_le (min_le_right ..))
      (scale.trans_le (min_le_right ..)) (error.trans_le (min_le_right ..))

theorem curved_cuts_marked_movie_inverse_small {n m : ℕ} (F : SourceFan K a b)
    (ordinary : deriv F.h b≠0) (ha : a∈Ico (0:ℝ) 1)
    (cuts : Fin n → ℝ × ℝ) (ends : ∀ j, (cuts j).2<b)
    (cover : ∀ u∈physicalSites K a b, ∃ j, u∈Ioo (cuts j).1 (cuts j).2)
    (q : Fin m → ℝ) (qn : ∀ j, q j≠0)
    (T : Set Space) (compactT : IsCompact T)
    (missT : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ c : ℝ, a<c ∧ c<b ∧ (∀ j, (cuts j).2≤c) ∧
    ∃ radius : Fin m → ℝ, (∀ j, 0<radius j) ∧
      ∀ ε : ℝ, 0<ε → ∃ η : ℝ, 0<η ∧
      ∀ path : C(Time,ℝ), (∀ u, dist (path u) b<η) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ u x, x∈K.curve '' curvedRetainedParams a cuts c ∪ T → H u x=x) ∧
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
  obtain ⟨G,δ,same,δpos,upper,clear⟩ :=
    F.curved_cuts_cleared_fan_preserving ha cuts ends cover T compactT missT
  have angularEq : G.h=F.h := by
    funext s
    change G.toFan.angle (K.curve s)=F.toFan.angle (K.curve s)
    rw [same]
  have Gord : deriv G.h b≠0 := by rw [angularEq]; exact ordinary
  let U := curvedRetainedParams a cuts G.l
  let S := K.curve '' U ∪ T
  obtain ⟨radius,positive,movies⟩ :=
    G.marked_movie_fixing_exterior_inverse_small Gord q qn S δpos clear
  refine ⟨G.l,G.al,G.lb,upper,radius,positive,?_⟩
  intro ε εpos
  obtain ⟨η,ηpos,movie⟩ := movies ε εpos
  let ν := min η (min (b-G.l) (G.r-b))
  have νpos : 0<ν := lt_min ηpos (lt_min (sub_pos.mpr G.lb) (sub_pos.mpr G.br))
  refine ⟨ν,νpos,?_⟩
  intro path small
  have inside (u : Time) : path u∈Icc G.l G.r := by
    have close := small u
    rw [Real.dist_eq,abs_lt] at close
    have left : ν≤b-G.l := (min_le_right ..).trans (min_le_left ..)
    have right : ν≤G.r-b := (min_le_right ..).trans (min_le_right ..)
    constructor <;> linarith
  have pars {s : ℝ} (hs : s∈Icc G.l G.r) :
      curvedRetainedParams a cuts s=U ∪ Icc G.l s := by
    ext u
    constructor
    · rintro ⟨hu,kept⟩
      rcases le_total u G.l with low|high
      · exact Or.inl ⟨⟨hu.1,low⟩,kept⟩
      · exact Or.inr ⟨high,hu.2⟩
    · rintro (⟨hu,kept⟩|hu)
      · exact ⟨⟨hu.1,hu.2.trans hs.1⟩,kept⟩
      · exact ⟨⟨G.al.le.trans hu.1,hu.2⟩,
          fun j hit => (not_lt_of_ge ((upper j).trans hu.1)) hit.2⟩
  obtain ⟨H,cf,ci,zero,fixed,cap,chord,estimates⟩ :=
    movie path (fun u => (small u).trans_le (min_le_left ..))
  refine ⟨H,cf,ci,zero,fixed,?_,chord,?_⟩
  · intro u
    rw [pars (inside 0),pars (inside u)]
    simp only [image_union,cap,EqOn.image_eq_self
      (show EqOn (H u) id (K.curve '' U) from fun x hx => fixed u x (Or.inl hx))]
  · simpa only [angularEq,show G.O=F.O from congrArg Fan.O same,
      show G.V=F.V from congrArg Fan.V same] using estimates

end
end Trefoil.Slide.SourceFan
