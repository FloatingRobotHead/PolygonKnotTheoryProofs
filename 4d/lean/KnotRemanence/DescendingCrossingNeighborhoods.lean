module
public import KnotRemanence.DescendingTransverseGerms
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
@[expose] public section
namespace KnotRemanence
open Set Filter Topology
noncomputable section

/-- Combine disjoint source and target charts, retaining the given maps
pointwise on every selected patch. -/
theorem union_disjoint_plane_charts {J : Type*} (E : J → OpenPartialHomeomorph ProjectionPlane ProjectionPlane)
    (hs : Pairwise (fun i j => Disjoint (E i).source (E j).source))
    (ht : Pairwise (fun i j => Disjoint (E i).target (E j).target)) (S : Finset J) :
    ∃ H : OpenPartialHomeomorph ProjectionPlane ProjectionPlane,
      H.source = ⋃ i ∈ S, (E i).source ∧ H.target = ⋃ i ∈ S, (E i).target ∧
      ∀ i ∈ S, EqOn H (E i) (E i).source := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨OpenPartialHomeomorph.ofSet ∅ isOpen_empty,by simp,by simp,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨K,hKS,hKT,hK⟩ := ih
    have ds : Disjoint (E j).source K.source := by
      rw [hKS,Set.disjoint_iUnion₂_right]
      exact fun i hi => hs (fun h => hj (h ▸ hi))
    have dt : Disjoint (E j).target K.target := by
      rw [hKT,Set.disjoint_iUnion₂_right]
      exact fun i hi => ht (fun h => hj (h ▸ hi))
    let H := (E j).disjointUnion K ds dt
    refine ⟨H,?_,?_,?_⟩
    · change (E j).source ∪ K.source = _
      simp [hKS]
    · change (E j).target ∪ K.target = _
      simp [hKT]
    · intro i hi x hx
      change (if x ∈ (E j).source then E j x else K x) = E i x
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp [hx]
      · have hji : j ≠ i := fun he => hj (he ▸ hi)
        rw [if_neg (fun h => Set.disjoint_left.mp (hs hji) h hx)]
        exact hK i hi hx

/-- Simultaneous agreement with finitely many local homeomorphism germs.
Source and target centers must both be distinct. -/
theorem match_finite_plane_germs {J : Type*} [Fintype J]
    (E : J → OpenPartialHomeomorph ProjectionPlane ProjectionPlane) (x y : J → ProjectionPlane)
    (hx : Function.Injective x) (hy : Function.Injective y) (hm : ∀ i, x i ∈ (E i).source)
    (he : ∀ i, E i (x i) = y i) :
    ∃ H : OpenPartialHomeomorph ProjectionPlane ProjectionPlane,
      ∀ i, x i ∈ H.source ∧ (H : ProjectionPlane → ProjectionPlane) =ᶠ[𝓝 (x i)] E i := by
  classical
  obtain ⟨U,hU,hUd⟩ := (finite_range x).t2_separation
  obtain ⟨V,hV,hVd⟩ := (finite_range y).t2_separation
  let S i := (U (x i)) ∩ ((E i).source ∩ (E i) ⁻¹' V (y i))
  have ho i : IsOpen (S i) := (hU _).2.inter ((E i).isOpen_inter_preimage (hV _).2)
  let F i := (E i).restrOpen (S i) (ho i)
  have hF i : x i ∈ (F i).source :=
    ⟨hm i,(hU _).1,hm i,by change E i (x i) ∈ V (y i); rw [he]; exact (hV _).1⟩
  have hFs i : (F i).source ⊆ U (x i) := fun _ h => h.2.1
  have hFt i : (F i).target ⊆ V (y i) := by
    intro z hz
    have h := (F i).map_target hz
    have h' : F i ((F i).symm z) ∈ V (y i) := h.2.2.2
    simpa only [(F i).right_inv hz] using h'
  obtain ⟨H,hS,_,heq⟩ := union_disjoint_plane_charts F
    (fun i j h => (hUd (mem_range_self i) (mem_range_self j) (hx.ne h)).mono (hFs i) (hFs j))
    (fun i j h => (hVd (mem_range_self i) (mem_range_self j) (hy.ne h)).mono (hFt i) (hFt j))
    Finset.univ
  refine ⟨H,fun i => ⟨?_,?_⟩⟩
  · rw [hS]
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,hF i⟩
  · filter_upwards [(F i).open_source.mem_nhds (hF i)] with z hz
    exact heq i (Finset.mem_univ _) hz

/-- One chart matches both marked branches near every singular vertex,
preserving oriented tangent determinants at every center. -/
theorem finite_transverse_crossing_comparison {J : Type*} [Fintype J]
    (f g p q : J → ℝ → ProjectionPlane) (s t : J → ℝ) (u v a b : J → ProjectionPlane)
    (hf : ∀ i, HasStrictDerivAt (f i) (u i) (s i)) (hg : ∀ i, HasStrictDerivAt (g i) (v i) (t i))
    (hp : ∀ i, HasStrictDerivAt (p i) (a i) (s i)) (hq : ∀ i, HasStrictDerivAt (q i) (b i) (t i))
    (hfg : ∀ i, f i (s i) = g i (t i)) (hpq : ∀ i, p i (s i) = q i (t i))
    (hsgn : ∀ i, 0 < pullPlaneDet (u i) (v i) * pullPlaneDet (a i) (b i))
    (hsrc : Function.Injective (fun i => f i (s i))) (htgt : Function.Injective (fun i => p i (s i))) :
    ∃ H : OpenPartialHomeomorph ProjectionPlane ProjectionPlane, ∀ i,
      f i (s i) ∈ H.source ∧ H (f i (s i)) = p i (s i) ∧
      (∀ᶠ x in 𝓝 (s i), f i x ∈ H.source ∧ H (f i x) = p i x) ∧
      (∀ᶠ y in 𝓝 (t i), g i y ∈ H.source ∧ H (g i y) = q i y) ∧
      ∃ T : ProjectionPlane ≃L[ℝ] ProjectionPlane,
        HasStrictFDerivAt (H : ProjectionPlane → ProjectionPlane) T.toContinuousLinearMap (f i (s i)) ∧
        ∀ l m, 0 < pullPlaneDet l m → 0 < pullPlaneDet (T l) (T m) := by
  choose E hmem hcenter hfirst hsecond T hT hpos using
    fun i => transverse_branch_comparison (f i) (g i) (p i) (q i) (s i) (t i)
      (u i) (v i) (a i) (b i) (hf i) (hg i) (hp i) (hq i) (hfg i) (hpq i) (hsgn i)
  obtain ⟨H,hH⟩ := match_finite_plane_germs E _ _ hsrc htgt hmem hcenter
  refine ⟨H,fun i => ⟨(hH i).1,(hH i).2.eq_of_nhds.trans (hcenter i),?_,?_,
    T i,(hT i).congr_of_eventuallyEq (hH i).2.symm,hpos i⟩⟩
  · have hc := (hf i).hasDerivAt.continuousAt.tendsto
    filter_upwards [hc (H.open_source.mem_nhds (hH i).1),hc (hH i).2,hfirst i] with x hx he h
    exact ⟨hx,he.trans h.2⟩
  · have hc := (hg i).hasDerivAt.continuousAt.tendsto
    rw [← hfg i] at hc
    filter_upwards [hc (H.open_source.mem_nhds (hH i).1),hc (hH i).2,hsecond i] with x hx he h
    exact ⟨hx,he.trans h.2⟩
/-- Apply the simultaneous construction directly to matched singular
labels of two complete projections. Center separation follows from the
complete pairing on each curve. The two diagrams may have different
numbers of ordinary crossings and different branch parameters. -/
theorem PlanarPairedCurve.matched_crossing_neighborhoods {J A B : Type*} [Fintype J]
    (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B) (ι : J ↪ A) (κ : J ↪ B)
    (u v : J × Bool → ProjectionPlane)
    (hP : ∀ i e, HasStrictDerivAt P.curve (u (i,e)) (P.endpoints (ι i,e)))
    (hQ : ∀ i e, HasStrictDerivAt Q.curve (v (i,e)) (Q.endpoints (κ i,e)))
    (hsgn : ∀ i, 0 < pullPlaneDet (u (i,false)) (u (i,true)) *
      pullPlaneDet (v (i,false)) (v (i,true))) :
    ∃ H : OpenPartialHomeomorph ProjectionPlane ProjectionPlane, ∀ i,
      P.curve (P.endpoints (ι i,false)) ∈ H.source ∧
      H (P.curve (P.endpoints (ι i,false))) = Q.curve (Q.endpoints (κ i,false)) ∧
      (∀ e : Bool, ∀ᶠ x in 𝓝 (0:ℝ), P.curve (x+P.endpoints (ι i,e)) ∈ H.source ∧
        H (P.curve (x+P.endpoints (ι i,e))) = Q.curve (x+Q.endpoints (κ i,e))) ∧
      ∃ T : ProjectionPlane ≃L[ℝ] ProjectionPlane,
        HasStrictFDerivAt (H : ProjectionPlane → ProjectionPlane) T.toContinuousLinearMap
          (P.curve (P.endpoints (ι i,false))) ∧
        ∀ l m, 0 < pullPlaneDet l m → 0 < pullPlaneDet (T l) (T m) := by
  have shift {p : ℝ → ProjectionPlane} {v : ProjectionPlane} {a : ℝ} (h : HasStrictDerivAt p v a) :
      HasStrictDerivAt (fun x => p (x+a)) v 0 := by
    have h' : HasStrictDerivAt p v (0+a) := by simpa using h
    have hc := h'.scomp 0 ((hasStrictDerivAt_id 0).add_const a)
    rw [one_smul] at hc
    convert! hc using 1

  let F (i : J) (e : Bool) (x : ℝ) := P.curve (x+P.endpoints (ι i,e))
  let G (i : J) (e : Bool) (x : ℝ) := Q.curve (x+Q.endpoints (κ i,e))
  have heF (i : J) : F i false 0 = F i true 0 := by simpa [F] using P.paired (ι i)
  have heG (i : J) : G i false 0 = G i true 0 := by simpa [G] using Q.paired (κ i)
  have hiF : Function.Injective (fun i => F i false 0) := by
    simpa [F,Function.comp_def] using P.crossing_points_injective.comp ι.injective
  have hiG : Function.Injective (fun i => G i false 0) := by
    simpa [G,Function.comp_def] using Q.crossing_points_injective.comp κ.injective
  obtain ⟨H,hh⟩ := finite_transverse_crossing_comparison
    (fun i => F i false) (fun i => F i true) (fun i => G i false) (fun i => G i true)
    (fun _ => 0) (fun _ => 0) _ _ _ _ (fun i => shift (hP i false)) (fun i => shift (hP i true))
    (fun i => shift (hQ i false)) (fun i => shift (hQ i true)) heF heG hsgn hiF hiG
  refine ⟨H,fun i => ?_⟩
  obtain ⟨hm,he,hf,ht,hT⟩ := hh i
  refine ⟨by simpa [F] using hm,by simpa [F,G] using he,?_,by simpa [F] using hT⟩
  intro e
  cases e
  · exact hf
  · exact ht

end
end KnotRemanence
