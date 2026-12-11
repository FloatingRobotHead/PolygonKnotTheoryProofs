import FinitePlaneGerms
import PositivePlaneFactors
namespace KnotRemanence.MarkedPlane
open Set Filter Topology
noncomputable section

/-- Every orientation-preserving strictly differentiable chart fixing a point
extends locally by an ambient motion supported in any prescribed neighborhood. -/
theorem extend_positive_germ (F : ProjectionPlane → ProjectionPlane) (p : ProjectionPlane)
    (fix : F p = p) (T : ProjectionPlane ≃L[ℝ] ProjectionPlane) (der : HasStrictFDerivAt F T.toContinuousLinearMap p)
    (pos : 0 < pullPlaneDet (T (1,0)) (T (0,1))) {u : Set ProjectionPlane} (hu : u ∈ 𝓝 p) :
    SupportedGerm p u F := by
  obtain ⟨near,comp⟩ := affineAt_generators p hu
  exact extend_from_linear_germ _ _ fix T der hu
    (positive_plane_induction (fun A => SupportedGerm p u (affineAt p A)) near comp _ pos)

/-- Any finite collection of strictly differentiable orientation-preserving
plane chart germs between pairwise distinct centers is realized by a single
ambient isotopy of the whole plane. -/
theorem extend_finite_positive_germs {J : Type*} [Finite J] (p q : J → ProjectionPlane)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (f : J → ProjectionPlane → ProjectionPlane) (centers : ∀ i, f i (p i) = q i)
    (T : J → ProjectionPlane ≃L[ℝ] ProjectionPlane)
    (diff : ∀ i, HasStrictFDerivAt (f i) (T i).toContinuousLinearMap (p i))
    (pos : ∀ i, 0 < pullPlaneDet (T i (1,0)) (T i (0,1))) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i, ∀ᶠ x in 𝓝 (p i), H.homeomorph 1 x = f i x := by
  let g (i : J) (x : ProjectionPlane) := f i (x + (p i-q i))
  have c (i : J) : q i + (p i-q i) = p i := by abel
  have gd (i : J) : HasStrictFDerivAt (g i) (T i).toContinuousLinearMap (q i) := by
    have d := diff i
    rw [← c i] at d
    have h := d.comp (f := fun x => x + (p i-q i)) (q i)
      ((hasStrictFDerivAt_id (𝕜 := ℝ) (q i)).add_const (p i-q i))
    simpa only [ContinuousLinearMap.comp_id,g] using h
  obtain ⟨G,hG⟩ := simultaneous_fixed_germs q hq g (fun i => by simpa [g,c] using centers i)
    (fun i _ hu => extend_positive_germ _ _ (by simp [g,c,centers]) (T i) (gd i) (pos i) hu)
  obtain ⟨A,hA⟩ := align_marked_germs p q hp hq
  refine ⟨A.trans G,fun i => ?_⟩
  have a : A.homeomorph 1 (p i) = q i := by simpa using (hA i).self_of_nhds
  have atA : Tendsto (A.homeomorph 1) (𝓝 (p i)) (𝓝 (q i)) := by
    simpa only [a] using ((A.homeomorph 1).continuous.continuousAt (x := p i)).tendsto
  have t : Tendsto (fun x : ProjectionPlane => x-p i) (𝓝 (p i)) (𝓝 0) := by
    have hc : Continuous (fun x : ProjectionPlane => x-p i) := by fun_prop
    simpa only [sub_self] using (hc.continuousAt (x := p i)).tendsto
  filter_upwards [t.eventually (hA i),atA.eventually (hG i)] with x hx hy
  have h : A.homeomorph 1 x = q i+(x-p i) := by simpa using hx
  change G.homeomorph 1 (A.homeomorph 1 x) = _
  rw [hy]; change f i (A.homeomorph 1 x + (p i - q i)) = _
  rw [h]; congr 1; abel

/-- The full two oriented transverse branch germs at every matched singular
crossing agree after *one global plane motion*. Both branches use their own
original orientation and parameter, and ordinary crossings need not match. -/
theorem match_crossing_branches_globally {J A B : Type*} [Fintype J]
    (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B) (ι : J ↪ A) (κ : J ↪ B)
    (u v : J × Bool → ProjectionPlane)
    (hP : ∀ i e, HasStrictDerivAt P.curve (u (i,e)) (P.endpoints (ι i,e)))
    (hQ : ∀ i e, HasStrictDerivAt Q.curve (v (i,e)) (Q.endpoints (κ i,e)))
    (hsgn : ∀ i, 0 < pullPlaneDet (u (i,false)) (u (i,true)) *
      pullPlaneDet (v (i,false)) (v (i,true))) :
    ∃ H : AmbientIsotopy ProjectionPlane, ∀ i (e : Bool), ∀ᶠ x in 𝓝 (0:ℝ),
      H.homeomorph 1 (P.curve (x+P.endpoints (ι i,e))) = Q.curve (x+Q.endpoints (κ i,e)) := by
  let p (i : J) := P.curve (P.endpoints (ι i,false))
  let q (i : J) := Q.curve (Q.endpoints (κ i,false))
  obtain ⟨C,h⟩ := P.matched_crossing_neighborhoods Q ι κ u v hP hQ hsgn
  choose inside centers br T deriv orient using h
  obtain ⟨H,eq⟩ := extend_finite_positive_germs p q (P.crossing_points_injective.comp ι.injective)
    (Q.crossing_points_injective.comp κ.injective) (fun _ => C) centers T deriv
    (fun i => orient i _ _ (by norm_num [pullPlaneDet]))
  refine ⟨H,fun i e => ?_⟩
  have c : P.curve (P.endpoints (ι i,e)) = p i := by cases e <;> first | rfl | exact (P.paired _).symm
  have td : Tendsto (fun x : ℝ => P.curve (x+P.endpoints (ι i,e))) (𝓝 0) (𝓝 (p i)) := by
    have hc : Continuous (fun x : ℝ => P.curve (x+P.endpoints (ι i,e))) := P.continuous.comp (continuous_id.add continuous_const)
    simpa only [zero_add,c] using (hc.continuousAt (x := 0)).tendsto
  filter_upwards [td.eventually (eq i),br i e] with x he hb
  exact he.trans hb.2

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.extend_finite_positive_germs
#print axioms KnotRemanence.MarkedPlane.match_crossing_branches_globally
