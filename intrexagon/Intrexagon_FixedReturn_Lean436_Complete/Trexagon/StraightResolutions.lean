import TrexagonCompat
import ResolutionPair

namespace Trefoil.OneHole.Extraction
open Filter Set Metric
open scoped Topology
noncomputable section

noncomputable def vertexTrace (v : Fin 6 → Space) (y : Space) :=
  range (polygonMap (Function.update v 5 y))

theorem one_type_per_half_ball {v : Fin 6 → Space} {N : Space →L[ℝ] ℝ} {c : ℝ}
    (near : OffPlaneResolution v N c) :
    ∃ ε>0, ∀ x∈ball (v 5) ε, ∀ y∈ball (v 5) ε, 0<(N x-c)*(N y-c) →
      AmbientIsotopic (vertexTrace v x) (vertexTrace v y) := by
  obtain ⟨ε,hε,embedded⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨ε,hε,fun x hx y hy sign => ?_⟩
  let p (s : Time) := edge x y s
  have cp : Continuous p := by dsimp [p,edge]; fun_prop
  have at0 : p 0=x := by simp [p,edge]
  have at1 : p 1=y := by simp [p,edge]
  have inside (s : Time) : p s∈ball (v 5) ε := by
    exact convex_ball (v 5) ε hx hy (sub_nonneg.mpr s.property.2) s.property.1 (by ring)
  have nz (s : Time) : N (p s)≠c := by
    have eq : N (p s)-c=(1-(s:ℝ))*(N x-c)+(s:ℝ)*(N y-c) := by dsimp [p,edge]; simp; ring
    apply sub_ne_zero.mp
    rw [eq]
    rcases mul_pos_iff.mp sign with ⟨xp,yp⟩|⟨xn,yn⟩
    · exact (show 0<(1-(s:ℝ))*(N x-c)+(s:ℝ)*(N y-c) from
        convex_Ioi (0:ℝ) xp yp (sub_nonneg.mpr s.property.2) s.property.1 (by ring)).ne'
    · exact (show (1-(s:ℝ))*(N x-c)+(s:ℝ)*(N y-c)<0 from
        convex_Iio (0:ℝ) xn yn (sub_nonneg.mpr s.property.2) s.property.1 (by ring)).ne
  have localType (s : Time) : ∀ᶠ j in 𝓝 s, AmbientIsotopic (vertexTrace v (p s)) (vertexTrace v (p j)) := by
    have atS := move_sixth_vertex (Function.update v 5 (p s)) (embedded (inside s) (nz s))
    simp only [Function.update_self,Function.update_idem] at atS
    exact cp.continuousAt.eventually atS
  let S := {s : Time | AmbientIsotopic (vertexTrace v x) (vertexTrace v (p s))}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr; intro s yes
    exact (localType s).mono (fun _ h => AmbientIsotopic.trans yes h)
  have hc : IsOpen Sᶜ := by
    apply isOpen_iff_mem_nhds.mpr; intro s no
    exact (localType s).mono (fun _ h yes => no (AmbientIsotopic.trans yes h.symm))
  have start : (0:Time)∈S := by change AmbientIsotopic _ (vertexTrace v (p 0)); rw [at0]; exact .refl _
  have all := (show IsClopen S from ⟨isOpen_compl_iff.mp hc,ho⟩).eq_univ (show S.Nonempty from ⟨0,start⟩)
  have last : (1:Time)∈S := by rw [all]; trivial
  change AmbientIsotopic _ (vertexTrace v (p 1)) at last; rwa [at1] at last

noncomputable def straightTrace (K : AnalyticKnot) (t : Fin 6 → ℝ) (h : ℝ) :=
  vertexTrace (K.curve ∘ t) (K.curve (t 5)+h • deriv K.curve (t 5))

theorem source_matches_straight {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r : ℝ} (G : GoodCut K)
    (a : G.normal (K.curve (t 0))=G.level) (b : G.normal (K.curve (t 5))=G.level)
    (left : G.normal (K.curve l)=G.level) (right : G.normal (K.curve r)=G.level)
    (wall : OffPlaneResolution (K.curve ∘ t) G.normal G.level) (family : SourceResolutions K t l r) :
    ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → AmbientIsotopic (resolvedTrace K t h) (straightTrace K t h) := by
  let B := K.curve (t 5)
  let V := deriv K.curve (t 5)
  let v := K.curve ∘ t
  let y (h : ℝ) := K.curve (t 5+h)
  let z (h : ℝ) := B+h • V
  obtain ⟨ε,hε,same⟩ := one_type_per_half_ball wall
  have cy : Continuous y := (K.analytic.contDiff (n:=1)).continuous.comp (continuous_const.add continuous_id)
  have cz : Continuous z := by dsimp [z]; fun_prop
  have by0 : y 0∈ball (v 5) ε := by simpa [v,y] using! hε
  have bz0 : z 0∈ball (v 5) ε := by simpa [v,z,B] using! hε
  have d : G.normal V≠0 := G.transverse (t 5) b
  filter_upwards [cy.continuousAt.eventually (isOpen_ball.mem_nhds by0),
    cz.continuousAt.eventually (isOpen_ball.mem_nhds bz0),family] with h hy hz src
  intro nonzero
  obtain ⟨_,_,_,i,hi,j,_,u,hit,eq⟩ := src nonzero
  have e := congrArg G.normal eq
  have coord : i*(G.normal (y h)-G.level)=u*G.normal V := by
    simp only [edge,map_sub,map_add,map_smul,smul_eq_mul,a,left,right] at e
    change i*(G.normal (K.curve (t 5+h))-G.level)=u*G.normal (deriv K.curve (t 5))
    linear_combination e
  have zz : G.normal (z h)-G.level=h*G.normal V := by simp [z,B,b]
  have sg : 0<(G.normal (y h)-G.level)*(G.normal (z h)-G.level) := by
    rw [zz]
    apply pos_of_mul_pos_right (a:=i) _ hi.1.le
    calc
      0 < (h*u)*(G.normal V)^2 := mul_pos hit (sq_pos_of_ne_zero d)
      _ = (i*(G.normal (y h)-G.level))*(h*G.normal V) := by rw [coord]; ring
      _ = _ := by ring
  have cfg : Function.update v 5 (y h)=resolvedVertices K t h := by
    funext i; by_cases eq : i=5
    · subst i; simp [resolvedVertices,y]
    · simp [resolvedVertices,v,Function.update_of_ne eq,eq]
  have eqTrace : vertexTrace v (y h)=resolvedTrace K t h := by rw [vertexTrace,cfg]; rfl
  rw [←eqTrace]; exact same _ hy _ hz sg

theorem straight_models_of_good_cut {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ (t : Fin 6 → ℝ) (P : Space), t 0=a ∧ t 5=b ∧
      (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      SmoothedCase K t l r P ∧ SourceResolutions K t l r ∧
      (∀ᶠ h in 𝓝 (0:ℝ), h≠0 → AmbientIsotopic (resolvedTrace K t h) (straightTrace K t h)) := by
  obtain ⟨t,P,first,last,hit,smooth,wall,_,family⟩ := smoothed_resolutions_with_neighborhood np pair G ha hr hb
  obtain ⟨v,hv,w,hw,cut,ret⟩ := hit
  have e := congrArg G.normal (cut.symm.trans ret)
  simp only [edge,map_add,map_smul,smul_eq_mul,ha,hb,hr] at e
  have zero : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination e
  have hl := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_pos.mpr hv.2).ne')
  exact ⟨t,P,first,last,⟨v,hv,w,hw,cut,ret⟩,smooth,family,source_matches_straight G (by rwa [first]) (by rwa [last]) hl hr wall family⟩

structure StraightPair (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r h : ℝ) : Prop where
  scale_pos : 0<h
  source_pos : SourceAt K t l r h
  source_neg : SourceAt K t l r (-h)
  match_pos : AmbientIsotopic (resolvedTrace K t h) (straightTrace K t h)
  match_neg : AmbientIsotopic (resolvedTrace K t (-h)) (straightTrace K t (-h))

theorem straight_pair_of_good_cut {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ (t : Fin 6 → ℝ) (P : Space), t 0=a ∧ t 5=b ∧
      (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      SmoothedCase K t l r P ∧ ∃ δ>0, ∀ h∈Ioo 0 δ, StraightPair K t l r h := by
  obtain ⟨t,P,start,finish,hit,smooth,family,sameType⟩ := straight_models_of_good_cut np pair G ha hr hb
  have near := Metric.eventually_nhds_iff.mp (family.and sameType)
  obtain ⟨δ,hδ,all⟩ := near
  refine ⟨t,P,start,finish,hit,smooth,δ,hδ,fun h hh => ?_⟩
  have pos := all (y:=h) (by simpa [Real.dist_eq,abs_of_pos hh.1] using! hh.2)
  have neg := all (y:=-h) (by simpa [Real.dist_eq,abs_of_pos hh.1] using! hh.2)
  have nz := (neg_lt_zero.mpr hh.1).ne
  exact ⟨hh.1,pos.1 hh.1.ne',neg.1 nz,pos.2 hh.1.ne',neg.2 nz⟩

theorem inscribed_trefoil_of_straight_pair {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r h : ℝ}
    (pair : StraightPair K t l r h) {m : Bool}
    (knot : AmbientIsotopic (straightTrace K t h) (torusTrefoil m) ∨
      AmbientIsotopic (straightTrace K t (-h)) (torusTrefoil m)) : HasTrefoilHexagon K := by
  have transfer (u : ℝ) (src : SourceAt K t l r u)
      (matchK : AmbientIsotopic (resolvedTrace K t u) (straightTrace K t u))
      (result : AmbientIsotopic (straightTrace K t u) (torusTrefoil m)) : HasTrefoilHexagon K :=
    hexagon_of_cyclic_source_order K _ src.1 src.2.1 src.2.2.1 m (matchK.trans result)
  exact knot.elim (transfer h pair.source_pos pair.match_pos) (transfer (-h) pair.source_neg pair.match_neg)

end
end Trefoil.OneHole.Extraction
