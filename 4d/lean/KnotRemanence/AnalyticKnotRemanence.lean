module

public import KnotRemanence.AnalyticPolygonPadding
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Every nonempty source interval contains three independent points in
their traversal order. A triangle represents the polygonal unknot. -/
theorem exists_inscribed_triangle (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) {a b : ℝ} (hab : a < b) :
    ∃ u : Fin 3 → ℝ, u ∈ orderedParameterChamber 3 a b ∧
      u ∉ coplanarityWalls γ 3 ∧ VertexGeneralPosition (fun i => γ (u i)) ∧
      AffineIndependent ℝ (fun i => γ (u i)) := by
  let V := orderedParameterChamber 4 a b
  have hV : V.Nonempty := by
    let w (i : Fin 4) := a+((i.val:ℝ)+1)/5*(b-a)
    refine ⟨w,?_ ,?_⟩
    · intro i j hij
      have hlt : (i.val:ℝ) < (j.val:ℝ) := by
        have h : i.val < j.val := hij
        exact_mod_cast h
      have hpos : 0 < b-a := sub_pos.mpr hab
      have hc : ((i.val:ℝ)+1)/5 < ((j.val:ℝ)+1)/5 := by linarith
      unfold w
      linarith [mul_lt_mul_of_pos_right hc hpos]
    · intro i
      have h0 : 0 ≤ (i.val:ℝ) := Nat.cast_nonneg _
      have hI : (i.val:ℝ) < 4 := by exact_mod_cast i.isLt
      have hpos : 0 < b-a := sub_pos.mpr hab
      have hlo : 0 < ((i.val:ℝ)+1)/5 := by linarith
      have hhi : ((i.val:ℝ)+1)/5 < 1 := by linarith
      have hmix := mul_lt_mul_of_pos_right hhi hpos
      have hpos' := mul_pos hlo hpos
      exact ⟨by dsimp [w]; linarith,by dsimp [w]; linarith⟩
  have hdense := (nonplanar_coplanarityWalls_closed_dense_compl γ hγ hplane 4).2
  obtain ⟨w,hw,hwall⟩ := hdense.inter_open_nonempty V (orderedParameterChamber_open 4 a b) hV
  let u : Fin 3 → ℝ := w ∘ Fin.castSucc
  have hgp := vertexGeneralPosition_of_off_walls γ w (by norm_num) hwall
  have hinj : Function.Injective (Fin.castSucc : Fin 3 → Fin 4) := Fin.castSucc_injective 3
  have hns : u ∉ coplanarityWalls γ 3 := by
    rintro ⟨q,hq,_⟩
    have h := Fintype.card_le_of_injective q hq
    simp at h
  exact ⟨u,⟨hw.1.comp Fin.strictMono_castSucc,fun i => hw.2 _⟩,hns,
    hgp.restrict _ hinj,hgp.triples _ hinj⟩

/-- A spatial trace is unknotted when it is ambient isotopic to a
noncollinear triangle. -/
def IsUnknotTrace (s : Set Point3) : Prop :=
  ∃ p : Fin 3 → Point3, AffineIndependent ℝ p ∧
    TraceAmbientRelated (numberedPolygon (by norm_num : 3 ≤ 3) p).trace s

theorem exists_inscribed_unknot_of_count (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) {a b : ℝ} (hab : a < b)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ w : Fin n → ℝ, w ∈ orderedParameterChamber n a b ∧ w ∉ coplanarityWalls γ n ∧
      (numberedPolygon hn (fun i => γ (w i))).HasSimpleEdges ∧
      IsUnknotTrace (numberedPolygon hn (fun i => γ (w i))).trace := by
  obtain ⟨u,hu,hw,hp,htriangle⟩ := exists_inscribed_triangle γ hγ hplane hab
  obtain ⟨w,hw,hwall,hgp,hrel⟩ :=
    analytic_ordered_padding le_rfl hn γ hγ hplane a b u hu hw hp
  exact ⟨w,hw,hwall,(numberedPolygon hn _).simple_edges_of_general_position hgp,_,htriangle,hrel⟩

/-- The 4d remanence conclusion, including every larger exact count,
conditional on the bounded Gauss diagram formula for regular slices. -/
theorem analytic_4d_remanence_and_padding {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (L : ℝ) [Fact (0 < L)] (γ vel : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (hper : Function.Periodic γ L)
    (hi : InjOn γ (Ico 0 L)) (hvel : ∀ t, HasDerivAt γ (vel t) t)
    (hc : Continuous vel) (hr : ∀ t, vel t ≠ 0)
    (v : Set Point3 → G) (hv : TraceIsotopyInvariant v)
    (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (hsource : v (γ '' Ico 0 L) ≠ 0) :
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
      (numberedPolygon hn (fun i => γ (u i))).HasSimpleEdges ∧
      v (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0 ∧
      ∀ (N : ℕ) (hN : 4*d ≤ N), ∃ w : Fin N → ℝ,
        w ∈ orderedParameterChamber N 0 L ∧ w ∉ coplanarityWalls γ N ∧
        (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).HasSimpleEdges ∧
        TraceAmbientRelated (numberedPolygon hn (fun i => γ (u i))).trace
          (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).trace ∧
        v (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).trace ≠ 0 := by
  obtain ⟨t,ht,htW,htGP,_⟩ := exists_inscribed_triangle γ hγ hplane (Fact.out : 0 < L)
  let T := (numberedPolygon (by norm_num : 3 ≤ 3) (fun i => γ (t i))).trace
  have hsmall : ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
      VertexGeneralPosition (fun i => γ (u i)) ∧
      v (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0 := by
    by_cases hT : v T = 0
    · have hzero (n : ℕ) (hn : 5 ≤ n) : ∃ (h₃ : 3 ≤ n) (u : Fin n → ℝ),
          u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
          v (numberedPolygon h₃ (fun i => γ (u i))).trace = 0 := by
        obtain ⟨w,hw,hwW,_,hrel⟩ :=
          analytic_ordered_padding le_rfl (by omega : 3 ≤ n) γ hγ hplane 0 L t ht htW htGP
        exact ⟨by omega,w,hw,hwW,(hv _ _ hrel).symm.trans hT⟩
      exact analytic_source_4d_of_gauss_formula hd L γ vel hγ hplane hper hi hvel hc hr
        v hv weight formula hzero hsource
    · exact ⟨3,le_rfl,t,by omega,ht,htW,htGP,hT⟩
  obtain ⟨n,hn,u,hb,hu,hw,hgp,hnon⟩ := hsmall
  refine ⟨n,hn,u,hb,hu,hw, (numberedPolygon hn _).simple_edges_of_general_position hgp,hnon,?_⟩
  intro N hN
  obtain ⟨w,hw',hwW,hwgp,hr⟩ := analytic_ordered_padding hn (hb.trans hN) γ hγ hplane 0 L u hu hw hgp
  exact ⟨w,hw',hwW,(numberedPolygon (by omega) _).simple_edges_of_general_position hwgp,hr,
    fun h => hnon ((hv _ _ hr).trans h)⟩

theorem angularLift_fundamentalImage (L : ℝ) [hL : Fact (0 < L)] (K : Circle → Point3) :
    angularLift L K '' Ico 0 L = range K := by
  let e := AddCircle.homeomorphCircle (T := L) hL.out.ne'
  ext z
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨e (t : AddCircle L),rfl⟩
  · rintro ⟨x,rfl⟩
    let a := (AddCircle.equivIco L 0 (e.symm x) : ℝ)
    have ha : a ∈ Ico 0 L := by
      simpa using (AddCircle.equivIco L 0 (e.symm x)).property
    refine ⟨a,ha,?_⟩
    change K (e (a : AddCircle L)) = K x
    rw [show (a : AddCircle L) = e.symm x from AddCircle.coe_equivIco,
      e.apply_symm_apply]

/-- The complete geometric remanence statement on an embedded circle.
The only invariant-specific input after isotopy invariance is the bounded
formula at the verified regular Gauss slices. -/
theorem analytic_circle_4d_remanence {G : Type*} [AddCommGroup G] {d : ℕ}
    (hd : 1 ≤ d) (L : ℝ) [Fact (0 < L)] (K : Circle → Point3) (hK : IsEmbedding K)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => angularLift L K s i) t)
    (hreg : ∀ t, sourceVelocity (angularLift L K) t ≠ 0)
    (hplane : ¬ Coplanar ℝ (range K)) (v : Set Point3 → G)
    (hv : TraceIsotopyInvariant v) (weight : ArrowShape → G) (formula : BoundedPolygonGaussFormula d v weight)
    (hsource : v (range K) ≠ 0) :
    let γ := angularLift L K
    ∃ (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℝ), n ≤ 4*d ∧
      u ∈ orderedParameterChamber n 0 L ∧ u ∉ coplanarityWalls γ n ∧
      (numberedPolygon hn (fun i => γ (u i))).HasSimpleEdges ∧
      v (numberedPolygon hn (fun i => γ (u i))).trace ≠ 0 ∧
      ∀ (N : ℕ) (hN : 4*d ≤ N), ∃ w : Fin N → ℝ,
        w ∈ orderedParameterChamber N 0 L ∧ w ∉ coplanarityWalls γ N ∧
        (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).HasSimpleEdges ∧
        TraceAmbientRelated (numberedPolygon hn (fun i => γ (u i))).trace
          (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).trace ∧
        v (numberedPolygon (show 3 ≤ N by omega) (fun i => γ (w i))).trace ≠ 0 := by
  let γ := angularLift L K
  obtain ⟨hc,hper,himage,hinj⟩ := circle_source_lift L K hK
  have hplane' : ¬ Coplanar ℝ (range γ) := himage.symm ▸ hplane
  have hder (t : ℝ) : HasDerivAt γ (sourceVelocity γ t) t := by
    apply hasDerivAt_pi.mpr
    intro i
    exact (hγ i t).differentiableAt.hasDerivAt
  have hvcont : Continuous (sourceVelocity γ) := continuous_pi (fun i =>
    continuous_iff_continuousAt.mpr (fun t => (hγ i t).deriv.continuousAt))
  have hsource' : v (γ '' Ico 0 L) ≠ 0 := angularLift_fundamentalImage L K |>.symm ▸ hsource
  have hi : InjOn γ (Ico 0 L) := by
    intro x hx y hy hxy
    exact hinj 0 (by simpa only [zero_add] using hx) (by simpa only [zero_add] using hy) hxy
  exact analytic_4d_remanence_and_padding hd L γ (sourceVelocity γ) hγ hplane' hper
    hi hder hvcont hreg v hv weight formula hsource' 

end
end KnotRemanence
