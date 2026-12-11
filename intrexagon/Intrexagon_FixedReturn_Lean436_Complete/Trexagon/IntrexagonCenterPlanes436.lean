import Trefoil.ExposedPlaneAnchor
import IntrexagonSecantCenters436

/-!
# Good cutting planes whose original points are admissible return centers

A null exceptional set of source parameters can be excluded from every plane
intersection. The input can in particular be the countable exceptional set in
`generic_countable_obstructed_secants`.
-/

namespace Trefoil.Intrexagon
open Set Filter MeasureTheory Metric TopologicalSpace OneHole.Extraction
open scoped Topology
open private height_preimage_null from Trefoil.PlanesThroughAnchor
noncomputable section

structure AvoidingGoodCut (K : AnalyticKnot) (bad : Set ℝ) extends GoodCut K where
  avoids : ∀ s ∈ bad, normal (K.curve s) ≠ level

theorem almost_every_plane_avoiding (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {bad : Set ℝ} (nullBad : volume bad=0)
    (X Y Z : Space →L[ℝ] ℝ) (sep : ∀ v, X v=0 → Y v=0 → Z v=0 → v=0) :
    ∀ᵐ p : PlaneParams, ∃ G : AvoidingGoodCut K bad,
      G.normal=cutNormal X Y Z p ∧ G.level=p.2 := by
  let chart (p : PlaneParams) : PlaneParams := (p.1,cutNormal X Y Z p (K.curve p.2))
  let domain : Set PlaneParams := (univ : Set (ℝ × ℝ)) ×ˢ bad
  have zero : volume domain=0 := by
    simp [domain,Measure.volume_eq_prod,Measure.prod_prod,nullBad]
  have dK : Differentiable ℝ K.curve := fun t => (K.analytic t trivial).differentiableAt
  have smooth : DifferentiableOn ℝ chart domain := by
    apply Differentiable.differentiableOn
    dsimp [chart,cutNormal]
    fun_prop
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  haveI : (volume : Measure PlaneParams).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have nullImage := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume smooth zero
  have avoid : ∀ᵐ p : PlaneParams, p ∉ chart '' domain := by
    simpa only [ae_iff,Classical.not_not,setOf_mem_eq] using nullImage
  filter_upwards [almost_every_plane_good K np X Y Z sep,avoid] with p good out
  obtain ⟨G,normal,level⟩ := good
  refine ⟨⟨G,?_⟩,normal,level⟩
  intro s hs hit
  apply out
  refine ⟨(p.1,s),⟨trivial,hs⟩,?_⟩
  apply Prod.ext
  · rfl
  change cutNormal X Y Z (p.1,s) (K.curve s)=p.2
  change cutNormal X Y Z p (K.curve s)=p.2
  rw [←normal,hit,level]

theorem almost_every_anchor_has_avoiding_planes (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {bad : Set ℝ} (nullBad : volume bad = 0)
    (X Y Z : Space →L[ℝ] ℝ) (sep : ∀ v, X v=0 → Y v=0 → Z v=0 → v=0)
    (nz : ∀ d : ℝ × ℝ, cutNormal X Y Z (d,0)≠0) :
    ∀ᵐ a : ℝ, a∈Icc (0:ℝ) 1 → ∀ᵐ d : ℝ × ℝ, ∃ G : AvoidingGoodCut K bad,
      G.normal=cutNormal X Y Z (d,0) ∧ G.level=G.normal (K.curve a) := by
  let B := {p : PlaneParams | ¬∃ G : AvoidingGoodCut K bad, G.normal=cutNormal X Y Z p ∧ G.level=p.2}
  have bnull : volume B=0 := ae_iff.mp (almost_every_plane_avoiding K np nullBad X Y Z sep)
  obtain ⟨S,sub,meas,null⟩ := exists_measurable_superset_of_null bnull
  let N (d : ℝ × ℝ) := cutNormal X Y Z (d,0)
  let pt (p : (ℝ × ℝ) × ℝ) : PlaneParams := (p.1,N p.1 (K.curve p.2))
  have cont : Continuous pt := by
    have c := (K.analytic.contDiff (n:=1)).continuous
    exact continuous_fst.prodMk (((Z.continuous.comp (c.comp continuous_snd)).add
      (continuous_fst.fst.mul (X.continuous.comp (c.comp continuous_snd)))).add
      (continuous_fst.snd.mul (Y.continuous.comp (c.comp continuous_snd))))
  have joint : ∀ᵐ p ∂(volume.prod volume), p∉S := by
    rw [←Measure.volume_eq_prod,ae_iff]; simpa using! null
  have regular : ∀ᵐ d : ℝ × ℝ, ∀ᵐ a : ℝ, ¬(a∈Icc (0:ℝ) 1 ∧ pt (d,a)∈S) := by
    filter_upwards [Measure.ae_ae_of_ae_prod joint] with d hd
    have levels : volume (Prod.mk d ⁻¹' S)=0 := by simpa [ae_iff] using! hd
    have hh := height_preimage_null K np (N d) (nz d) _ levels
    simpa [ae_iff,pt,N,Set.inter_def,and_assoc] using! hh
  have m : MeasurableSet {p : (ℝ × ℝ) × ℝ | ¬(p.2∈Icc (0:ℝ) 1 ∧ pt p∈S)} :=
    (measurable_snd measurableSet_Icc |>.inter (cont.measurable meas)).compl
  filter_upwards [(Measure.ae_ae_comm m).mp regular] with a ha
  intro near
  filter_upwards [ha] with d hd
  have good : pt (d,a)∉B := fun h => hd ⟨near,sub h⟩
  have found := Classical.not_not.mp good
  obtain ⟨G,n,l⟩ := found
  exact ⟨G,n,by rw [n]; exact l⟩

private theorem rescale_good {K : AnalyticKnot} {bad : Set ℝ} (G : AvoidingGoodCut K bad) {e : ℝ} (en : e≠0) :
    ∃ J : AvoidingGoodCut K bad, J.normal=e • G.normal ∧ J.level=e*G.level := by
  let N := e • G.normal
  have iff' (s : ℝ) : N (K.curve s)=e*G.level ↔ G.normal (K.curve s)=G.level :=
    mul_right_inj' en
  refine ⟨⟨⟨N,e*G.level,fun s hs => mul_ne_zero en (G.transverse s ((iff' s).mp hs)),?_⟩,?_⟩,rfl,rfl⟩
  · intro a b c ha hb hc
    exact G.noThree _ _ _ ((iff' _).mp ha) ((iff' _).mp hb) ((iff' _).mp hc)
  · intro s hs hit
    exact G.avoids s hs ((iff' s).mp hit)

noncomputable def AvoidingPlaneAnchor (K : AnalyticKnot) (bad : Set ℝ) (a : ℝ) : Prop :=
  Dense {N : Space →L[ℝ] ℝ | ∃ G : AvoidingGoodCut K bad, G.normal=N ∧ G.level=N (K.curve a)}

theorem almost_every_avoiding_plane_anchor (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {bad : Set ℝ} (nullBad : volume bad=0) :
    ∀ᵐ a : ℝ, a∈Icc (0:ℝ) 1 → AvoidingPlaneAnchor K bad a := by
  let P (i : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) i
  let e (i : Fin 3) := EuclideanSpace.single i (1:ℝ)
  let N (d : ℝ × ℝ) := cutNormal (P 0) (P 1) (P 2) (d,0)
  have sep (v : Space) (h₀ : P 0 v=0) (h₁ : P 1 v=0) (h₂ : P 2 v=0) : v=0 := by
    ext j; fin_cases j <;> assumption
  have last (d : ℝ × ℝ) : N d (e 2)=1 := by simp [N,cutNormal,P,e,PiLp.single_apply]
  have nz (d : ℝ × ℝ) : N d≠0 := fun z => by have h := last d; rw [z] at h; exact zero_ne_one h
  filter_upwards [almost_every_anchor_has_avoiding_planes K np nullBad (P 0) (P 1) (P 2) sep nz] with a directions
  intro ha
  let S := {L : Space →L[ℝ] ℝ | ∃ G : AvoidingGoodCut K bad, G.normal=L ∧ G.level=L (K.curve a)}
  have chart (L : Space →L[ℝ] ℝ) (hL : L (e 2)≠0) : L∈closure S := by
    let k := L (e 2)
    let d : ℝ × ℝ := (L (e 0)/k,L (e 1)/k)
    have decomp (v : Space) : v=v 0 • e 0+v 1 • e 1+v 2 • e 2 := by
      ext i; fin_cases i <;> simp [e,PiLp.single_apply]
    have repr : k • N d=L := by
      ext v
      have vals := congrArg L (decomp v)
      simp only [map_add,map_smul,smul_eq_mul] at vals
      change k*(v 2+L (e 0)/k*v 0+L (e 1)/k*v 1)=L v
      rw [vals]
      field_simp [show k≠0 from hL] <;> ring
    have cont : Continuous (fun d : ℝ × ℝ => k • N d) := by unfold N cutNormal; fun_prop
    have freq := mem_closure_iff_frequently.mp (Measure.dense_of_ae (directions ha) d)
    rw [←repr]
    apply mem_closure_of_frequently_of_tendsto _ (cont.tendsto d)
    apply freq.mono
    rintro z ⟨G,n,g⟩
    obtain ⟨J,jn,jl⟩ := rescale_good G hL
    exact ⟨J,jn.trans (congrArg (k • ·) n),by rw [jl,g,n]; rfl⟩
  intro L
  by_cases hL : L (e 2)≠0
  · exact chart L hL
  push_neg at hL
  let f (t : ℝ) := L+t • P 2
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), f t∈closure S := by
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht
    apply chart
    change L (e 2)+t*P 2 (e 2)≠0
    simpa [hL,P,e,PiLp.single_apply] using! ht.ne'
  have limit : Tendsto f (𝓝[>] 0) (𝓝 L) := by simpa [f] using! (cont.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  exact isClosed_closure.mem_of_tendsto limit near

end
end Trefoil.Intrexagon
