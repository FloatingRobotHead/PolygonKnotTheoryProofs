import TrexagonCompat
import PlaneSelection
import RegularCutLevels
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace Trefoil.OneHole.Extraction
open Set Filter MeasureTheory Metric TopologicalSpace
open scoped Topology
noncomputable section

private theorem height_preimage_null (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (N : Space →L[ℝ] ℝ) (nz : N≠0) (S : Set ℝ) (null : volume S=0) :
    volume (Icc (0:ℝ) 1 ∩ ((fun a => N (K.curve a)) ⁻¹' S))=0 := by
  let f (a : ℝ) := N (K.curve a)
  have an (a) : AnalyticAt ℝ f a := (N.analyticAt _).comp (K.analytic a trivial)
  have der (a) : deriv f a=N (deriv K.curve a) :=
    (N.hasFDerivAt.comp_hasDerivAt a (K.analytic a trivial).differentiableAt.hasDerivAt).deriv
  have fin := (finite_critical_intercepts K np N nz).biUnion (fun c _ => finite_plane_hits K np N nz c 0 1)
  let D := {a : ℝ | deriv f a≠0}
  let chart (a : D) := ((an a).contDiffAt.hasStrictDerivAt_deriv (n:=1) (by norm_num) |>.hasStrictFDerivAt_equiv a.property).toOpenPartialHomeomorph f
  have atChart (a : D) : (a:ℝ)∈(chart a).source := HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _
  have coeChart (a : D) : (chart a : ℝ → ℝ)=f := rfl
  obtain ⟨T,count,cover⟩ := isOpen_iUnion_countable (fun a : D => (chart a).source) (fun a => (chart a).open_source)
  let bad (a : D) := S ∩ {y | y∈(chart a).target ∧ deriv f ((chart a).symm y)≠0}
  have imageNull (a : D) : volume ((chart a).symm '' bad a)=0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _ (measure_mono_null inter_subset_left null)
    intro y hy
    apply DifferentiableAt.differentiableWithinAt
    apply HasDerivAt.differentiableAt
    apply (chart a).hasDerivAt_symm hy.2.1 hy.2.2
    rw [coeChart]
    exact (an _).differentiableAt.hasDerivAt
  refine measure_mono_null ?_ (measure_union_null (fin.countable.measure_zero volume) ((measure_biUnion_null_iff count).mpr (fun a _ => imageNull a)))
  intro x hx
  by_cases hx' : deriv f x=0
  · left
    exact mem_iUnion₂.mpr ⟨f x,fun ht => ht x rfl ((der x).symm.trans hx'),hx.1,rfl⟩
  · right
    have inside : x∈⋃ a : D, (chart a).source := mem_iUnion.mpr ⟨⟨x,hx'⟩,atChart ⟨x,hx'⟩⟩
    rw [←cover] at inside
    obtain ⟨a,ha,h⟩ := mem_iUnion₂.mp inside
    have inv : (chart a).symm (f x)=x := (chart a).left_inv h
    exact mem_iUnion₂.mpr ⟨a,ha,f x,⟨hx.2,(chart a).map_source h,by rw [inv]; exact hx'⟩,inv⟩

theorem almost_every_anchor_has_good_planes (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (X Y Z : Space →L[ℝ] ℝ) (sep : ∀ v, X v=0 → Y v=0 → Z v=0 → v=0)
    (nz : ∀ d : ℝ × ℝ, cutNormal X Y Z (d,0)≠0) :
    ∀ᵐ a : ℝ, a∈Icc (0:ℝ) 1 → ∀ᵐ d : ℝ × ℝ, ∃ G : GoodCut K,
      G.normal=cutNormal X Y Z (d,0) ∧ G.level=G.normal (K.curve a) := by
  let B := {p : PlaneParams | ¬∃ G : GoodCut K, G.normal=cutNormal X Y Z p ∧ G.level=p.2}
  have bnull : volume B=0 := ae_iff.mp (almost_every_plane_good K np X Y Z sep)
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

private theorem rescale_good {K : AnalyticKnot} (G : GoodCut K) {e : ℝ} (en : e≠0) :
    ∃ J : GoodCut K, J.normal=e • G.normal ∧ J.level=e*G.level := by
  let N := e • G.normal
  have iff' (s : ℝ) : N (K.curve s)=e*G.level ↔ G.normal (K.curve s)=G.level :=
    mul_right_inj' en
  refine ⟨⟨N,e*G.level,fun s hs => mul_ne_zero en (G.transverse s ((iff' s).mp hs)),?_⟩,rfl,rfl⟩
  intro a b c ha hb hc
  exact G.noThree _ _ _ ((iff' _).mp ha) ((iff' _).mp hb) ((iff' _).mp hc)

noncomputable def GoodPlaneAnchor (K : AnalyticKnot) (a : ℝ) : Prop :=
  Dense {N : Space →L[ℝ] ℝ | ∃ G : GoodCut K, G.normal=N ∧ G.level=N (K.curve a)}

theorem almost_every_good_plane_anchor (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∀ᵐ a : ℝ, a∈Icc (0:ℝ) 1 → GoodPlaneAnchor K a := by
  let P (i : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) i
  let e (i : Fin 3) := EuclideanSpace.single i (1:ℝ)
  let N (d : ℝ × ℝ) := cutNormal (P 0) (P 1) (P 2) (d,0)
  have sep (v : Space) (h₀ : P 0 v=0) (h₁ : P 1 v=0) (h₂ : P 2 v=0) : v=0 := by
    ext j; fin_cases j <;> assumption
  have last (d : ℝ × ℝ) : N d (e 2)=1 := by simp [N,cutNormal,P,e,PiLp.single_apply]
  have nz (d : ℝ × ℝ) : N d≠0 := fun z => by have h := last d; rw [z] at h; exact zero_ne_one h
  filter_upwards [almost_every_anchor_has_good_planes K np (P 0) (P 1) (P 2) sep nz] with a directions
  intro ha
  let S := {L : Space →L[ℝ] ℝ | ∃ G : GoodCut K, G.normal=L ∧ G.level=L (K.curve a)}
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
end Trefoil.OneHole.Extraction
