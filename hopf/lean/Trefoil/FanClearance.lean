import TrexagonCompat
import Trefoil.SourceFan
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.MetricSpace.Thickening

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology

abbrev Parameters := ℝ × ℝ × Space
noncomputable def clipScale (k : ℝ) : ℝ := projIcc 0 1 zero_le_one k
theorem continuous_clipScale : Continuous clipScale :=
  continuous_subtype_val.comp (LipschitzWith.projIcc zero_le_one).continuous

theorem remote_clearance_on {K : AnalyticKnot} {a b : ℝ} (F : SourceFan K a b)
    (ha : a∈Ico 0 1) {U : Set ℝ} (compact : IsCompact U) (within : U ⊆ Icc a F.l)
    (safe : ∀ u ∈ U, ∀ z ∈ Ioo (0:ℝ) 1, K.curve u ≠ edge (K.curve a) (K.curve b) z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ u ∈ U, F.D (K.curve u-F.O)≠0 →
      |F.angle (K.curve u)-F.angle (K.curve b)|<δ →
      |F.scale (K.curve u)-clipScale (F.scale (K.curve u))|<δ →
      ‖F.err (K.curve u)‖<δ → False := by
  letI : CompactSpace U := isCompact_iff_compactSpace.mp compact
  let G := dslope K.curve a
  let c := F.angle (K.curve b)
  have C : Continuous K.curve := continuous_iff_continuousAt.mpr fun s => (K.analytic s trivial).continuousAt
  have CG : Continuous G := continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
    ⟨C.continuousOn,(K.analytic a trivial).differentiableAt⟩)
  let R : Set (U × Parameters) := {v |
    F.D (K.curve v.1-F.O)=v.2.2.1*F.D (F.V v.2.1) ∧
    G v.1=(F.D (G v.1)/F.D (F.V v.2.1)) • (F.V v.2.1+v.2.2.2)}
  have cu : Continuous (fun v : U × Parameters => v.1.val) := continuous_subtype_val.comp continuous_fst
  have cv : Continuous (fun v : U × Parameters => F.V v.2.1) := F.V.continuous.comp (continuous_fst.comp continuous_snd)
  have ck : Continuous (fun v : U × Parameters => v.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ce : Continuous (fun v : U × Parameters => v.2.2.2) := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have closedR : IsClosed R := (isClosed_eq (F.D.continuous.comp ((C.comp cu).sub continuous_const))
    (ck.mul (F.D.continuous.comp cv))).inter (isClosed_eq (CG.comp cu)
      (((F.D.continuous.comp (CG.comp cu)).div (F.D.continuous.comp cv) (fun v => (F.depth_pos _).ne')).smul (cv.add ce)))
  let B := Prod.snd '' R
  have closedB : IsClosed B := isClosedMap_snd_of_compactSpace _ closedR
  let T := (fun k : ℝ => (c,k,(0 : Space))) '' Icc 0 1
  have compactT : IsCompact T := isCompact_Icc.image (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have slope (u) : (u-a) • G u=K.curve u-F.O := F.origin ▸ sub_smul_dslope K.curve a u
  have scalar (u) : (u-a)*F.D (G u)=F.D (K.curve u-F.O) := by simpa only [map_smul,smul_eq_mul] using! congrArg F.D (slope u)
  have recover (u h : ℝ) (e : Space)
      (g : G u=(F.D (G u)/F.D (F.V h)) • (F.V h+e)) :
      K.curve u-F.O=(F.D (K.curve u-F.O)/F.D (F.V h)) • (F.V h+e) := by
    calc
      _ = (u-a) • G u := (slope u).symm
      _ = _ := by
        conv_lhs => rw [g,smul_smul]
        rw [←scalar];congr 1;ring
  have disj : T⊆Bᶜ := by
    rintro _ ⟨k,hk,rfl⟩ ⟨⟨u,p⟩,⟨d,g⟩,rfl⟩
    change F.D (K.curve u-F.O)=k*F.D (F.V c) at d
    change G u=(F.D (G u)/F.D (F.V c)) • (F.V c+0) at g
    by_cases atA : u.val=a
    · rw [atA] at g
      simpa [G,dslope_same,F.tangent,K.regular a] using! g
    have H := recover u c 0 g
    rw [d,mul_div_cancel_right₀ _ (F.depth_pos _).ne',add_zero,F.point b ⟨F.lb.le,F.br.le⟩] at H
    have au : a<u.val := lt_of_le_of_ne (within u.property).1 (Ne.symm atA)
    have ub : u.val<b := (within u.property).2.trans_lt F.lb
    have ba := F.br.trans F.ra
    rw [F.origin] at H
    have hit : K.curve u=edge (K.curve a) (K.curve b) k := by
      calc
        _ = K.curve u-K.curve a+K.curve a := (sub_add_cancel ..).symm
        _ = _ := by rw [H];unfold edge;module
    rcases hk.1.eq_or_lt with z|lo
    · exact Cap.distinct_anchor K ha ⟨au,ub.trans ba⟩ (by simpa [←z,edge] using! hit)
    rcases hk.2.eq_or_lt with z|hi
    · exact distinct_in_turn K ha (within u.property).1 ub ba (by simpa [z,edge] using! hit.symm)
    exact safe u u.property k ⟨lo,hi⟩ hit
  obtain ⟨δ,hδ,clear⟩ := compactT.exists_thickening_subset_open closedB.isOpen_compl disj
  refine ⟨δ,hδ,?_⟩
  intro u hu nz h₁ h₂ h₃
  let x := K.curve u
  let p : Parameters := (F.angle x,F.scale x,F.err x)
  have near : p∈thickening δ T := by
    apply mem_thickening_iff.mpr
    refine ⟨(c,clipScale p.2.1,0),⟨_,(projIcc 0 1 zero_le_one p.2.1).property,rfl⟩,?_⟩
    simpa only [Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_zero_right] using! (show _ ∧ _ ∧ _ from ⟨h₁,h₂,h₃⟩)
  apply clear near
  refine ⟨(⟨u,hu⟩,p),⟨(div_mul_cancel₀ _ (F.depth_pos _).ne').symm,?_⟩,rfl⟩
  change G u=(F.D (G u)/F.D (F.V (F.angle x))) • (F.V (F.angle x)+F.err x)
  have ua : u≠a := by intro h;subst u;exact nz (by simp [F.origin])
  apply smul_right_injective Space (sub_ne_zero.mpr ua)
  dsimp only
  rw [slope,smul_smul,←mul_div_assoc,scalar]
  change x-F.O=F.scale x • (F.V (F.angle x)+((F.scale x)⁻¹ • (x-F.O)-F.V (F.angle x)))
  rw [show F.V (F.angle x)+((F.scale x)⁻¹ • (x-F.O)-F.V (F.angle x))=(F.scale x)⁻¹ • (x-F.O) by abel,smul_smul,mul_inv_cancel₀ (show F.scale x≠0 from div_ne_zero nz (F.depth_pos _).ne'),one_smul]
theorem remote_clearance {K : AnalyticKnot} {a b : ℝ} (F : SourceFan K a b)
    (ha : a∈Ico 0 1) (safe : ¬contact K a b) :
    ∃ δ : ℝ, 0<δ ∧ ∀ u ∈ Icc a F.l, F.D (K.curve u-F.O)≠0 →
      |F.angle (K.curve u)-F.angle (K.curve b)|<δ →
      |F.scale (K.curve u)-clipScale (F.scale (K.curve u))|<δ →
      ‖F.err (K.curve u)‖<δ → False := by
  apply remote_clearance_on F ha isCompact_Icc Subset.rfl
  intro u hu z hz eq
  by_cases e : u=a
  · subst u
    have h : z • (K.curve b-K.curve a)=0 := by
      calc
        _ = edge (K.curve a) (K.curve b) z-K.curve a := by dsimp [edge]; module
        _ = 0 := by rw [←eq,sub_self]
    exact (sub_ne_zero.mpr (Cap.distinct_anchor K ha ⟨F.al.trans F.lb,F.br.trans F.ra⟩))
      ((smul_eq_zero.mp h).resolve_left hz.1.ne')
  exact safe ⟨u,⟨lt_of_le_of_ne hu.1 (Ne.symm e),hu.2.trans_lt F.lb⟩,z,hz,eq⟩

end Trefoil.Slide
