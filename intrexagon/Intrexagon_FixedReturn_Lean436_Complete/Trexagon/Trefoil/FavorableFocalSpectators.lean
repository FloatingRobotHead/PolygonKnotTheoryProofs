import TrexagonCompat
import Trefoil.ClassifiedMovingFocusSplit
import FocusCasesSpectatorClearance

namespace Trefoil.FocusCases
open Set Filter Metric Cone
open scoped Topology
noncomputable section

theorem ReturnCrossing.locally_unique {K : AnalyticKnot} {a t j x p : ℝ}
    (P : ReturnCrossing K a t j x) (A : K.curve a=0) (T : K.curve t=toSpace (1,0,0))
    (G : LateralHit K j x p) (xp : 0<x) :
    ∃ U∈𝓝 j, ∀ᶠ h in 𝓝 (0:ℝ), ∀ s∈U, ∀ f : ℝ,
      (∀ i : Fin 3, i<2 → edge (K.curve a) (K.curve (t+h)) f i=K.curve s i) →
      s=P.time h ∧ f=P.fraction h := by
  let X (s : ℝ) := K.curve s 0
  let Y (s : ℝ) := K.curve s 1
  let ray (s : ℝ) := Y s/X s
  have xx : X j=x := G.level
  have yy : Y j=0 := by simpa [Y] using! G.germ.self_of_nhds.1
  have xn : X j≠0 := xx ▸ xp.ne'
  have ax : AnalyticAt ℝ X j := K.coordAt 0 j
  have ar : AnalyticAt ℝ ray j := (K.coordAt 1 j).div ax xn
  have dr : deriv ray j≠0 := by
    rw [show deriv ray j=_ from (G.hasDerivAt_transverse.div ax.differentiableAt.hasDerivAt xn).deriv,show K.curve j 1=0 from yy]
    simpa using! div_ne_zero (mul_ne_zero G.transverse xn) (pow_ne_zero 2 xn)
  have strict := ((ar.contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt_equiv dr
  let W := strict.toOpenPartialHomeomorph ray
  let U := W.source∩{s | X s≠0}
  have un : U∈𝓝 j := inter_mem (W.open_source.mem_nhds strict.mem_toOpenPartialHomeomorph_source)
    (ax.continuousAt.eventually_ne xn)
  have tx : ∀ᶠ h in 𝓝 (0:ℝ), X (t+h)≠0 :=
    (((K.coordAt 0 t).continuousAt.comp_of_eq (continuous_const.add continuous_id).continuousAt (add_zero t)).eventually_ne
      (by change K.curve (t+0) 0≠0; rw [add_zero,T]; exact one_ne_zero))
  have tn : ∀ᶠ h in 𝓝 (0:ℝ), P.time h∈U :=
    (P.at_zero.1 ▸ P.time_analytic.continuousAt.tendsto).eventually un
  refine ⟨U,un,?_⟩
  filter_upwards [P.projected,tn,tx] with h proj near nz
  intro s hs f same
  have angle (k v : ℝ) (nonzero : X k≠0)
      (eq : ∀ i : Fin 3, i<2 → edge (K.curve a) (K.curve (t+h)) v i=K.curve k i) :
      ray k=Y (t+h)/X (t+h) := by
    have eq' (i : Fin 3) (hi : i<2) : v*K.curve (t+h) i=K.curve k i := by
      simpa [A,edge,PiLp.smul_apply] using! eq i hi
    apply (div_eq_div_iff nonzero nz).mpr
    change K.curve k 1 * _ = _ * K.curve k 0
    rw [←eq' 1 (by decide),←eq' 0 (by decide)]
    dsimp [X,Y]; ring
  have sameTime : s=P.time h := W.injOn hs.1 near.1
    ((angle s f hs.2 same).trans (angle _ _ near.2 proj.2).symm)
  refine ⟨sameTime,?_⟩
  apply mul_right_cancel₀ nz
  rw [sameTime] at same
  simpa [X,A,edge,PiLp.smul_apply] using! (same 0 (by decide)).trans (proj.2 0 (by decide)).symm

theorem favorable_lateral_sides {K : AnalyticKnot} {a t c j x p C D k₀ : ℝ}
    (A : K.curve a=0) (T : LateralHit K t 1 p) (F : FocalHit K c p)
    (J : LateralHit K j x p) (inside : p∈Ioo (0:ℝ) 1)
    (hx : x∈Ioo (0:ℝ) 1) (off : x≠p) (fav : 0<F.vertical 0)
    (cn : 0≤C) (dn : 0≤D) (kp : 0<k₀) :
    ∃ (P : ReturnCrossing K a t j x) (r : ℝ), 0<r ∧
      (∀ᶠ h in 𝓝[≠] (0:ℝ), 0<(x-p)*P.gap h) ∧
      ∀ᶠ s in 𝓝[≠] (0:ℝ), 0<(x-p)*s → ∀ (outer : Space) (δ k u : ℝ),
        |outer 1|≤C*s^2 → |outer 2|≤D*s^4 → 0≤δ → k∈Icc k₀ 1 → |u|<r →
        let V := edge outer (regularizedFocalPoint K c 1 δ s) k
        V 1=K.curve (j+u) 1 → 0<(x-p)*(V 2-K.curve (j+u) 2) := by
  obtain ⟨P,B,cb,b0,_,gap⟩ := ordinary_terminal_gap A T J hx off inside.2.ne inside.1.ne'
  obtain ⟨r,rp,near⟩ := focal_connector_lateral_height_gap F J (Or.inl rfl) (by simpa using! fav) cn dn kp
  refine ⟨P,r,rp,?_,?_⟩
  · have positive : 0<(x-p)*B 0 := by
      rw [b0]
      have form : (x-p)*((T.velocity 0)^2*x*p*(1-x)/((p-1)*(p-x)))=
          (T.velocity 0)^2*x*p*(1-x)/(1-p) := by
        field_simp [sub_ne_zero.mpr (Ne.symm off),sub_ne_zero.mpr inside.2.ne,
          sub_ne_zero.mpr inside.2.ne']; ring
      rw [form]
      exact div_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero T.transverse) hx.1) inside.1)
        (sub_pos.mpr hx.2)) (sub_pos.mpr inside.2)
    have nearby := (continuousAt_const.mul cb).eventually (Ioi_mem_nhds positive)
    filter_upwards [gap.filter_mono nhdsWithin_le_nhds,nearby.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h g pos n
    rw [g,mul_left_comm]
    exact mul_pos (sq_pos_of_ne_zero (show h≠0 from n)) pos
  · filter_upwards [near] with s h
    intro same outer δ k u oy oz reg unit small
    dsimp only
    intro yeq
    have val := h outer δ k u oy oz reg unit small yeq
    simp only [one_mul] at val
    rcases mul_pos_iff.mp same with ⟨l,m⟩|⟨l,m⟩
    · exact mul_pos l ((mul_pos_iff_of_pos_left m).mp val)
    · exact mul_pos_of_neg_of_neg l (lt_of_not_ge (fun nn => (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg m.le nn)) val))

end
end Trefoil.FocusCases
