import TrexagonCompat
import StationaryEndpointConnectors

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

noncomputable def scaledPlane (e : ℝ) (C X : Space) : ℝ :=
  e^2*C 0*X 0+e*C 1*X 1+C 2*X 2

theorem apex_hits_scaled_planes {K : AnalyticKnot} {t : ℝ}
    (P : ApexHit K t 1) (C : ℝ → Space)
    (cont : ContinuousAt C 0) (vertical : C 0 2≠0) :
    ∃ h : ℝ → ℝ,
      Tendsto h (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun e => h e/e^2) (𝓝[>] 0)
        (𝓝 (-C 0 0/(C 0 2*P.vertical 0))) ∧
      ScaledEndpoint (fun e => K.curve (t+h e)) 1 0 (-C 0 0/C 0 2) ∧
      ∀ᶠ e : ℝ in 𝓝[>] 0,
        |h e|≤e ∧ scaledPlane e (C e) (K.curve (t+h e))=0 := by
  classical
  let F := 𝓝[>] (0:ℝ)
  have et : Tendsto id F (𝓝 0) := nhdsWithin_le_nhds
  have coord (j : Fin 3) : ContinuousAt (fun e => C e j) 0 :=
    ((EuclideanSpace.proj j).continuous.continuousAt.comp cont)
  let f (e h : ℝ) := scaledPlane e (C e) (K.curve (t+h))
  let d := C 0 2*P.vertical 0
  have dn : d≠0 := mul_ne_zero vertical P.exits
  have X : ContinuousAt (fun h => K.curve (t+h) 0) 0 :=
    (K.coordAt 0 t).continuousAt.comp_of_eq
      (continuousAt_const.add continuousAt_id) (add_zero _)
  have x0 : K.curve (t+0) 0=1 := by simpa using! P.level
  have sign (s : ℝ) :
      Tendsto (fun e => e*(C e 0)*K.curve (t+e*s) 0+
        e*(C e 1)*s*P.lateral (e*s)+(C e 2)*s*P.vertical (e*s)) F (𝓝 (s*d)) := by
    have hs : Tendsto (fun e => e*s) F (𝓝 0) := by simpa using! et.mul_const s
    have cx := X.tendsto.comp hs
    have a := ((et.mul ((coord 0).tendsto.mono_left nhdsWithin_le_nhds)).mul cx)
    have b := (((et.mul ((coord 1).tendsto.mono_left nhdsWithin_le_nhds)).mul_const s).mul
      (P.lat_cont.tendsto.comp hs))
    have c := (((coord 2).tendsto.mono_left nhdsWithin_le_nhds).mul_const s).mul
      (P.vert_cont.tendsto.comp hs)
    simpa [d,mul_comm,mul_left_comm,mul_assoc] using! (a.add b).add c
  have normalized (s : ℝ) :
      ∀ᶠ e : ℝ in F,
        f e (e*s)=e*(e*(C e 0)*K.curve (t+e*s) 0+
          e*(C e 1)*s*P.lateral (e*s)+(C e 2)*s*P.vertical (e*s)) := by
    have hs : Tendsto (fun e => e*s) F (𝓝 0) := by simpa using! et.mul_const s
    filter_upwards [hs.eventually P.germ] with e he
    dsimp [f,scaledPlane]
    rw [he.1,he.2]
    ring
  have bounds : ∀ᶠ e : ℝ in F,
      d*f e (-e)<0 ∧ 0<d*f e e := by
    have lo := ((tendsto_const_nhds (x:=d)).mul (sign (-1))).eventually_lt_const
      (show d*(-1*d)<0 by nlinarith [sq_pos_of_ne_zero dn])
    have hi := ((tendsto_const_nhds (x:=d)).mul (sign 1)).eventually_const_lt
      (show 0<d*(1*d) by nlinarith [sq_pos_of_ne_zero dn])
    filter_upwards [lo,hi,normalized (-1),normalized 1,self_mem_nhdsWithin] with e lo hi el eh ep
    have ep : 0<e := ep
    simp only [mul_neg_one,mul_one] at el eh lo hi
    rw [el,eh]
    constructor
    · rw [mul_left_comm]; exact mul_neg_of_pos_of_neg ep lo
    · rw [mul_left_comm]; exact mul_pos ep hi
  have exists_hit : ∀ᶠ e : ℝ in F, ∃ h∈Icc (-e) e, f e h=0 := by
    filter_upwards [bounds,self_mem_nhdsWithin] with e he ep
    have ef : Continuous (fun h => d*f e h) := by
      have ck := (K.analytic.contDiff (n:=1)).continuous
      dsimp [f,scaledPlane]
      fun_prop
    obtain ⟨h,hh,eq⟩ := intermediate_value_Icc
      (show -e≤e by have : 0<e := ep; linarith) ef.continuousOn
      (show (0:ℝ)∈Icc (d*f e (-e)) (d*f e e) from ⟨he.1.le,he.2.le⟩)
    exact ⟨h,hh,(mul_eq_zero.mp eq).resolve_left dn⟩
  let h (e : ℝ) := if hit : ∃ h∈Icc (-e) e, f e h=0 then Classical.choose hit else 0
  have hit : ∀ᶠ e : ℝ in F, |h e|≤e ∧ f e (h e)=0 := by
    filter_upwards [exists_hit] with e he
    have hs := Classical.choose_spec he
    simpa only [h,dif_pos he,abs_le] using! hs
  have ht : Tendsto h F (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) (by simpa only [Real.norm_eq_abs] using! hit.mono fun _ h => h.1) et
  let D (e : ℝ) := e*(C e 1)*P.lateral (h e)+(C e 2)*P.vertical (h e)
  have dlim : Tendsto D F (𝓝 d) := by
    have l := ((et.mul ((coord 1).tendsto.mono_left nhdsWithin_le_nhds)).mul
      (P.lat_cont.tendsto.comp ht)).add
      (((coord 2).tendsto.mono_left nhdsWithin_le_nhds).mul (P.vert_cont.tendsto.comp ht))
    simpa [D,d] using! l
  have xlim : Tendsto (fun e => K.curve (t+h e) 0) F (𝓝 1) := x0 ▸ X.tendsto.comp ht
  have ratio_eq : ∀ᶠ e : ℝ in F,
      h e/e^2 = -(C e 0*K.curve (t+h e) 0)/D e := by
    filter_upwards [hit,ht.eventually P.germ,dlim.eventually_ne dn,self_mem_nhdsWithin]
      with e he fact ne ep
    have eq := he.2
    dsimp [f,scaledPlane] at eq
    rw [fact.1,fact.2] at eq
    have e0 : e≠0 := (show 0<e from ep).ne'
    apply (div_eq_div_iff (pow_ne_zero 2 e0) ne).mpr
    dsimp [D]
    nlinarith only [eq]
  have ratio : Tendsto (fun e => h e/e^2) F (𝓝 (-C 0 0/d)) := by
    have lim := ((((coord 0).tendsto.mono_left nhdsWithin_le_nhds).mul xlim).neg).div dlim dn
    simp only [mul_one] at lim
    apply lim.congr'
    filter_upwards [ratio_eq] with e he
    simpa using! he.symm
  have transverse : Tendsto (fun e => K.curve (t+h e) 1/e) F (𝓝 0) := by
    have lim := (et.mul ratio).mul (P.lat_cont.tendsto.comp ht)
    simp only [zero_mul] at lim
    apply lim.congr'
    filter_upwards [ht.eventually P.germ,self_mem_nhdsWithin] with e he ep
    rw [he.1]
    have e0 : e≠0 := (show 0<e from ep).ne'
    simp only [Function.comp_apply, id_eq]
    field_simp <;> ring
  have height : Tendsto (fun e => K.curve (t+h e) 2/e^2) F (𝓝 (-C 0 0/C 0 2)) := by
    have value : (-C 0 0/d)*P.vertical 0 = -C 0 0/C 0 2 := by
      dsimp [d]
      field_simp [vertical,P.exits] <;> ring
    have lim := ratio.mul (P.vert_cont.tendsto.comp ht)
    rw [value] at lim
    apply lim.congr'
    filter_upwards [ht.eventually P.germ] with e he
    rw [he.2]
    simp only [Function.comp_apply, id_eq]
    ring
  exact ⟨h,ht,ratio,⟨xlim,transverse,height⟩,hit⟩

end
end Trefoil.Cone
