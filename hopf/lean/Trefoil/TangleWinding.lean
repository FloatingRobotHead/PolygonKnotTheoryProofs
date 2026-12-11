import TrexagonCompat
import Trefoil.TangleMotion
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Trefoil.Tangle
open Set Metric

theorem lift_normal_motion (f : C(Time × Time,ℂ)) (nz : ∀ v, f v ≠ 0) :
    ∃ L : C(Time × Time,ℂ), (∀ v, Complex.exp (L v) * f (0,v.2) = f v) ∧
      (∀ z, L (0,z) = 0) ∧
      (∀ z, (∀ t, f (t,z) = f (0,z)) → ∀ t, L (t,z) = 0) := by
  obtain ⟨v₀,_,best⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (univ : Set (Time × Time)).Nonempty) f.continuous.norm.continuousOn
  obtain ⟨δ,hδ,close⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ‖f v₀‖ (norm_pos_iff.mpr (nz v₀))
  obtain ⟨n,time,ct,st,zt,en,step⟩ := time_subdivision (half_pos hδ)
  let F (j : ℕ) : C(Time × Time,ℂ) := f.comp
    ⟨fun v => (time j v.1,v.2), ((ct j).comp continuous_fst).prodMk continuous_snd⟩
  have fnz (j v) : F j v ≠ 0 := nz _
  let ratio (j : ℕ) (v : Time × Time) := F (j+1) v / F j v
  have slit (j v) : ratio j v ∈ Complex.slitPlane := by
    have near : dist (time (j+1) v.1,v.2) (time j v.1,v.2) < δ := by
      rw [Prod.dist_eq,max_lt_iff,dist_self]
      exact ⟨(step j v.1).trans_lt (half_lt_self hδ),hδ⟩
    apply Complex.ball_one_subset_slitPlane
    have E : ratio j v - 1 = (F (j+1) v - F j v)/F j v := by
      rw [sub_div,div_self (fnz _ _)]
    rw [mem_ball,dist_eq_norm,E,norm_div,div_lt_one (norm_pos_iff.mpr (fnz _ _))]
    simpa only [dist_eq_norm] using! (show dist (F (j+1) v) (F j v) < ‖f v₀‖ from close near).trans_le (best (mem_univ (time j v.1,v.2)))
  let logStep (j : ℕ) : C(Time × Time,ℂ) :=
    ⟨fun v => Complex.log (ratio j v),
      (((F (j+1)).continuous.div (F j).continuous (fnz j)).clog (slit j))⟩
  let L (j : ℕ) := ∑ i ∈ Finset.range j, logStep i
  have expL (j v) : Complex.exp (L j v) * F 0 v = F j v := by
    induction j with
    | zero => simp [L]
    | succ j ih =>
      have add : L (j+1) v = L j v + Complex.log (ratio j v) := by simp [L,Finset.sum_range_succ,logStep]
      rw [add,Complex.exp_add,Complex.exp_log (div_ne_zero (fnz _ _) (fnz _ _)),mul_right_comm,ih]
      exact mul_div_cancel₀ _ (fnz _ _)
  have vanishes (v : Time × Time) (constant : ∀ j, F j v = F 0 v) : L n v = 0 := by
    have h (i) : logStep i v = 0 := by simp [logStep,ratio,constant (i+1),constant i,fnz]
    simpa only [L,ContinuousMap.sum_apply] using! Finset.sum_eq_zero (s := Finset.range n) (fun i _ => h i)
  refine ⟨L n,fun v => by simpa [F,st,en] using! expL n v,?_,?_⟩
  · exact fun z => vanishes (0,z) (fun j => by simp [F,zt])
  · intro z fixed t
    exact vanishes (t,z) (fun j => (fixed _).trans (fixed _).symm)

def Relative (p q P Q : C(Time,ℂ)) (ends : Set Time) : Prop :=
  ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
    (∀ v, (H v).1 = v.1) ∧ (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
    (∀ z, H ((1,z),p z) = ((1,z),P z) ∧ H ((1,z),q z) = ((1,z),Q z)) ∧
    (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
    (∀ z ∈ ends, ∀ t x, H ((t,z),x) = ((t,z),x))

theorem relative_iff_log (p q P Q : C(Time,ℂ)) (ends : Set Time)
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖) < 1)
    (disj : ∀ z, q z ≠ p z) (onEnds : ∀ z ∈ ends, p z = P z ∧ q z = Q z) :
    Relative p q P Q ends ↔ ∃ L : C(Time,ℂ),
      (∀ z, Complex.exp (L z) * (q z-p z) = Q z-P z) ∧ ∀ z ∈ ends, L z = 0 := by
  constructor
  · rintro ⟨H,level,start,mark,_,faces⟩
    let track (k : C(Time,ℂ)) : C(Time × Time,ℂ) :=
      ⟨fun v => (H (v,k v.2)).2,continuous_snd.comp (H.continuous.comp
        (continuous_id.prodMk (k.continuous.comp continuous_snd)))⟩
    let f := track q - track p
    have nz (v) : f v ≠ 0 := by
      intro h
      have eq : H (v,q v.2) = H (v,p v.2) :=
        Prod.ext ((level (v,q v.2)).trans (level (v,p v.2)).symm) (sub_eq_zero.mp h)
      exact disj _ (congrArg Prod.snd (H.injective eq))
    obtain ⟨L,he,_,fixed⟩ := lift_normal_motion f nz
    refine ⟨L.comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩,?_,?_⟩
    · intro z
      simpa [f,track,start,(mark z).1,(mark z).2] using! he (1,z)
    · intro z hz
      exact fixed z (fun _ => by simp [f,track,faces z hz]) 1
  · rintro ⟨L,expL,zeroL⟩
    let bound (z : Time) := max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖)
    have cb : Continuous bound := by dsimp [bound]; fun_prop
    obtain ⟨z₀,_,best⟩ := isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (univ : Set Time).Nonempty) cb.continuousOn
    let R := (bound z₀+1)/2
    have Rlt : R < 1 := by dsimp [R]; linarith [inside z₀]
    have Rpos : 0 < R := by
      have h : 0 ≤ bound z₀ := (norm_nonneg _).trans ((le_max_left ..).trans (le_max_left ..))
      dsimp [R]; linarith
    have bounded (z) : bound z ≤ R := by
      have h : bound z ≤ bound z₀ := best (mem_univ z)
      dsimp [R]; linarith [inside z₀]
    let a (v : Time × Time) := (1-(v.1:ℂ))*p v.2+(v.1:ℂ)*P v.2
    let b (v : Time × Time) := a v + Complex.exp ((v.1:ℂ)*L v.2)*(q v.2-p v.2)
    let M (v) := max R (max ‖a v‖ ‖b v‖)
    let scale (v) := R / M v
    have mpos v : 0 < M v := Rpos.trans_le (le_max_left ..)
    have spos v : 0 < scale v := div_pos Rpos (mpos v)
    have ca : Continuous a := by dsimp [a]; fun_prop
    have cb' : Continuous b := by dsimp [b]; fun_prop
    have cs : Continuous scale := by dsimp [scale,M]; fun_prop (disch := exact fun v => (mpos v).ne')
    let A : C(Time × Time,ℂ) := ⟨fun v => scale v • a v,cs.smul ca⟩
    let B : C(Time × Time,ℂ) := ⟨fun v => scale v • b v,cs.smul cb'⟩
    have clear v : ‖A v‖ < 1 ∧ ‖B v‖ < 1 := by
      have bound' (w : ℂ) (hw : ‖w‖ ≤ M v) : ‖scale v • w‖ < 1 := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (spos v)]
        exact (mul_le_mul_of_nonneg_left hw (spos v).le).trans_lt
          (by simpa [scale,(mpos v).ne'] using! Rlt)
      exact ⟨bound' _ ((le_max_left ..).trans (le_max_right ..)),
        bound' _ ((le_max_right ..).trans (le_max_right ..))⟩
    have distinct v : A v ≠ B v := by
      intro eq
      have eq' : a v = b v := (smul_right_injective ℂ (spos v).ne') eq
      exact mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.mpr (disj _))
        (add_eq_left.mp eq'.symm)
    have unscaled (v) (h : max ‖a v‖ ‖b v‖ ≤ R) : A v = a v ∧ B v = b v := by
      simp [A,B,scale,M,max_eq_left h,Rpos.ne']
    have at0 (z) : A (0,z) = p z ∧ B (0,z) = q z := by
      have e : a (0,z) = p z := by simp [a]
      have d : b (0,z) = q z := by simp [b,e]
      have g := unscaled (0,z) (by rw [e,d]; exact (le_max_left ..).trans (bounded z))
      exact ⟨g.1.trans e,g.2.trans d⟩
    have at1 (z) : A (1,z) = P z ∧ B (1,z) = Q z := by
      have e : a (1,z) = P z := by simp [a]
      have d : b (1,z) = Q z := by simp [b,e,expL]
      have g := unscaled (1,z) (by rw [e,d]; exact (le_max_right ..).trans (bounded z))
      exact ⟨g.1.trans e,g.2.trans d⟩
    obtain ⟨H,level,start,marks,rim,fixed⟩ := extend_two_strands A B clear distinct
    refine ⟨H,level,start,fun z => by simpa only [(at0 z).1,(at0 z).2,(at1 z).1,(at1 z).2] using! marks 1 z,rim,?_⟩
    intro z hz
    apply fixed
    intro t
    have e : a (t,z) = p z := by
      simp only [a,←(onEnds z hz).1]; ring
    have d : b (t,z) = q z := by simp [b,e,zeroL z hz]
    have g := unscaled (t,z) (by rw [e,d]; exact (le_max_left ..).trans (bounded z))
    exact ⟨(g.1.trans e).trans (at0 z).1.symm,(g.2.trans d).trans (at0 z).2.symm⟩

theorem based_log_unique (f g : C(Time,ℂ)) (base : f 0 = g 0)
    (eq : ∀ z, Complex.exp (f z) = Complex.exp (g z)) : f = g := by
  let D := f - g
  let S := {z | D z = 0}
  have expD (z) : Complex.exp (D z) = 1 := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (eq z)
  have cl : IsClosed S := isClosed_eq D.continuous continuous_const
  have op : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro z (hz : D z = 0)
    have near := (Complex.continuous_im.comp D.continuous).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show (D z).im ∈ Ioo (-Real.pi) Real.pi by
        simp [hz,Real.pi_pos]))
    filter_upwards [near] with w hw
    have logE := Complex.log_exp hw.1 hw.2.le
    rw [expD,Complex.log_one] at logE
    exact logE.symm
  have all := (show IsClopen S from ⟨cl,op⟩).eq_univ
    (show S.Nonempty from ⟨0,sub_eq_zero.mpr base⟩)
  exact ContinuousMap.ext (fun z => sub_eq_zero.mp (show z ∈ S from all ▸ mem_univ z))

theorem relative_twist_index (p q P Q : C(Time,ℂ))
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖) < 1)
    (initial : ∀ z, q z ≠ p z) (final : ∀ z, Q z ≠ P z)
    (ends : ∀ z ∈ ({0,1} : Set Time), p z = P z ∧ q z = Q z) :
    ∃ L : C(Time,ℂ), L 0 = 0 ∧
      (∀ z, Complex.exp (L z) * (q z-p z) = Q z-P z) ∧
      (∀ M : C(Time,ℂ), M 0 = 0 →
        (∀ z, Complex.exp (M z) * (q z-p z) = Q z-P z) → M = L) ∧
      ∃ k : ℤ, L 1 = (k:ℂ) * (2 * Real.pi * Complex.I) ∧
        (Relative p q P Q {0,1} ↔ k = 0) := by
  let d : C(Time,ℂ) := ⟨fun z => (Q z-P z)/(q z-p z), by fun_prop (disch := exact fun z => sub_ne_zero.mpr (initial z))⟩
  have nz z : d z ≠ 0 := div_ne_zero (sub_ne_zero.mpr (final z)) (sub_ne_zero.mpr (initial z))
  have de {z} (hz : z ∈ ({0,1} : Set Time)) : d z = 1 := by
    change (Q z-P z)/(q z-p z) = 1
    rw [←(ends z hz).1,←(ends z hz).2,div_self (sub_ne_zero.mpr (initial z))]
  obtain ⟨logD,expD,start,_⟩ := lift_normal_motion
    (d.comp ⟨Prod.fst,continuous_fst⟩) (fun v => nz v.1)
  let L : C(Time,ℂ) := logD.comp ⟨fun z => (z,0),continuous_id.prodMk continuous_const⟩
  have expL (z) : Complex.exp (L z) = d z := by
    have h : Complex.exp (L z) * d 0 = d z := expD (z,0)
    simpa [de (show (0:Time) ∈ ({0,1} : Set Time) by simp)] using! h
  have matchL (z) : Complex.exp (L z) * (q z-p z) = Q z-P z := by
    rw [expL]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr (initial z))
  have unique (M : C(Time,ℂ)) (base : M 0 = 0)
      (hit : ∀ z, Complex.exp (M z) * (q z-p z) = Q z-P z) : M = L :=
    based_log_unique M L (base.trans (start 0).symm) (fun z =>
      mul_right_cancel₀ (sub_ne_zero.mpr (initial z)) ((hit z).trans (matchL z).symm))
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp ((expL 1).trans (de (by simp)))
  refine ⟨L,start 0,matchL,unique,k,hk,?_⟩
  rw [relative_iff_log p q P Q _ inside initial ends]
  constructor
  · rintro ⟨M,hit,zero⟩
    have eq := unique M (zero _ (by simp)) hit
    have h := zero 1 (by simp)
    rw [eq,hk] at h
    have nonzero : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have kn := (mul_eq_zero.mp h).resolve_right nonzero
    exact_mod_cast kn
  · rintro rfl
    refine ⟨L,matchL,?_⟩
    intro z hz
    rcases hz with h|h
    · subst z; exact start 0
    · obtain rfl : z = 1 := h; simpa using! hk

theorem same_crossing_chart (p q P Q : C(Time,ℂ)) (ends : Set Time)
    (inside : ∀ z, max (max ‖p z‖ ‖q z‖) (max ‖P z‖ ‖Q z‖) < 1)
    (onEnds : ∀ z ∈ ends, p z = P z ∧ q z = Q z)
    (signs : ∀ z, (0 < (q z-p z).re ∧ 0 < (Q z-P z).re) ∨
      ((q z-p z).re < 0 ∧ (Q z-P z).re < 0) ∨
      (0 < (q z-p z).im ∧ 0 < (Q z-P z).im) ∨
      ((q z-p z).im < 0 ∧ (Q z-P z).im < 0)) : Relative p q P Q ends := by
  let mix (f g : C(Time,ℂ)) : C(Time × Time,ℂ) :=
    ⟨fun v => (1-(v.1:ℝ)) • f v.2 + (v.1:ℝ) • g v.2, by fun_prop⟩
  have bound (s : Time) {f g : ℂ} (hf : ‖f‖ < 1) (hg : ‖g‖ < 1) :
      ‖(1-(s:ℝ)) • f + (s:ℝ) • g‖ < 1 := by
    apply lt_of_le_of_lt (norm_add_le ..)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.property.2),abs_of_nonneg s.property.1]
    have F := mul_le_mul_of_nonneg_left (le_max_left ‖f‖ ‖g‖) (sub_nonneg.mpr s.property.2)
    have G := mul_le_mul_of_nonneg_left (le_max_right ‖f‖ ‖g‖) s.property.1
    linarith [max_lt hf hg]
  have good (v : Time × Time) : ‖mix p P v‖ < 1 ∧ ‖mix q Q v‖ < 1 := by
    have h := inside v.2
    simp only [max_lt_iff] at h
    exact ⟨bound v.1 h.1.1 h.2.1,bound v.1 h.1.2 h.2.2⟩
  have separate (v : Time × Time) : mix p P v ≠ mix q Q v := by
    intro eq
    have zero : (1-(v.1:ℝ)) • (q v.2-p v.2)+(v.1:ℝ) • (Q v.2-P v.2) = 0 := by
      simp only [smul_sub]
      change (1-(v.1:ℝ)) • p v.2 + (v.1:ℝ) • P v.2 =
        (1-(v.1:ℝ)) • q v.2 + (v.1:ℝ) • Q v.2 at eq
      linear_combination (norm := abel) -eq
    have pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        0 < (1-(v.1:ℝ))*a+(v.1:ℝ)*b := by
      have F := mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr v.1.property.2)
      have G := mul_le_mul_of_nonneg_left (min_le_right a b) v.1.property.1
      linarith [lt_min ha hb]
    have re := congrArg Complex.re zero
    have im := congrArg Complex.im zero
    simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,
      Complex.zero_re,Complex.zero_im] at re im
    rcases signs v.2 with h|h|h|h
    · linarith [pos h.1 h.2]
    · linarith [pos (neg_pos.mpr h.1) (neg_pos.mpr h.2)]
    · linarith [pos h.1 h.2]
    · linarith [pos (neg_pos.mpr h.1) (neg_pos.mpr h.2)]
  obtain ⟨H,lev,st,m,rim,fix⟩ := extend_two_strands _ _ good separate
  refine ⟨H,lev,st,fun z => by simpa [mix] using! m 1 z,rim,?_⟩
  intro z hz
  apply fix
  intro t
  simp [mix,←(onEnds z hz).1,←(onEnds z hz).2]
  constructor <;> ring

end Trefoil.Tangle
