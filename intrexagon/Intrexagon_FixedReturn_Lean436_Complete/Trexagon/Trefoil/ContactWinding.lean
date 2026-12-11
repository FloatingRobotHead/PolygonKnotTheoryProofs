import TrexagonCompat
import Trefoil.TangleWinding

namespace Trefoil.Tangle
open Set

def boxBoundary : Set (Time × Time) :=
  {v | v.1 = 0 ∨ v.1 = 1 ∨ v.2 = 0 ∨ v.2 = 1}

private theorem path_log (f : C(Time,ℂ)) (nz : ∀ z, f z ≠ 0) :
    ∃ L : C(Time,ℂ), L 0 = 0 ∧ ∀ z, Complex.exp (L z) * f 0 = f z := by
  obtain ⟨M,expM,zero,_⟩ := lift_normal_motion
    (f.comp ⟨Prod.fst,continuous_fst⟩) (fun v => nz v.1)
  exact ⟨M.comp ⟨fun z => (z,0),continuous_id.prodMk continuous_const⟩,zero 0,
    fun z => expM (z,0)⟩

theorem box_winding_repair (f : C(Time × Time,ℂ)) (nz : ∀ v ∈ boxBoundary, f v ≠ 0) :
    ∃ (A B C : C(Time,ℂ)) (k : ℤ), A 0 = 0 ∧ B 0 = 0 ∧ C 0 = A 1 ∧
      (∀ t, Complex.exp (A t)*f (0,0) = f (t,0)) ∧
      (∀ t, Complex.exp (B t)*f (0,1) = f (t,1)) ∧
      (∀ z, Complex.exp (C z)*f (0,z) = f (1,z)) ∧
      C 1 - B 1 = (k:ℂ) * (2 * Real.pi * Complex.I) ∧
      ((∃ g : C(Time × Time,ℂ), (∀ v, g v ≠ 0) ∧ EqOn g f boxBoundary) ↔ k = 0) := by
  have bot z : f (0,z) ≠ 0 := nz _ (Or.inl rfl)
  have top z : f (1,z) ≠ 0 := nz _ (Or.inr (Or.inl rfl))
  let along (z : Time) : C(Time,ℂ) := f.comp ⟨fun t => (t,z),continuous_id.prodMk continuous_const⟩
  obtain ⟨A,A0,ea⟩ := path_log (along 0) (fun t => nz (t,0) (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨B,B0,eb⟩ := path_log (along 1) (fun t => nz (t,1) (Or.inr (Or.inr (Or.inr rfl))))
  let ratio : C(Time,ℂ) := ⟨fun z => f (1,z)/f (0,z),by fun_prop (disch := exact bot)⟩
  obtain ⟨M,M0,em⟩ := path_log ratio (fun z => div_ne_zero (top _) (bot _))
  let C := M + ContinuousMap.const Time (A 1)
  have C0 : C 0 = A 1 := by simp [C,M0]
  have ec (z) : Complex.exp (C z)*f (0,z) = f (1,z) := by
    have eA : Complex.exp (A 1) = ratio 0 := (eq_div_iff (bot 0)).mpr (ea 1)
    change Complex.exp (M z+A 1)*f (0,z) = _
    rw [Complex.exp_add,eA,em]
    exact div_mul_cancel₀ _ (bot _)
  have same : Complex.exp (C 1) = Complex.exp (B 1) :=
    mul_right_cancel₀ (bot 1) ((ec 1).trans (eb 1).symm)
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp (Complex.exp_eq_exp_iff_exp_sub_eq_one.mp same)
  refine ⟨A,B,C,k,A0,B0,C0,ea,eb,ec,hk,?_⟩
  constructor
  · rintro ⟨g,good,h⟩
    obtain ⟨L,el,l0,_⟩ := lift_normal_motion g good
    have el' (t z : Time) (mem : (t,z) ∈ boxBoundary) :
        Complex.exp (L (t,z))*f (0,z) = f (t,z) := by
      have E := el (t,z)
      simpa only [h (show (0,z) ∈ boxBoundary from Or.inl rfl),h mem] using! E
    let col (z : Time) : C(Time,ℂ) := L.comp ⟨fun t => (t,z),continuous_id.prodMk continuous_const⟩
    let row : C(Time,ℂ) := L.comp ⟨fun z => (1,z),continuous_const.prodMk continuous_id⟩
    have lA : col 0 = A := based_log_unique _ _ ((l0 0).trans A0.symm)
      (fun t => mul_right_cancel₀ (bot 0) ((el' t 0 (Or.inr (Or.inr (Or.inl rfl)))).trans (ea t).symm))
    have lB : col 1 = B := based_log_unique _ _ ((l0 1).trans B0.symm)
      (fun t => mul_right_cancel₀ (bot 1) ((el' t 1 (Or.inr (Or.inr (Or.inr rfl)))).trans (eb t).symm))
    have lC : row = C := based_log_unique _ _ ((DFunLike.congr_fun lA 1).trans C0.symm)
      (fun z => mul_right_cancel₀ (bot z) ((el' 1 z (Or.inr (Or.inl rfl))).trans (ec z).symm))
    have eq : C 1 = B 1 := (DFunLike.congr_fun lC 1).symm.trans (DFunLike.congr_fun lB 1)
    rw [eq,sub_self] at hk
    have n : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact_mod_cast (mul_eq_zero.mp hk.symm).resolve_right n
  · rintro rfl
    have C1 : C 1 = B 1 := sub_eq_zero.mp (by simpa using! hk)
    let blend (z : Time) (a b : ℂ) := (1-(z:ℂ))*a+(z:ℂ)*b
    let lift (v : Time × Time) := blend v.2 (A v.1) (B v.1) +
      (v.1:ℂ)*(C v.2-blend v.2 (A 1) (B 1))
    let g : C(Time × Time,ℂ) := ⟨fun v => Complex.exp (lift v)*f (0,v.2),by dsimp [lift,blend]; fun_prop⟩
    refine ⟨g,fun v => mul_ne_zero (Complex.exp_ne_zero _) (bot _),?_⟩
    rintro ⟨t,z⟩ (ht|ht|hz|hz)
    · change t = 0 at ht
      subst t
      change Complex.exp (lift (0,z))*f (0,z) = f (0,z)
      simp [lift,blend,A0,B0]
    · change t = 1 at ht
      subst t
      change Complex.exp (lift (1,z))*f (0,z) = f (1,z)
      convert! ec z using 2
      congr 1
      simp [lift]
    · change z = 0 at hz
      subst z
      change Complex.exp (lift (t,0))*f (0,0) = f (t,0)
      simpa [lift,blend,C0] using! ea t
    · change z = 1 at hz
      subst z
      change Complex.exp (lift (t,1))*f (0,1) = f (t,1)
      simpa [lift,blend,C1] using! eb t

theorem repaired_pair_motion (p q g : C(Time × Time,ℂ))
    (insideP : ∀ v, ‖p v‖ < 1) (insideQ : ∀ v ∈ boxBoundary, ‖q v‖ < 1)
    (good : ∀ v, g v ≠ 0) (trace : EqOn g (q-p) boxBoundary) :
    ∃ Q : C(Time × Time,ℂ), EqOn Q q boxBoundary ∧
      (∀ v, p v ≠ Q v ∧ ‖Q v‖ < 1) ∧
      ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
        (∀ v, (H v).1 = v.1) ∧ (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
        (∀ t z, H ((t,z),p (0,z)) = ((t,z),p (t,z)) ∧ H ((t,z),q (0,z)) = ((t,z),Q (t,z))) ∧
        (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
        (∀ z, (z = 0 ∨ z = 1) → (∀ t, p (t,z) = p (0,z) ∧ q (t,z) = q (0,z)) →
          ∀ t x, H ((t,z),x) = ((t,z),x)) := by
  let B := p+g
  have onB {v} (hv : v ∈ boxBoundary) : B v = q v := by
    change p v + g v = q v
    rw [trace hv]; change p v + (q v-p v) = q v; abel
  have closed : IsClosed boxBoundary :=
    (isClosed_eq continuous_fst continuous_const).union ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)))
  obtain ⟨vp,_,bestP⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (univ : Set (Time × Time)).Nonempty) p.continuous.norm.continuousOn
  obtain ⟨vq,hq,bestQ⟩ := closed.isCompact.exists_isMaxOn
    (show boxBoundary.Nonempty from ⟨(0,0),Or.inl rfl⟩) q.continuous.norm.continuousOn
  let R := (1+max ‖p vp‖ ‖q vq‖)/2
  have big : max ‖p vp‖ ‖q vq‖ < R := by dsimp [R]; linarith [max_lt (insideP vp) (insideQ vq hq)]
  have Rlt : R < 1 := by dsimp [R]; linarith [max_lt (insideP vp) (insideQ vq hq)]
  have pR v : ‖p v‖ < R := (show ‖p v‖ ≤ ‖p vp‖ from bestP (mem_univ _)).trans_lt ((le_max_left ..).trans_lt big)
  let room (v : Time × Time) := R-‖p v‖
  let extra (v : Time × Time) := max (‖B v‖-R) 0
  let scale (v : Time × Time) := room v / (room v+extra v)
  have rp v : 0 < room v := sub_pos.mpr (pR v)
  have ep v : 0 ≤ extra v := le_max_right ..
  have dp v : 0 < room v + extra v := add_pos_of_pos_of_nonneg (rp v) (ep v)
  have sp v : 0 < scale v := div_pos (rp v) (dp v)
  have sl v : scale v ≤ 1 := (div_le_one (dp v)).mpr (le_add_of_nonneg_right (ep v))
  have cs : Continuous scale := by dsimp [scale,room,extra]; fun_prop (disch := exact fun v => (dp v).ne')
  let Q : C(Time × Time,ℂ) := ⟨fun v => (1-scale v) • p v + scale v • B v,
    (continuous_const.sub cs).smul p.continuous |>.add (cs.smul B.continuous)⟩
  have fix : EqOn Q q boxBoundary := by
    intro v hv
    have small : ‖q v‖ ≤ R := (show ‖q v‖ ≤ ‖q vq‖ from bestQ hv).trans ((le_max_right ..).trans big.le)
    have e : extra v = 0 := by simp [extra,onB hv,max_eq_right (sub_nonpos.mpr small)]
    have sc : scale v = 1 := by simp [scale,e,(rp v).ne']
    simp [Q,sc,onB hv]
  have clear v : ‖Q v‖ < 1 := by
    apply lt_of_le_of_lt (norm_add_le ..)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (sl v)),abs_of_pos (sp v)]
    have e : scale v*(room v+extra v)=room v := div_mul_cancel₀ _ (dp v).ne'
    have bound : ‖B v‖ ≤ R+extra v := by have h := le_max_left (‖B v‖-R) 0; dsimp [extra]; linarith
    have h := mul_le_mul_of_nonneg_left bound (sp v).le
    dsimp only [room] at e
    linarith only [h,Rlt,e]
  have disj v : p v ≠ Q v := by
    intro eq
    change p v = (1-scale v) • p v + scale v • (p v+g v) at eq
    rw [smul_add,←add_assoc,←add_smul,sub_add_cancel,one_smul] at eq
    exact good v ((smul_eq_zero.mp (add_eq_left.mp eq.symm)).resolve_left (sp v).ne')
  obtain ⟨H,lev,st,moves,rim,face⟩ := extend_two_strands p Q (fun v => ⟨insideP v,clear v⟩) disj
  have bottom (z : Time) : (0,z) ∈ boxBoundary := Or.inl rfl
  refine ⟨Q,fix,fun v => ⟨disj v,clear v⟩,H,lev,st,fun t z => ?_,rim,?_⟩
  · simpa only [fix (bottom z)] using! moves t z
  · intro z hz constant
    apply face
    intro t
    rw [fix (show (t,z) ∈ boxBoundary from Or.inr (Or.inr hz)),fix (bottom z)]
    exact constant t

theorem covers_small_targets (f : C(Time × Time,ℂ)) (nz : ∀ v ∈ boxBoundary, f v ≠ 0)
    (obstruction : ¬ ∃ g : C(Time × Time,ℂ), (∀ v, g v ≠ 0) ∧ EqOn g f boxBoundary) :
    ∃ δ > 0, ∀ y : ℂ, ‖y‖ < δ → ∃ v ∉ boxBoundary, f v = y := by
  have closed : IsClosed boxBoundary :=
    (isClosed_eq continuous_fst continuous_const).union ((isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_snd continuous_const)))
  obtain ⟨v₀,hv,best⟩ := closed.isCompact.exists_isMinOn
    (show boxBoundary.Nonempty from ⟨(0,0),Or.inl rfl⟩) f.continuous.norm.continuousOn
  let δ := ‖f v₀‖/2
  have pos : 0 < δ := half_pos (norm_pos_iff.mpr (nz _ hv))
  refine ⟨δ,pos,?_⟩
  intro y hy
  by_contra missing
  let w (v : Time × Time) := max 0 (min 1 ((2*δ-‖f v‖)/δ))
  have cw : Continuous w := by dsimp [w]; fun_prop
  let g : C(Time × Time,ℂ) := ⟨fun v => f v-w v • y,f.continuous.sub (cw.smul continuous_const)⟩
  have bound v : w v ≤ 1 := max_le zero_le_one (min_le_left ..)
  have boundary {v} (h : v ∈ boxBoundary) : w v = 0 := by
    have b : ‖f v₀‖ ≤ ‖f v‖ := best h
    have numerator : 2*δ-‖f v‖ ≤ 0 := by dsimp [δ]; linarith
    exact max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg numerator pos.le))
  apply obstruction
  refine ⟨g,?_,fun v hv => by simp [g,boundary hv]⟩
  intro v h
  have eq : f v = w v • y := sub_eq_zero.mp h
  have small : ‖f v‖ < δ := by
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
    exact (mul_le_of_le_one_left (norm_nonneg y) (bound v)).trans_lt hy
  have one : w v = 1 := by
    have h : 1 ≤ (2*δ-‖f v‖)/δ := (one_le_div pos).mpr (by linarith)
    simp [w,min_eq_left h]
  have off : v ∉ boxBoundary := fun on => one_ne_zero ((one.symm).trans (boundary on))
  exact missing ⟨v,off,by simpa [one] using! eq⟩

end Trefoil.Tangle
