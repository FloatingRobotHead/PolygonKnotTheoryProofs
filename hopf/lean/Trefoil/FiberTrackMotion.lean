import TrexagonCompat
import Trefoil.Tube

namespace Trefoil.Cap
open Set Metric
open scoped Topology
noncomputable section

theorem fiber_tracks_relative_along (p : Space →L[ℝ] ℝ) (D : C(ℝ,Space))
    (horizontal : ∀ h, p (D h)=0) {M : ℝ} (bounded : ∀ h, ‖D h‖≤M)
    {S R : Set Space} (compact : IsCompact S) (closed : IsClosed R) (clear : Disjoint S R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈R ∨ D (p x)=0 → H t x=x) ∧
      (∀ t x, ∃ c : ℝ, H t x=x+c • D (p x)) ∧ ∀ x,
        (∀ u∈Icc (0:ℝ) 1, x+u • D (p x)∈S) → ∀ t : Time, H t x=x+t.val • D (p x) := by
  classical
  obtain ⟨d,dp,gap⟩ := Metric.exists_pos_forall_lt_edist compact closed clear
  let δ : ℝ := d
  have pos : 0<δ := dp
  let w (x : Space) := if R.Nonempty then min δ (infDist x R) else δ
  have lip : LipschitzWith 1 w := by
    by_cases h : R.Nonempty
    · simpa [w,h,min_comm] using! (lipschitz_infDist_pt R).min_const δ
    · simpa [w,h] using! (LipschitzWith.const' (K:=1) δ : LipschitzWith 1 (fun _ : Space => δ))
  have onR (x) (hx : x∈R) : w x=0 := by
    simp [w,show R.Nonempty from ⟨x,hx⟩,infDist_zero_of_mem hx,pos.le]
  have onS (x) (hx : x∈S) : w x=δ := by
    by_cases h : R.Nonempty
    · apply (if_pos h).trans
      apply min_eq_left
      apply (le_infDist h).mpr
      intro y hy
      have e := gap x hx y hy
      rw [edist_nndist,ENNReal.coe_lt_coe] at e
      exact (show (d:ℝ)<dist x y from e).le
    · simp [w,h]
  obtain ⟨N,large⟩ := exists_nat_gt (max 0 (2*M/δ))
  have npos : 0<(N:ℝ) := (le_max_left ..).trans_lt large
  have step : 2*M<δ*N := by
    have h := (div_lt_iff₀ pos).mp ((le_max_right ..).trans_lt large)
    linarith
  let scale := (δ*(N:ℝ))⁻¹
  let V : C(ℝ,Space) := ⟨fun h => scale • D h,by fun_prop⟩
  have denom : 0<δ*(N:ℝ) := mul_pos pos npos
  have small h : ‖V h‖≤1/2 := by
    change ‖scale • D h‖≤1/2
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr denom).le,inv_mul_eq_div,div_le_iff₀ denom]
    linarith [bounded h]
  obtain ⟨J,cj,ij,action⟩ := fiber_shift_motion p V (fun h => by simp [V,horizontal]) small w lip
  let stages : ℕ → Time → Space ≃ₜ Space := Nat.rec (fun _ => Homeomorph.refl Space)
    (fun _ prev t => (prev t).trans (J t))
  have continuousStages (n : ℕ) :
      Continuous (fun z : Time × Space => stages n z.1 z.2) ∧
      Continuous (fun z : Time × Space => (stages n z.1).symm z.2) := by
    induction n with
    | zero => exact ⟨continuous_snd,continuous_snd⟩
    | succ n ih => exact ⟨cj.comp (continuous_fst.prodMk ih.1),ih.2.comp (continuous_fst.prodMk ij)⟩
  have fixed (t) (x : Space) (same : J t x=x) (n : ℕ) : stages n t x=x := by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg (J t) ih).trans same
  refine ⟨stages N,(continuousStages N).1,(continuousStages N).2,
    fun x => fixed 0 x (by simp [action]) N,?_,?_,?_⟩
  · intro t x hx
    apply fixed
    rcases hx with hit|still
    · simp [action,onR x hit]
    · simp [action,V,still]
  · intro t x
    have along (n : ℕ) : ∃ c : ℝ, stages n t x=x+c • D (p x) := by
      induction n with
      | zero => exact ⟨0,by simp [stages]⟩
      | succ n ih =>
        obtain ⟨c,atPrev⟩ := ih
        let y := stages n t x
        have height : p y=p x := by simp [y,atPrev,horizontal]
        refine ⟨c+t.val*w y*scale,?_⟩
        change J t y=_
        rw [action,height]
        change y+(t.val*w y) • (scale • D (p x))=_
        rw [show y=x+c • D (p x) from atPrev,smul_smul,add_assoc,←add_smul]
    exact along N
  · intro x track t
    have arrive (n : ℕ) (hn : n≤N) :
        stages n t x=x+(t.val*(n:ℝ)/(N:ℝ)) • D (p x) := by
      induction n with
      | zero => simp [stages]
      | succ n ih =>
        let q := t.val*(n:ℝ)/(N:ℝ)
        have frac : q∈Icc (0:ℝ) 1 := by
          refine ⟨div_nonneg (mul_nonneg t.property.1 (Nat.cast_nonneg _)) npos.le,?_⟩
          apply (div_le_one npos).mpr
          exact (mul_le_of_le_one_left (Nat.cast_nonneg _) t.property.2).trans
            (by exact_mod_cast Nat.le_of_succ_le hn)
        have sameHeight : p (x+q • D (p x))=p x := by simp [horizontal]
        change J t (stages n t x)=_
        rw [ih (Nat.le_of_succ_le hn),action,onS _ (track q frac),sameHeight]
        change (x+q • D (p x))+(t.val*δ) • (scale • D (p x))=_
        rw [smul_smul,add_assoc,←add_smul]
        congr 2
        dsimp [q,scale]
        push_cast
        field_simp
        <;> ring
    simpa only [mul_div_cancel_right₀ _ npos.ne'] using! arrive N le_rfl

theorem fiber_tracks_relative (p : Space →L[ℝ] ℝ) (D : C(ℝ,Space))
    (horizontal : ∀ h, p (D h)=0) {M : ℝ} (bounded : ∀ h, ‖D h‖≤M)
    {S R : Set Space} (compact : IsCompact S) (closed : IsClosed R) (clear : Disjoint S R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈R ∨ D (p x)=0 → H t x=x) ∧ ∀ x,
        (∀ u∈Icc (0:ℝ) 1, x+u • D (p x)∈S) → ∀ t : Time, H t x=x+t.val • D (p x) := by
  obtain ⟨H,cf,ci,z,fix,_,act⟩ := fiber_tracks_relative_along p D horizontal bounded compact closed clear
  exact ⟨H,cf,ci,z,fix,act⟩

end
end Trefoil.Cap
