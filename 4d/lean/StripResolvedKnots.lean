import StripResolutionTransport
import PullCornerHeights
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Topology
open scoped ContDiff
noncomputable section

variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

theorem clock_eq_zero_iff {r t : ℝ} (hr : r∈Ico 0 1) (ht : t∈Ico 0 1) :
    clock r t=0 ↔ t=r := by
  constructor
  · intro h
    unfold clock Int.fract at h
    have low : (-1:ℝ)<(⌊t-r+1/2⌋:ℝ) := by linarith [hr.2,ht.1]
    have high : (⌊t-r+1/2⌋:ℝ)<1 := by linarith [hr.1,ht.2]
    have lo : (-1:ℤ)<⌊t-r+1/2⌋ := by exact_mod_cast low
    have hi : ⌊t-r+1/2⌋<(1:ℤ) := by exact_mod_cast high
    have zero : ⌊t-r+1/2⌋=0 := by omega
    rw [zero,Int.cast_zero] at h
    linarith
  · rintro rfl
    simpa using clock_near (r:=t) (u:=0) (by norm_num) (by norm_num)

/-- A circular parameter collar excludes all the other named visits, even across the seam. -/
theorem isolating_radius : ∃ ε>0, ε≤1/2 ∧ ε≤B.width ∧
    ∀ j, j≠(E.i,!E.e) → ε≤|clock E.remote (S.visit j)| := by
  classical
  have fin (s : Finset (Fin n × Bool)) : ∃ a>0, ∀ j∈s, j≠(E.i,!E.e) → a≤|clock E.remote (S.visit j)| := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert v s _ ih =>
      obtain ⟨a,ha,rest⟩ := ih
      by_cases vr : v=(E.i,!E.e)
      · exact ⟨a,ha, fun j hj ne => rest j (Finset.mem_of_mem_insert_of_ne hj (vr ▸ ne)) ne⟩
      · have pos : 0 < |clock E.remote (S.visit v)| :=
          abs_pos.mpr (fun h => vr (S.distinct ((clock_eq_zero_iff (S.inPeriod _) (S.inPeriod _)).mp h)))
        refine ⟨min a _,lt_min ha pos,fun j hj ne => ?_⟩
        obtain rfl|h := Finset.mem_insert.mp hj
        · exact min_le_right .. 
        · exact (min_le_left ..).trans (rest j h ne)
  obtain ⟨a,ha,rest⟩ := fin Finset.univ
  exact ⟨min (min (1/2) B.width) a,lt_min (lt_min (by norm_num) B.positive) ha,
    (min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..),
    fun j ne => (min_le_right ..).trans (rest j (Finset.mem_univ j) ne)⟩

private def saturate (x : ℝ) := 2*x/(1+x^2)
private theorem sat_smooth : ContDiff ℝ ∞ saturate :=
  ContDiff.div (by fun_prop) (by fun_prop) (fun x => by positivity)
private theorem sat_bounds (x : ℝ) : |saturate x|≤1 := by
  have den : 0<1+x^2 := by positivity
  exact abs_le.mpr ⟨(le_div_iff₀ den).mpr (by nlinarith [sq_nonneg (x+1)]),
    (div_le_iff₀ den).mpr (by nlinarith [sq_nonneg (x-1)])⟩

def level (e b : Bool) : ℝ := if (!e)=b then -3 else 3

/-- The same isotopy acts on every corner having the chosen pivot bit. The
stationary branch stays in the band [-1,1] away from the collar, and the
moving branch stays at an explicit level of absolute value 3. -/
theorem resolved_motion {ε ρ : ℝ} (hρ : 0<ρ) (hρε : ρ<ε) (eh : ε≤1/2) (ew : ε≤B.width)
    (sep : ∀ j, j≠(E.i,!E.e) → ε≤|clock E.remote (S.visit j)|) (b : Bool) :
    ∃ H : AmbientIsotopy PullSpace, ∀ (σ : Cube n), σ E.i=b →
      ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Function.Periodic h 1 ∧ PullValue.fits S σ h ∧
        (∀ t, |clock E.remote t|≤ρ → h t=level E.e b) ∧
        (∀ t, ε≤|clock E.remote t| → |h t|≤1) ∧
        (∀ j, j≠(E.i,!E.e) → h (S.visit j)=OneHole.PeriodicShadow.values σ j) ∧
        (∀ t, H.homeomorph 1 (liftAt S.curve h t)=liftAt (pulled B L ρ) h t) ∧
        AmbientRelated (closedSource 1 0 (S.lift σ)) (closedSource 1 0 (liftAt (pulled B L ρ) h)) := by
  obtain ⟨β,H,act⟩ := transport_profiles B L (z:=level E.e b) hρ hρε eh ew
  refine ⟨H,fun σ pivot => ?_⟩
  let k := OneHole.periodicVisitHeight S.visit (OneHole.PeriodicShadow.values σ)
  let g := fun t => saturate (k t)
  let z := level E.e b
  let h := fun t => β.f t*z+(1-β.f t)*g t
  have smooth : ContDiff ℝ ∞ h :=
    (β.smooth.mul contDiff_const).add ((contDiff_const.sub β.smooth).mul
      (sat_smooth.comp (OneHole.periodicVisitHeight_smooth _ _)))
  have gp : Function.Periodic g 1 :=
    fun t => congrArg saturate (OneHole.periodicVisitHeight_periodic _ _ t)
  have period : Function.Periodic h 1 := fun t => by simp only [h,β.periodic t,gp t]
  have bound (t) : |g t|≤1 := sat_bounds _
  have gvisit (j) : g (S.visit j)=OneHole.PeriodicShadow.values σ j := by
    dsimp [g,k]
    rw [OneHole.periodicVisitHeight_at _ _ S.inPeriod S.distinct]
    unfold OneHole.PeriodicShadow.values
    split <;> norm_num [saturate]
  have inner (t) (hc : |clock E.remote t|≤ρ) : h t=z := by simp [h,β.inner t hc]
  have outer (t) (hc : ε≤|clock E.remote t|) : h t=g t := by simp [h,β.outer t hc]
  have visits (j) (ne : j≠(E.i,!E.e)) : h (S.visit j)=OneHole.PeriodicShadow.values σ j :=
    (outer _ (sep j ne)).trans (gvisit _)
  have centre : h E.remote=z := inner _ (by rw [(clock_eq_zero_iff (S.inPeriod _) (S.inPeriod _)).mpr rfl,abs_zero]; exact hρ.le)
  have sign (j : Fin n × Bool) :
      (j.2=σ j.1 → h (S.visit j)<0) ∧ (j.2≠σ j.1 → 0<h (S.visit j)) := by
    by_cases eq : j=(E.i,!E.e)
    · subst j
      rw [show S.visit (E.i,!E.e)=E.remote from rfl,centre]
      dsimp only [Prod.snd,Prod.fst]
      rw [pivot]
      constructor <;> intro e <;> norm_num [z,level,e]
    · rw [visits j eq]
      constructor <;> intro e <;> norm_num [OneHole.PeriodicShadow.values,e]
  have fits : PullValue.fits S σ h := by
    intro j
    cases q : σ j
    · simp only [Bool.false_eq_true,ite_false]
      exact lt_trans ((sign (j,false)).1 q.symm) ((sign (j,true)).2 (by simp [q]))
    · simp only [ite_true]
      exact lt_trans ((sign (j,true)).1 q.symm) ((sign (j,false)).2 (by simp [q]))
  have far (t : ℝ) : 1 < |g t-z| := by
    rcases abs_le.mp (bound t) with ⟨lo,hi⟩
    unfold z level
    split
    · exact (le_abs_self _).trans_lt' (by linarith)
    · exact (neg_le_abs _).trans_lt' (by linarith)
  have action := act g (fun t _ => far t)
  refine ⟨h,smooth,period,fits,inner,fun t hc => outer t hc ▸ bound t,visits,action,?_⟩
  exact ambientRelated_trans (ambientRelated_symm (PullValue.canonical_height S σ h smooth.continuous period fits))
    ⟨H,fun x => action (AddCircle.equivIco (1:ℝ) 0 x).val⟩

end
end KnotRemanence.Oriented.EdgeStrip.Selected
