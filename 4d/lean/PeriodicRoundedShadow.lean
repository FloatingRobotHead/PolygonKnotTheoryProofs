import SimultaneousPolygonRounding
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable (P : CyclicPolygon I Point3) (N : Point3) (j : Fin 3)
def shadow (a : I) (t : ℝ) : Plane := pullProjection (P.axialParam a N j t)

theorem shadow_edge (a i : I) {s : ℝ} (hs : s ∈ Icc 0 1) :
    shadow P N j a (P.edgeTime a i s) = edge P N j i s := by
  rw [edge_project]
  change pullProjection (axialLongLinear N j (P.periodicParam a _)) = _
  rw [P.periodicParam_edge a i (⟨s,hs⟩ : unitInterval),lineMap_eq_edgePoint]

theorem shadow_periodic (a : I) : Function.Periodic (shadow P N j a) 1 :=
  fun t => congrArg (fun p => pullProjection (axialLongLinear N j p)) (P.periodicParam_periodic a t)

theorem clock_next {E : Type*} (F : ℝ → E) (hf : Function.Periodic F 1) (a i : I) (s : ℝ) :
    F (P.edgeTime a (P.next i) s) = F (P.edgeTime a i (1+s)) := by
  unfold CyclicPolygon.edgeTime
  rw [P.orbitEnumeration_next]
  let k := ((P.orbitEnumeration a).symm i).val
  change F (((k.succ % Fintype.card I : ℕ) + s : ℝ) / _) = F (((k : ℝ) + (1+s))/_)
  have h : k < Fintype.card I := ((P.orbitEnumeration a).symm i).isLt
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt h) with hl | he
  · rw [Nat.mod_eq_of_lt hl,Nat.cast_succ,add_assoc]
  · rw [he,Nat.mod_self,Nat.cast_zero,zero_add]
    have hk : (k:ℝ)+1 = Fintype.card I := by exact_mod_cast he
    have eq : ((k:ℝ)+(1+s))/(Fintype.card I : ℝ) = s/(Fintype.card I : ℝ)+1 := by
      field_simp [P.card_pos_real.ne']; linarith
    rw [eq,hf]

variable {P N j} {K : Set Plane} (R : Rounding P N j K)
def Rounding.curve (a : I) (t : ℝ) := R.motion.homeomorph 1 (shadow P N j a t)

theorem Rounding.period (a : I) : Function.Periodic (R.curve a) 1 :=
  fun t => congrArg (R.motion.homeomorph 1) (shadow_periodic P N j a t)

theorem Rounding.arc_at_edge (a i : I) {s : ℝ} (hs : s ∈ Icc (-(3/4)) (3/4)) :
    R.curve a (P.edgeTime a i s) = R.arc i s := by
  by_cases hp : 0 ≤ s
  · have unit : s ∈ Icc 0 1 := ⟨hp,by linarith [hs.2]⟩
    change R.motion.homeomorph 1 _ = _
    rw [shadow_edge P N j a i unit]
    by_cases first : s ≤ 1/2
    · exact R.firstHalf i s ⟨hp,first⟩
    · rw [R.secondHalf i s ⟨(lt_of_not_ge first).le,unit.2⟩,R.unchanged,R.unchanged,
        bend_start P N j i hp,bend_end P N j i unit.2]
      · rw [abs_of_nonneg hp]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr unit.2)]; linarith [hs.2]
  · let k := P.next.symm i
    have nk : P.next k = i := P.next.apply_symm_apply i
    have eq := clock_next P (R.curve a) (R.period a) a k s
    rw [nk] at eq
    rw [eq]
    have unit : 1+s ∈ Icc 0 1 := ⟨by linarith [hs.1],by linarith⟩
    change R.motion.homeomorph 1 _ = _
    rw [shadow_edge P N j a k unit]
    by_cases second : 1/2 ≤ 1+s
    · simpa [nk] using R.secondHalf k (1+s) ⟨second,unit.2⟩
    · rw [R.firstHalf k _ ⟨unit.1,(lt_of_not_ge second).le⟩,R.unchanged,R.unchanged,
        bend_start P N j k unit.1]
      · have hb := bend_end P N j k unit.2
        simpa [nk] using hb.symm
      · rw [abs_of_nonpos (le_of_not_ge hp)]; linarith
      · rw [abs_of_nonneg unit.1]; linarith [hs.1]

/-- The differential statement includes the wrap at the base vertex and both
midpoints of the overlapping half-edge charts. -/
theorem periodic_of_edge_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : CyclicPolygon I Point3) (a : I) (F : ℝ → E) (A : I → ℝ → E)
    (perF : Function.Periodic F 1) (smooth : ∀ i, ContDiff ℝ ∞ (A i))
    (regular : ∀ i t, deriv (A i) t ≠ 0)
    (onChart : ∀ i s, s ∈ Icc (-(3/4)) (3/4) → F (P.edgeTime a i s) = A i s) :
    ContDiff ℝ ∞ F ∧ ∀ t, deriv F t ≠ 0 := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := P.card_pos_real
  have atEdge (i : I) (s : ℝ) (hs : s ∈ Ioo (-(3/4)) (3/4)) :
      ContDiffAt ℝ ∞ (F) (P.edgeTime a i s) ∧ deriv (F) (P.edgeTime a i s) ≠ 0 := by
    let c := P.edgeTime a i s
    let x (t : ℝ) := n*(t-c)+s
    have xc : x c = s := by simp [x]
    have dx : ∀ t, HasDerivAt x n t := by
      intro t
      simpa [x] using ((((hasDerivAt_id t).sub_const c).const_mul n).add_const s)
    have eq : F =ᶠ[𝓝 c] (A i ∘ x) := by
      have xc' : x c ∈ Ioo (-(3/4)) (3/4) := xc ▸ hs
      have con : Continuous x := by dsimp [x]; fun_prop
      filter_upwards [con.continuousAt (isOpen_Ioo.mem_nhds xc')] with t ht
      have tm : P.edgeTime a i (x t) = t := by
        dsimp [x,c,n,CyclicPolygon.edgeTime]
        field_simp [P.card_pos_real.ne']; ring
      have hh := onChart i _ (Ioo_subset_Icc_self ht)
      rwa [tm] at hh
    have xs : ContDiff ℝ ∞ x := by dsimp [x]; fun_prop
    refine ⟨((smooth i).comp xs).contDiffAt.congr_of_eventuallyEq eq,?_⟩
    have h := (((smooth i).differentiable (by simp) (x c)).hasDerivAt).scomp c (dx c)
    rw [eq.deriv_eq,h.deriv,xc]
    exact smul_ne_zero hn.ne' (regular i s)
  have periodicAt (t : ℝ) (m : ℤ) :
      (ContDiffAt ℝ ∞ (F) (t+(m:ℝ)) ∧ deriv (F) (t+(m:ℝ)) ≠ 0) ↔
      (ContDiffAt ℝ ∞ (F) t ∧ deriv (F) t ≠ 0) := by
    have per (m : ℤ) (t : ℝ) : F (t+(m:ℝ)) = F t := by
      simpa using (perF).zsmul m t
    have shift (u : ℝ) (l : ℤ) (h : ContDiffAt ℝ ∞ (F) (u+l) ∧
        deriv (F) (u+l) ≠ 0) : ContDiffAt ℝ ∞ (F) u ∧ deriv (F) u ≠ 0 := by
      have eq : (fun z : ℝ => F (z+l)) = F := funext (per l)
      have dx := (hasDerivAt_id u).add_const (l:ℝ)
      have h₁ := h.1.comp u (contDiffAt_id.add contDiffAt_const : ContDiffAt ℝ ∞ (fun z : ℝ => z+l) u)
      have h₂ := (h.1.differentiableAt (by simp)).hasDerivAt.scomp u dx
      change ContDiffAt ℝ ∞ (fun z => F (z+l)) u at h₁
      change HasDerivAt (fun z => F (z+l)) _ u at h₂
      rw [eq] at h₁ h₂
      exact ⟨h₁,by simpa [h₂.deriv] using h.2⟩
    refine ⟨shift t m,fun h => shift (t+m) (-m) (by simpa using h)⟩
  have every (t : ℝ) : ContDiffAt ℝ ∞ (F) t ∧ deriv (F) t ≠ 0 := by
    let u := Int.fract t
    obtain ⟨i,z,hz,he⟩ := P.exists_edgeTime a (show u ∈ Ico 0 1 from ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)
    have atU : ContDiffAt ℝ ∞ (F) u ∧ deriv (F) u ≠ 0 := by
      rw [he]
      by_cases h : (z:ℝ) ≤ 1/2
      · exact atEdge i z ⟨by linarith [z.property.1],by linarith⟩
      · have hs : (z:ℝ)-1 ∈ Ioo (-(3/4)) (3/4) := ⟨by linarith,by linarith⟩
        let tj := P.edgeTime a (P.next i) ((z:ℝ)-1)
        have hnew := atEdge (P.next i) ((z:ℝ)-1) hs
        let good (w : ℝ) : Prop := ContDiffAt ℝ ∞ (F) w ∧ deriv (F) w ≠ 0
        have gp : Function.Periodic good 1 := fun w => propext (by simpa [good] using periodicAt w 1)
        have same := clock_next P good gp a i ((z:ℝ)-1)
        have hsimp : 1+((z:ℝ)-1) = z := by ring
        rw [hsimp] at same
        exact Eq.mp same hnew
    have ht : u+(⌊t⌋:ℤ) = t := by change (t - (⌊t⌋ : ℝ)) + _ = t; abel
    exact ht ▸ (periodicAt u ⌊t⌋).mpr atU
  exact ⟨contDiff_iff_contDiffAt.mpr (fun t => (every t).1), fun t => (every t).2⟩

theorem Rounding.smooth_regular (a : I) :
    ContDiff ℝ ∞ (R.curve a) ∧ ∀ t, deriv (R.curve a) t ≠ 0 :=
  periodic_of_edge_charts P a _ _ (R.period a) R.smooth R.regular
    (fun i _ hs => R.arc_at_edge a i hs)

end
end KnotRemanence.PolygonRounding
