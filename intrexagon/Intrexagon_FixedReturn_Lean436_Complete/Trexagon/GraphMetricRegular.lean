import TrexagonCompat
import GraphDisplacementGlue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Trefoil.GraphMetric
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem local_lower_lipschitz_of_injective_strict_derivative
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {a : E}
    (der : HasStrictFDerivAt f L a) (inj : Function.Injective L) :
    ∃ C : ℝ, 0 < C ∧ ∃ U : Set E, U ∈ 𝓝 a ∧
      ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ C * dist (f x) (f y) := by
  obtain ⟨K,kp,lower⟩ := L.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr inj)
  let c : ℝ≥0 := (2*K)⁻¹
  have cp : 0 < c := by dsimp [c]; positivity
  obtain ⟨U,un,approx⟩ := der.approximates_deriv_on_nhds (Or.inr cp)
  have kpos : (0:ℝ) < K := kp
  have kc : (K:ℝ)*(c:ℝ)=1/2 := by
    dsimp [c]
    field_simp <;> ring
  refine ⟨2*K,by positivity,U,un,?_⟩
  intro x hx y hy
  have base : ‖x-y‖ ≤ (K:ℝ)*‖L (x-y)‖ := by
    simpa only [dist_eq_norm,map_sub] using! lower.le_mul_dist x y
  have err := approx x hx y hy
  have tri : ‖L (x-y)‖ ≤ ‖f x-f y‖ + ‖f x-f y-L (x-y)‖ := by
    calc
      ‖L (x-y)‖ = ‖(f x-f y)-(f x-f y-L (x-y))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have step := base.trans (mul_le_mul_of_nonneg_left tri kpos.le)
  have bounded := mul_le_mul_of_nonneg_left err kpos.le
  rw [←mul_assoc,kc] at bounded
  rw [dist_eq_norm,dist_eq_norm]
  nlinarith

theorem exists_uniform_bound_of_local
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : ℝ → X → Prop)
    (mono : ∀ C D : ℝ, C ≤ D → ∀ x, P C x → P D x)
    (near : ∀ x : X, ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, P C y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, P C x := by
  classical
  choose C pos near using near
  obtain ⟨S,cover⟩ := CompactSpace.elim_nhds_subcover
    (fun x => {y | P (C x) y}) near
  let D := (∑ x ∈ S, C x) + 1
  have sum_nonneg : 0 ≤ ∑ x ∈ S, C x :=
    Finset.sum_nonneg (fun x hx => (pos x).le)
  refine ⟨D,by dsimp [D]; linarith,?_⟩
  intro x
  have belongs : x ∈ ⋃ y ∈ S, {z | P (C y) z} := by rw [cover]; trivial
  obtain ⟨y,hy,hp⟩ := mem_iUnion₂.mp belongs
  have le_sum : C y ≤ ∑ z ∈ S, C z :=
    Finset.single_le_sum (fun z hz => (pos z).le) hy
  exact mono (C y) D (by dsimp [D]; linarith) x hp

def PairBound {ι : Type*} (f : ι → Time → Space) (C : ℝ)
    (i j : ι) (p : Time × Time) : Prop :=
  (i=j ∧ |(p.1:ℝ)-p.2| ≤ C*dist (f i p.1) (f j p.2)) ∨
  (∃ u v : Time, f i u=f j v ∧
    |(p.1:ℝ)-u|+|(p.2:ℝ)-v| ≤ C*dist (f i p.1) (f j p.2)) ∨
  1 ≤ C*dist (f i p.1) (f j p.2)

theorem PairBound.mono {ι : Type*} {f : ι → Time → Space}
    {C D : ℝ} (le : C ≤ D) {i j : ι} {p : Time × Time}
    (h : PairBound f C i j p) : PairBound f D i j p := by
  have m := mul_le_mul_of_nonneg_right le
    (dist_nonneg (x:=f i p.1) (y:=f j p.2))
  rcases h with ⟨eq,bound⟩ | ⟨u,v,eq,bound⟩ | bound
  · exact Or.inl ⟨eq,bound.trans m⟩
  · exact Or.inr (Or.inl ⟨u,v,eq,bound.trans m⟩)
  · exact Or.inr (Or.inr (bound.trans m))

theorem edgeMetric_of_local_pair_bounds {ι : Type*} [Finite ι]
    (f : ι → Time → Space)
    (near : ∀ i j (p : Time × Time), ∃ C : ℝ, 0 < C ∧
      ∀ᶠ q in 𝓝 p, PairBound f C i j q) : EdgeMetric f := by
  classical
  have uniform (i j : ι) : ∃ C : ℝ, 0 < C ∧ ∀ p, PairBound f C i j p :=
    exists_uniform_bound_of_local (fun C p => PairBound f C i j p)
      (fun C D le p h => h.mono le) (near i j)
  choose C pos bound using uniform
  obtain ⟨D,upper⟩ := (finite_range (fun p : ι × ι => C p.1 p.2)).bddAbove
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro i j s t
  exact (bound i j (s,t)).mono
    ((upper (mem_range_self (i,j))).trans (le_max_right _ _))

theorem edgeMetric_of_regular_transverse {ι : Type*} [Finite ι]
    (f : ι → ℝ → Space) (v : ι → Time → Space)
    (der : ∀ i (s : Time), HasStrictDerivAt (f i) (v i s) (s:ℝ))
    (regular : ∀ i s, v i s ≠ 0)
    (embedded : ∀ i, Function.Injective (fun s : Time => f i s))
    (transverse : ∀ i j, i ≠ j → ∀ s t : Time, f i s = f j t →
      ∀ u w : ℝ, u • v i s - w • v j t = 0 → u=0 ∧ w=0) :
    EdgeMetric (fun i (s : Time) => f i s) := by
  classical
  have cont (i : ι) : Continuous (fun s : Time => f i s) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (HasDerivAt.continuousAt (der i s).hasDerivAt).comp continuous_subtype_val.continuousAt
  apply edgeMetric_of_local_pair_bounds
  intro i j p
  rcases p with ⟨s,t⟩
  by_cases eq : f i s = f j t
  · by_cases ij : i=j
    · subst j
      have st : s=t := embedded i eq
      subst t
      let L : ℝ →L[ℝ] Space := (1 : ℝ →L[ℝ] ℝ).smulRight (v i s)
      have inj : Function.Injective L := by
        apply (injective_iff_map_eq_zero _).mpr
        intro x hx
        change x • v i s=0 at hx
        exact (smul_eq_zero.mp hx).resolve_right (regular i s)
      obtain ⟨C,cp,U,un,bound⟩ :=
        local_lower_lipschitz_of_injective_strict_derivative
          (show HasStrictFDerivAt (f i) L (s:ℝ) from der i s) inj
      refine ⟨C,cp,?_⟩
      have first : ∀ᶠ q : Time × Time in 𝓝 (s,s), (q.1:ℝ)∈U :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually un
      have second : ∀ᶠ q : Time × Time in 𝓝 (s,s), (q.2:ℝ)∈U :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually un
      filter_upwards [first,second] with q hq1 hq2
      exact Or.inl ⟨rfl,by simpa only [Real.dist_eq] using! bound _ hq1 _ hq2⟩
    · let fstL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
      let sndL : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
      let L : (ℝ × ℝ) →L[ℝ] Space := fstL.smulRight (v i s) - sndL.smulRight (v j t)
      let G (q : ℝ × ℝ) : Space := f i q.1-f j q.2
      have dg : HasStrictFDerivAt G L ((s:ℝ),(t:ℝ)) := by
        convert! ((der i s).hasStrictFDerivAt.comp ((s:ℝ),(t:ℝ)) fstL.hasStrictFDerivAt).sub
          ((der j t).hasStrictFDerivAt.comp ((s:ℝ),(t:ℝ)) sndL.hasStrictFDerivAt) using 1
      have inj : Function.Injective L := by
        apply (injective_iff_map_eq_zero _).mpr
        intro q hq
        have z : q.1 • v i s - q.2 • v j t = 0 := hq
        obtain ⟨h1,h2⟩ := transverse i j ij s t eq q.1 q.2 z
        exact Prod.ext h1 h2
      obtain ⟨C,cp,U,un,bound⟩ :=
        local_lower_lipschitz_of_injective_strict_derivative dg inj
      have center : ((s:ℝ),(t:ℝ))∈U := mem_of_mem_nhds un
      have near : ∀ᶠ q : Time × Time in 𝓝 (s,t), ((q.1:ℝ),(q.2:ℝ))∈U :=
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).continuousAt.eventually un
      refine ⟨2*C,by positivity,?_⟩
      filter_upwards [near] with q hq
      have estimate := bound ((q.1:ℝ),(q.2:ℝ)) hq ((s:ℝ),(t:ℝ)) center
      have zero : G ((s:ℝ),(t:ℝ))=0 := sub_eq_zero.mpr eq
      simp only [Prod.dist_eq,Real.dist_eq,zero,dist_zero_right] at estimate
      change max |(q.1:ℝ)-s| |(q.2:ℝ)-t| ≤ C*‖f i q.1-f j q.2‖ at estimate
      refine Or.inr (Or.inl ⟨s,t,eq,?_⟩)
      rw [dist_eq_norm]
      nlinarith [le_max_left |(q.1:ℝ)-s| |(q.2:ℝ)-t|,
        le_max_right |(q.1:ℝ)-s| |(q.2:ℝ)-t|]
  · let d := dist (f i s) (f j t)
    have dp : 0<d := dist_pos.mpr eq
    have distance : Continuous (fun q : Time × Time => dist (f i q.1) (f j q.2)) :=
      (cont i |>.comp continuous_fst).dist (cont j |>.comp continuous_snd)
    have near : ∀ᶠ q : Time × Time in 𝓝 (s,t), d/2 < dist (f i q.1) (f j q.2) :=
      distance.continuousAt.eventually (Ioi_mem_nhds (by change d/2<d; linarith))
    have positive : 0<2/d := div_pos (by norm_num) dp
    refine ⟨2/d,positive,?_⟩
    filter_upwards [near] with q hq
    refine Or.inr (Or.inr ?_)
    calc
      1 = (2/d)*(d/2) := by field_simp
      _ ≤ (2/d)*dist (f i q.1) (f j q.2) :=
        mul_le_mul_of_nonneg_left hq.le positive.le

theorem edgeMetric_of_regular_linearlyIndependent {ι : Type*} [Finite ι]
    (f : ι → ℝ → Space) (v : ι → Time → Space)
    (der : ∀ i (s : Time), HasStrictDerivAt (f i) (v i s) (s:ℝ))
    (regular : ∀ i s, v i s ≠ 0)
    (embedded : ∀ i, Function.Injective (fun s : Time => f i s))
    (transverse : ∀ i j, i ≠ j → ∀ s t : Time, f i s = f j t →
      LinearIndependent ℝ ![v i s,v j t]) :
    EdgeMetric (fun i (s : Time) => f i s) := by
  apply edgeMetric_of_regular_transverse f v der regular embedded
  intro i j ij s t eq u w hz
  have sum_zero : ∑ k : Fin 2, (![u,-w] : Fin 2 → ℝ) k • (![v i s,v j t] : Fin 2 → Space) k = 0 := by
    simpa [Fin.sum_univ_two,sub_eq_add_neg] using! hz
  have kill := Fintype.linearIndependent_iff.mp (transverse i j ij s t eq) _ sum_zero
  exact ⟨by simpa using! kill 0,by simpa using! kill 1⟩

end
end Trefoil.GraphMetric
