import TrexagonCompat
import GraphMetricRegular

namespace Trefoil.GraphMetric
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

def FacePairBound {ι : Type*} (f : ι → Time → Space) (A : Set Space)
    (C : ℝ) (i : ι) (p : Time × A) : Prop :=
  (∃ e : Time, (e=0 ∨ e=1) ∧ f i e∈A ∧
    |(p.1:ℝ)-e| ≤ C*dist (f i p.1) p.2) ∨
  1 ≤ C*dist (f i p.1) p.2

theorem FacePairBound.mono {ι : Type*} {f : ι → Time → Space}
    {A : Set Space} {C D : ℝ} (le : C ≤ D) {i : ι} {p : Time × A}
    (h : FacePairBound f A C i p) : FacePairBound f A D i p := by
  have m := mul_le_mul_of_nonneg_right le
    (dist_nonneg (x:=f i p.1) (y:=(p.2:Space)))
  rcases h with ⟨e,ends,inside,bound⟩ | bound
  · exact Or.inl ⟨e,ends,inside,bound.trans m⟩
  · exact Or.inr (bound.trans m)

def FaceMetric {ι κ : Type*} (f : ι → Time → Space) (A : κ → Set Space) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ i k (s : Time) (x : A k), FacePairBound f (A k) C i (s,x)

theorem faceMetric_of_transverse_flat_faces {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → ℝ → Space) (v : ι → Time → Space)
    (der : ∀ i (s : Time), HasStrictDerivAt (f i) (v i s) (s:ℝ))
    (A : κ → Set Space) (compact : ∀ k, IsCompact (A k))
    (L : κ → Space →L[ℝ] ℝ) (level : κ → ℝ)
    (flat : ∀ k x, x∈A k → L k x=level k)
    (endpoints : ∀ i k (s : Time), f i s∈A k → s=0 ∨ s=1)
    (transverse : ∀ i k (s : Time), f i s∈A k → L k (v i s)≠0) :
    FaceMetric (fun i (s : Time) => f i s) A := by
  classical
  have cont (i : ι) : Continuous (fun s : Time => f i s) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (der i s).continuousAt.comp continuous_subtype_val.continuousAt
  have uniform (i : ι) (k : κ) : ∃ C : ℝ, 0<C ∧
      ∀ p : Time × A k, FacePairBound (fun i (s : Time) => f i s) (A k) C i p := by
    letI : CompactSpace (A k) := isCompact_iff_compactSpace.mp (compact k)
    apply exists_uniform_bound_of_local
      (fun C p => FacePairBound (fun i (s : Time) => f i s) (A k) C i p)
      (fun C D le p h => h.mono le)
    rintro ⟨s,x⟩
    by_cases equal : f i s=(x:Space)
    · have incidence : f i s∈A k := equal.symm ▸ x.property
      let g (t : ℝ) := L k (f i t)
      let M : ℝ →L[ℝ] ℝ := (1 : ℝ →L[ℝ] ℝ).smulRight (L k (v i s))
      have dg : HasStrictFDerivAt g M (s:ℝ) :=
        (L k).hasStrictFDerivAt.comp_hasStrictDerivAt (s:ℝ) (der i s)
      have inj : Function.Injective M := by
        apply (injective_iff_map_eq_zero _).mpr
        intro t ht
        change t * L k (v i s)=0 at ht
        exact (mul_eq_zero.mp ht).resolve_right (transverse i k s incidence)
      obtain ⟨C,cp,U,un,bound⟩ :=
        local_lower_lipschitz_of_injective_strict_derivative dg inj
      have center : (s:ℝ)∈U := mem_of_mem_nhds un
      have near : ∀ᶠ p : Time × A k in 𝓝 (s,x), (p.1:ℝ)∈U :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually un
      refine ⟨C*(‖L k‖+1),mul_pos cp (by positivity),?_⟩
      filter_upwards [near] with p hp
      refine Or.inl ⟨s,endpoints i k s incidence,incidence,?_⟩
      have same_level : g (s:ℝ)=L k (p.2:Space) :=
        (flat k _ incidence).trans (flat k _ p.2.property).symm
      have operator : dist (L k (f i p.1)) (L k (p.2:Space)) ≤
          ‖L k‖ * dist (f i p.1) p.2 :=
        (L k).lipschitz.dist_le_mul _ _
      calc
        |(p.1:ℝ)-s| = dist (p.1:ℝ) (s:ℝ) := (Real.dist_eq ..).symm
        _ ≤ C*dist (g (p.1:ℝ)) (g (s:ℝ)) := bound _ hp _ center
        _ = C*dist (L k (f i p.1)) (L k (p.2:Space)) := by rw [same_level]
        _ ≤ C*(‖L k‖*dist (f i p.1) p.2) := mul_le_mul_of_nonneg_left operator cp.le
        _ ≤ (C*(‖L k‖+1))*dist (f i p.1) p.2 := by
          nlinarith [mul_nonneg cp.le (dist_nonneg (x:=f i p.1) (y:=(p.2:Space)))]
    · let d := dist (f i s) (x:Space)
      have dp : 0<d := dist_pos.mpr equal
      have distance : Continuous (fun p : Time × A k => dist (f i p.1) (p.2:Space)) :=
        ((cont i).comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)
      have near : ∀ᶠ p : Time × A k in 𝓝 (s,x), d/2<dist (f i p.1) (p.2:Space) :=
        distance.continuousAt.eventually (Ioi_mem_nhds (by change d/2<d; linarith))
      have positive : 0<2/d := div_pos (by norm_num) dp
      refine ⟨2/d,positive,?_⟩
      filter_upwards [near] with p hp
      refine Or.inr ?_
      calc
        1 = (2/d)*(d/2) := by field_simp
        _ ≤ (2/d)*dist (f i p.1) p.2 := mul_le_mul_of_nonneg_left hp.le positive.le
  choose C pos bound using uniform
  obtain ⟨D,upper⟩ := (finite_range (fun p : ι × κ => C p.1 p.2)).bddAbove
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro i k s x
  exact (bound i k (s,x)).mono
    ((upper (mem_range_self (i,k))).trans (le_max_right _ _))

theorem faceMetric_displacement_bound {ι κ : Type*}
    (f : ι → Time → Space) (A : κ → Set Space) (metric : FaceMetric f A)
    {ε : ℝ} (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ g : ι → Time → Space,
      (∀ i s, ‖g i s-f i s‖≤δ) →
      (∀ i (s t : Time), dist (g i s-f i s) (g i t-f i t)≤δ*|(s:ℝ)-t|) →
      (∀ i (e : Time), e=0 ∨ e=1 → ∀ k, f i e∈A k → g i e=f i e) →
      ∀ i s k x, x∈A k → ‖g i s-f i s‖≤ε*dist (f i s) x := by
  obtain ⟨C,cp,metric⟩ := metric
  let δ := ε/C
  have dp : 0<δ := div_pos ep cp
  have dc : δ*C=ε := by dsimp [δ]; exact div_mul_cancel₀ _ cp.ne'
  refine ⟨δ,dp,?_⟩
  intro g uniform variation endpoints i s k x hx
  rcases metric i k s ⟨x,hx⟩ with ⟨e,ends,incidence,bound⟩ | bound
  · have estimate := variation i s e
    rw [endpoints i e ends k incidence,sub_self,dist_zero_right] at estimate
    exact estimate.trans (by
      calc
        δ*|(s:ℝ)-e| ≤ δ*(C*dist (f i s) x) := mul_le_mul_of_nonneg_left bound dp.le
        _ = ε*dist (f i s) x := by rw [←mul_assoc,dc])
  · exact (uniform i s).trans (by
      calc
        δ ≤ δ*(C*dist (f i s) x) := le_mul_of_one_le_right dp.le bound
        _ = ε*dist (f i s) x := by rw [←mul_assoc,dc])

theorem outward_endpoint_scalar_bound {g : ℝ → ℝ} {e : Time} {v : ℝ}
    (der : HasStrictDerivAt g v (e:ℝ))
    (outward : (e=0 ∧ 0<v) ∨ (e=1 ∧ v<0)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ s : Time in 𝓝 e,
      |(s:ℝ)-e| ≤ C*(g s-g e) := by
  have nonzero : v≠0 := by rcases outward with h|h; exact h.2.ne'; exact h.2.ne
  have vp : 0 < |v| := abs_pos.mpr nonzero
  let c : ℝ≥0 := ⟨|v|/2,by positivity⟩
  have cp : 0<c := by change 0 < |v|/2; positivity
  obtain ⟨U,un,approx⟩ := der.hasStrictFDerivAt.approximates_deriv_on_nhds (Or.inr cp)
  have center : (e:ℝ)∈U := mem_of_mem_nhds un
  have near : ∀ᶠ s : Time in 𝓝 e, (s:ℝ)∈U :=
    continuous_subtype_val.continuousAt.eventually un
  have positive : 0<2/|v| := div_pos (by norm_num) vp
  refine ⟨2/|v|,positive,?_⟩
  filter_upwards [near] with s hs
  have estimate := approx (s:ℝ) hs (e:ℝ) center
  change |g s-g e-((s:ℝ)-e)*v| ≤ (|v|/2)*|(s:ℝ)-e| at estimate
  have direction : ((s:ℝ)-e)*v = |v| * |(s:ℝ)-e| := by
    rcases outward with ⟨rfl,pos⟩ | ⟨rfl,neg⟩
    · simp only [Set.Icc.coe_zero,sub_zero,abs_of_pos pos,abs_of_nonneg s.property.1]
      ring
    · simp only [Set.Icc.coe_one,abs_of_neg neg,
        abs_of_nonpos (sub_nonpos.mpr s.property.2)]
      ring
  rw [direction] at estimate
  have lower : (|v|/2)*|(s:ℝ)-e| ≤ g s-g e := by linarith [(abs_le.mp estimate).1]
  calc
    |(s:ℝ)-e| = (2/|v|)*((|v|/2)*|(s:ℝ)-e|) := by field_simp <;> ring
    _ ≤ (2/|v|)*(g s-g e) := mul_le_mul_of_nonneg_left lower positive.le

theorem faceMetric_of_outward_supporting_planes {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → ℝ → Space) (v : ι → Time → Space)
    (der : ∀ i (s : Time), HasStrictDerivAt (f i) (v i s) (s:ℝ))
    (A : κ → Set Space) (compact : ∀ k, IsCompact (A k))
    (supports : ∀ i k (s : Time), f i s∈A k →
      ∃ L : Space →L[ℝ] ℝ,
        (∀ x∈A k, L x ≤ L (f i s)) ∧
        ((s=0 ∧ 0<L (v i s)) ∨ (s=1 ∧ L (v i s)<0))) :
    FaceMetric (fun i (s : Time) => f i s) A := by
  classical
  have cont (i : ι) : Continuous (fun s : Time => f i s) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (der i s).continuousAt.comp continuous_subtype_val.continuousAt
  have uniform (i : ι) (k : κ) : ∃ C : ℝ, 0<C ∧
      ∀ p : Time × A k, FacePairBound (fun i (s : Time) => f i s) (A k) C i p := by
    letI : CompactSpace (A k) := isCompact_iff_compactSpace.mp (compact k)
    apply exists_uniform_bound_of_local
      (fun C p => FacePairBound (fun i (s : Time) => f i s) (A k) C i p)
      (fun C D le p h => h.mono le)
    rintro ⟨s,x⟩
    by_cases equal : f i s=(x:Space)
    · have incidence : f i s∈A k := equal.symm ▸ x.property
      obtain ⟨L,support,outward⟩ := supports i k s incidence
      have ends : s=0 ∨ s=1 := outward.imp And.left And.left
      have dg : HasStrictDerivAt (fun t => L (f i t)) (L (v i s)) (s:ℝ) :=
        L.hasStrictFDerivAt.comp_hasStrictDerivAt (s:ℝ) (der i s)
      obtain ⟨C,cp,lower⟩ := outward_endpoint_scalar_bound (e:=s) dg outward
      have near : ∀ᶠ p : Time × A k in 𝓝 (s,x),
          |(p.1:ℝ)-s| ≤ C*(L (f i p.1)-L (f i s)) :=
        (continuous_fst.tendsto (s,x)).eventually lower
      refine ⟨C*(‖L‖+1),mul_pos cp (by positivity),?_⟩
      filter_upwards [near] with p hp
      refine Or.inl ⟨s,ends,incidence,?_⟩
      have separation : L (f i p.1)-L (f i s) ≤ dist (L (f i p.1)) (L (p.2:Space)) := by
        rw [Real.dist_eq]
        exact (sub_le_sub_left (support p.2 p.2.property) _).trans (le_abs_self _)
      have operator : dist (L (f i p.1)) (L (p.2:Space)) ≤
          ‖L‖ * dist (f i p.1) p.2 := L.lipschitz.dist_le_mul _ _
      calc
        |(p.1:ℝ)-s| ≤ C*(L (f i p.1)-L (f i s)) := hp
        _ ≤ C*dist (L (f i p.1)) (L (p.2:Space)) := mul_le_mul_of_nonneg_left separation cp.le
        _ ≤ C*(‖L‖*dist (f i p.1) p.2) := mul_le_mul_of_nonneg_left operator cp.le
        _ ≤ (C*(‖L‖+1))*dist (f i p.1) p.2 := by
          nlinarith [mul_nonneg cp.le (dist_nonneg (x:=f i p.1) (y:=(p.2:Space)))]
    · let d := dist (f i s) (x:Space)
      have dp : 0<d := dist_pos.mpr equal
      have distance : Continuous (fun p : Time × A k => dist (f i p.1) (p.2:Space)) :=
        ((cont i).comp continuous_fst).dist (continuous_subtype_val.comp continuous_snd)
      have near : ∀ᶠ p : Time × A k in 𝓝 (s,x), d/2<dist (f i p.1) (p.2:Space) :=
        distance.continuousAt.eventually (Ioi_mem_nhds (by change d/2<d; linarith))
      have positive : 0<2/d := div_pos (by norm_num) dp
      refine ⟨2/d,positive,?_⟩
      filter_upwards [near] with p hp
      refine Or.inr ?_
      calc
        1 = (2/d)*(d/2) := by field_simp
        _ ≤ (2/d)*dist (f i p.1) p.2 := mul_le_mul_of_nonneg_left hp.le positive.le
  choose C pos bound using uniform
  obtain ⟨D,upper⟩ := (finite_range (fun p : ι × κ => C p.1 p.2)).bddAbove
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro i k s x
  exact (bound i k (s,x)).mono
    ((upper (mem_range_self (i,k))).trans (le_max_right _ _))
end
end Trefoil.GraphMetric
