import TrexagonCompat
import GraphFaceMetric

namespace Trefoil.GraphMetric
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

private theorem near_far {h : Time × Time → ℝ} (ch : Continuous h)
    (p : Time × Time) (hp : 0<h p) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ q in 𝓝 p, 1≤C*h q := by
  refine ⟨(h p/2)⁻¹,inv_pos.mpr (half_pos hp),?_⟩
  filter_upwards [(ch.tendsto p).eventually_const_lt (half_lt_self hp)] with q hq
  calc 1 = (h p/2)⁻¹*(h p/2) := (inv_mul_cancel₀ (half_pos hp).ne').symm
       _ ≤ _ := mul_le_mul_of_nonneg_left hq.le (inv_nonneg.mpr (half_pos hp).le)

private theorem cross_bound {ι κ : Type*}
    (f : ι → Time → Space) (g : κ → Time → Space) (A : κ → Set Space)
    (faces : FaceMetric f A) (inside : ∀ j t, g j t∈A j)
    (M : ℝ≥0) (fl : ∀ i, LipschitzWith M (f i))
    (gc : ∀ j, Continuous (g j))
    (B : κ → ℝ≥0) (lower : ∀ j (s t : Time), |(s:ℝ)-t|≤(B j:ℝ)*dist (g j s) (g j t))
    (i : ι) (j : κ) (p : Time × Time) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ q in 𝓝 p,
      PairBound (Sum.elim f g) C (Sum.inl i) (Sum.inr j) q := by
  let d (q : Time × Time) := dist (f i q.1) (g j q.2)
  have cd : Continuous d := ((fl i).continuous.comp continuous_fst).dist ((gc j).comp continuous_snd)
  by_cases hit : f i p.1=g j p.2
  · obtain ⟨C,cp,face⟩ := faces
    have d0 : d p=0 := dist_eq_zero.mpr hit
    have pick (e : Time) : ∀ᶠ q : Time × Time in 𝓝 p,
        |(q.1:ℝ)-e|≤C*d q → e=p.1 := by
      by_cases eq : e=p.1
      · exact Eventually.of_forall (fun _ _ => eq)
      · have pos : C*d p < |(p.1:ℝ)-e| := by
          rw [d0,mul_zero]
          exact abs_pos.mpr (sub_ne_zero.mpr (fun h => eq (Subtype.ext h.symm)))
        have rel : Continuous (fun q : Time × Time => |(q.1:ℝ)-e|) :=
          ((continuous_subtype_val.comp continuous_fst).sub continuous_const).abs
        exact ((continuous_const.mul cd).continuousAt.eventually_lt rel.continuousAt pos).mono
          (fun _ h le => (not_lt_of_ge le h).elim)
    let L : ℝ := C+(B j:ℝ)*((M:ℝ)*C+1)
    have le : C≤L := le_add_of_nonneg_right (mul_nonneg (B j).property (by positivity))
    refine ⟨L,cp.trans_le le,?_⟩
    filter_upwards [pick 0,pick 1] with q h0 h1
    rcases face i j q.1 ⟨g j q.2,inside j q.2⟩ with ⟨e,ends,_,est⟩ | far
    · have same : e=p.1 := by rcases ends with rfl|rfl; exact h0 est; exact h1 est
      subst e
      have ed : dist (f i q.1) (f i p.1)≤(M:ℝ)*(C*d q) := by
        apply (fl i).dist_le_mul _ _ |>.trans
        exact mul_le_mul_of_nonneg_left (by simpa only [Subtype.dist_eq,Real.dist_eq] using! est) M.property
      have mid : dist (g j q.2) (g j p.2)≤((M:ℝ)*C+1)*d q := by
        rw [←hit]
        calc _ ≤ dist (g j q.2) (f i q.1)+dist (f i q.1) (f i p.1) := dist_triangle ..
             _ ≤ d q + (M:ℝ)*(C*d q) := add_le_add (by rw [dist_comm]) ed
             _ = _ := by ring
      refine Or.inr (Or.inl ⟨p.1,p.2,hit,?_⟩)
      change |(q.1:ℝ)-p.1|+|(q.2:ℝ)-p.2|≤L*d q
      calc _ ≤ C*d q + (B j:ℝ)*(((M:ℝ)*C+1)*d q) :=
              add_le_add est ((lower j q.2 p.2).trans (mul_le_mul_of_nonneg_left mid (B j).property))
           _ = _ := by dsimp [L]; ring
    · exact Or.inr (Or.inr (far.trans (mul_le_mul_of_nonneg_right le dist_nonneg)))
  · obtain ⟨C,cp,bound⟩ := near_far cd p (dist_pos.mpr hit)
    exact ⟨C,cp,bound.mono (fun _ h => Or.inr (Or.inr h))⟩

theorem edgeMetric_attach_arcs {ι κ : Type*} [Finite ι] [Finite κ]
    (f : ι → Time → Space) (g : κ → Time → Space) (A : κ → Set Space)
    (graph : EdgeMetric f) (faces : FaceMetric f A) (inside : ∀ j t, g j t∈A j)
    (M : ℝ≥0) (fl : ∀ i, LipschitzWith M (f i))
    (gc : ∀ j, Continuous (g j))
    (B : κ → ℝ≥0) (lower : ∀ j (s t : Time), |(s:ℝ)-t|≤(B j:ℝ)*dist (g j s) (g j t))
    (apart : Pairwise (fun i j => Disjoint (range (g i)) (range (g j)))) :
    EdgeMetric (Sum.elim f g) := by
  apply edgeMetric_of_local_pair_bounds
  intro i j p
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨C,cp,est⟩ := graph
      refine ⟨C,cp,Eventually.of_forall (fun q => ?_)⟩
      rcases est i j q.1 q.2 with ⟨eq,l⟩|⟨u,v,e,l⟩|l
      · exact Or.inl ⟨congrArg Sum.inl eq,l⟩
      · exact Or.inr (Or.inl ⟨u,v,e,l⟩)
      · exact Or.inr (Or.inr l)
    | inr j => exact cross_bound f g A faces inside M fl gc B lower i j p
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨C,cp,est⟩ := cross_bound f g A faces inside M fl gc B lower j i p.swap
      refine ⟨C,cp,?_⟩
      filter_upwards [(continuous_swap.tendsto p).eventually est] with q h
      rcases h with ⟨h,_⟩|⟨u,v,e,l⟩|l
      · cases h
      · exact Or.inr (Or.inl ⟨v,u,e.symm,by simpa only [Prod.fst_swap,Prod.snd_swap,add_comm,dist_comm] using! l⟩)
      · exact Or.inr (Or.inr (by simpa only [Prod.fst_swap,Prod.snd_swap,dist_comm] using! l))
    | inr j =>
      by_cases eq : i=j
      · subst j
        exact ⟨(B i:ℝ)+1,by positivity,Eventually.of_forall (fun q => Or.inl ⟨rfl,
          (lower i q.1 q.2).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩)⟩
      · have ne : g i p.1≠g j p.2 := fun e => disjoint_left.mp (apart eq) (mem_range_self p.1)
            (e ▸ mem_range_self p.2)
        have cd := ((gc i).comp continuous_fst).dist ((gc j).comp continuous_snd)
        obtain ⟨C,cp,est⟩ := near_far cd p (dist_pos.mpr ne)
        exact ⟨C,cp,est.mono (fun _ h => Or.inr (Or.inr h))⟩

end
end Trefoil.GraphMetric
