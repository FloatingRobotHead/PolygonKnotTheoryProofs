import TrexagonCompat
import Trefoil.BumpedShortcut
import GraphConcreteBasic

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric GraphMetric
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ} (D : SourceBumps K a t n)

theorem bent_at_anchor (b : Fin n → ℝ) : D.bent b a = K.curve a :=
  D.bent_off b (fun j h => (lt_irrefl a) ((D.localizes j h).2.1))

theorem endpoints_fixed : ∀ᶠ s in 𝓝 t, ∀ b, D.bent b s = K.curve s := by
  have high (j : Fin n) : ∀ᶠ s in 𝓝 t, D.site j+(D.bump j).rOut<s := Ioi_mem_nhds (D.upper j)
  filter_upwards [Filter.eventually_all.mpr high] with s all
  intro b; apply D.bent_off
  intro j h
  rw [Real.ball_eq_Ioo] at h
  exact (not_lt_of_ge (all j).le) h.2

noncomputable def clear (s : ℝ) (b : Fin n → ℝ) : Prop :=
  ∀ u∈Ioo a s, ∀ w∈Ioo (0:ℝ) 1, D.bent b u ≠ edge (K.curve a) (K.curve s) w

theorem clear_iff_avoid_heights (actual : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s) :
    ∀ᶠ s in 𝓝 t, ∀ b, D.clear s b ↔ ∀ j, b j ≠ (D.chart j).height s := by
  have near (j : Fin n) : ∀ᶠ s in 𝓝 t,
      (D.chart j).source s ∈ ball (D.site j) (D.bump j).rIn :=
    (D.chart j).source_limit.eventually (ball_mem_nhds _ (D.bump j).rIn_pos)
  filter_upwards [actual,Filter.eventually_all.mpr (fun j => (D.chart j).contacts),
    Filter.eventually_all.mpr near] with s regular contacts inner
  have plateau (j : Fin n) : D.bump j ((D.chart j).source s)=1 :=
    (D.bump j).one_of_mem_closedBall (ball_subset_closedBall (inner j))
  intro b
  constructor
  · intro safe j eq
    obtain ⟨source,frac,hit,_⟩ := contacts j
    apply safe _ source _ frac
    rw [D.bent_on b (ball_subset_ball (D.bump j).rIn_lt_rOut.le (inner j)),plateau,mul_one,eq]
    exact hit
  · intro miss u hu w hw eq
    by_cases cropped : ∃ j, u∈ball (D.site j) (D.bump j).rOut
    · obtain ⟨j,inside⟩ := cropped
      rw [D.bent_on b inside] at eq
      obtain ⟨us,amp,_⟩ := (contacts j).2.2.2 u (D.localizes j inside).1 _ w eq
      rw [us,plateau,mul_one] at amp; exact miss j amp
    · push_neg at cropped
      rw [D.bent_off b cropped] at eq
      by_cases center : s=t
      · subst s
        have site : u∈physicalSites K a t := ⟨hu,w,hw,eq⟩
        obtain ⟨j,rfl⟩ := D.covers.symm ▸ site
        exact cropped j (mem_ball_self (D.bump j).rOut_pos)
      · exact regular center ⟨u,hu,w,hw,eq⟩

private theorem segment_injective {A B : Space} (ne : A≠B) :
    Function.Injective (fun s : Time => edge A B s) := by
  intro u v eq
  obtain ⟨C,_,bound⟩ := GraphMotion.edge_inverse_bound ne
  have h := bound u v
  change edge A B u=edge A B v at eq
  rw [eq,dist_self,mul_zero,abs_nonpos_iff] at h
  exact Subtype.ext (sub_eq_zero.mp h)

theorem regular_near (turn : t∈Ioo a (a+1))
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (terminal : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∀ᶠ p in 𝓝 ((t,0) : ℝ × (Fin n → ℝ)), D.family.regularEdges p := by
  let z : ℝ × (Fin n → ℝ) := (t,0)
  let u (s : ℝ) := a+s*(t-a)
  have coord (s) : HasDerivAt u (t-a) s := by
    simpa [u] using! (((hasDerivAt_id s).mul_const (t-a)).const_add a)
  have raw (s) : D.family.arc z false s=K.curve (u s) := by simp [family,rawArc,u,z]
  have ret (s) : D.family.arc z true s=edge (K.curve a) (K.curve t) s := by simp [family,rawArc,z]
  have first (s) : D.family.slope z false s=(t-a) • deriv K.curve (u s) := by
    apply (D.family.derivative z false s).hasDerivAt.unique
    rw [show D.family.arc z false=K.curve ∘ u from funext raw]
    exact ((K.analytic (u s) trivial).differentiableAt.hasDerivAt.scomp s (coord s))
  have second (s) : D.family.slope z true s=K.curve t-K.curve a := by
    apply (D.family.derivative z true s).hasDerivAt.unique
    rw [show D.family.arc z true=edge (K.curve a) (K.curve t) from funext ret]
    exact GraphMotion.edge_hasDerivAt _ _ _
  have ne := curve_distinct_short K turn.1 (by linarith [turn.2])
  have timed (s : Time) : u s∈Icc a t := by
    dsimp [u]; constructor <;> nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr turn.1.le),
      mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr turn.1.le)]
  apply D.family.regularEdges_near
  refine ⟨?_,?_,?_⟩
  · intro b s; cases b
    · rw [first]; exact smul_ne_zero (sub_ne_zero.mpr turn.1.ne') (K.regular _)
    · rw [second]; exact sub_ne_zero.mpr ne
  · intro b s v eq; cases b
    · change D.family.arc z false s=D.family.arc z false v at eq
      rw [raw,raw] at eq
      have h : u s=u v := by
        rcases lt_trichotomy (u s) (u v) with lt|h|lt
        · exact (curve_distinct_short K lt (by linarith [(timed s).1,(timed v).2,turn.2]) eq.symm).elim
        · exact h
        · exact (curve_distinct_short K lt (by linarith [(timed s).2,(timed v).1,turn.2]) eq).elim
      exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr turn.1.ne') (add_left_cancel h))
    · change D.family.arc z true s=D.family.arc z true v at eq
      rw [ret,ret] at eq
      exact segment_injective ne.symm eq
  · intro s hs
    rw [first,second]; apply GraphMotion.pair_scale_first _ (sub_ne_zero.mpr turn.1.ne')
    rw [LinearIndependent.pair_symm_iff]
    rcases hs with rfl|rfl
    · simpa [u] using! anchor
    · simpa [u] using! terminal

private theorem only_endpoint_intersections {w : ℝ × (Fin n → ℝ)}
    (emb : D.family.embeddedEdges w) (regular : ∀ (u v : Time), u.val ∈ Ioo (0:ℝ) 1 →
      v.val ∈ Ioo (0:ℝ) 1 → D.family.arc w false u≠D.family.arc w true v) :
    D.family.onlyJoins w := by
  intro s t eq
  by_cases hs : s=0 ∨ s=1
  · exact ⟨emb true ((D.family.joined w s hs).symm.trans eq),hs⟩
  by_cases ht : t=0 ∨ t=1
  · have same := emb false (eq.trans (D.family.joined w t ht).symm)
    exact ⟨same,same ▸ ht⟩
  have inner {v : Time} (ne : ¬(v=0 ∨ v=1)) : v.val∈Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne v.property.1 (fun e => ne (.inl (Subtype.ext e.symm))),
      lt_of_le_of_ne v.property.2 (fun e => ne (.inr (Subtype.ext e)))⟩
  exact (regular s t (inner hs) (inner ht) eq).elim

theorem joins_of_clear {s : ℝ} {b : Fin n → ℝ} (as' : a<s) (tail : D.bent b s=K.curve s)
    (emb : D.family.embeddedEdges (s,b)) (safe : D.clear s b) : D.family.onlyJoins (s,b) := by
  apply D.only_endpoint_intersections emb
  intro u v hu hv
  change D.bent b (a+u.val*(s-a)) ≠ edge (D.bent b a) (D.bent b s) v
  rw [D.bent_at_anchor,tail]
  apply safe _ _ _ hv
  constructor <;> nlinarith [mul_pos hu.1 (sub_pos.mpr as'),mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr as')]

end
end Trefoil.OneHole.Extraction.SourceBumps
