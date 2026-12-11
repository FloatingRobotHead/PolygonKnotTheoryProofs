import Mathlib.Analysis.Calculus.MeanValue
import TrexagonCompat
import Trefoil.AnalyticRootCharts

namespace Trefoil.AnalyticRoot
open Set Filter Metric TopologicalSpace
open scoped Topology
noncomputable section

def exceptionalZeros (f : ℝ → ℝ) := {a | AnalyticAt ℝ f a ∧ f a=0 ∧ ¬∀ᶠ s in 𝓝 a, f s=0}

theorem countable_exceptionalZeros (f : ℝ → ℝ) : (exceptionalZeros f).Countable := by
  classical
  let S := exceptionalZeros f
  have alone (a : S) : ∃ r>0, ∀ x ∈ ball a.val r, x∈S → x=a.val := by
    obtain ⟨r,rp,near⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (a.property.1.eventually_eq_zero_or_eventually_ne_zero.resolve_left a.property.2.2))
    exact ⟨r,rp,fun x hx h => Classical.byContradiction (fun diff => (near hx diff) h.2.1)⟩
  choose r rp unique using alone
  obtain ⟨T,ct,cover⟩ := isOpen_iUnion_countable (fun a : S => ball a.val (r a)) (fun _ => isOpen_ball)
  apply (ct.image (fun a : S => a.val)).mono
  intro a ha
  let p : S := ⟨a,ha⟩
  obtain ⟨q,hq,mem⟩ := mem_iUnion₂.mp (cover.symm ▸ (mem_iUnion.mpr ⟨p,mem_ball_self (rp p)⟩ : a ∈ ⋃ q : S, ball q.val (r q)))
  exact ⟨q,hq,(unique q a mem ha).symm⟩

theorem regular_speed {f : ℝ → ℝ} {a : ℝ} (af : AnalyticAt ℝ f a)
    (avoid : a ∉ exceptionalZeros (deriv f)) :
    deriv f a ≠ 0 ∨ ∀ᶠ s in 𝓝 a, f s=f a := by
  by_cases zero : deriv f a=0
  · right
    have near : ∀ᶠ s in 𝓝 a, deriv f s=0 := Classical.byContradiction (fun h => avoid ⟨af.deriv,zero,h⟩)
    obtain ⟨r,rp,valid⟩ := Metric.mem_nhds_iff.mp (af.eventually_analyticAt.and near)
    filter_upwards [ball_mem_nhds a rp] with s hs
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
      (fun y hy => (valid hy).1.differentiableAt.differentiableWithinAt) (fun y hy => (valid hy).2) hs (mem_ball_self rp)
  · exact Or.inl zero

private theorem unique_multiple_root {J : Set ℝ} (interval : OrdConnected J)
    (n : ℕ) {f : ℝ → ℝ} (an : AnalyticOnNhd ℝ f J) {u : ℝ} (hu : u∈J)
    (lower : ∀ j<n, iteratedDeriv j f u=0) (top : ∀ y∈J, iteratedDeriv n f y≠0) :
    ∀ y∈J, f y=0 → y=u := by
  induction n generalizing f with
  | zero => intro y hy h; exact ((top y hy) (by simpa using! h)).elim
  | succ n ih =>
    intro y hy h
    by_contra ne
    have z₀ : f u=0 := by simpa using! lower 0 (Nat.succ_pos n)
    have between {p q : ℝ} (hp : p∈J) (hq : q∈J) (lt : p<q) (eq : f p=f q) :
        ∃ z ∈ Ioo p q, deriv f z=0 :=
      exists_deriv_eq_zero lt (fun x hx => (an x (interval.out hp hq hx)).continuousAt.continuousWithinAt) eq
    obtain ⟨z,hz,zu,dz⟩ : ∃ z ∈ J, z≠u ∧ deriv f z=0 := by
      rcases lt_or_gt_of_ne ne with small|large
      · obtain ⟨z,hz,dz⟩ := between hy hu small (h.trans z₀.symm)
        exact ⟨z,interval.out hy hu (Ioo_subset_Icc_self hz),hz.2.ne,dz⟩
      · obtain ⟨z,hz,dz⟩ := between hu hy large (z₀.trans h.symm)
        exact ⟨z,interval.out hu hy (Ioo_subset_Icc_self hz),hz.1.ne',dz⟩
    exact zu (ih (fun x hx => (an x hx).deriv)
      (fun j hj => by rw [← iteratedDeriv_succ']; exact lower _ (Nat.succ_lt_succ hj))
      (fun x hx => by rw [← iteratedDeriv_succ']; exact top x hx) z hz dz)

theorem generic_root_branches (f : ℝ × ℝ → ℝ) (mark : Bool → ℝ × ℝ → ℝ) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad, ∀ y, AnalyticAt ℝ f (a,y) →
      f (a,y)=0 → (¬∀ᶠ u in 𝓝 y, f (a,u)=0) →
      ∃ g : ℝ → ℝ, AnalyticAt ℝ g a ∧ g a=y ∧
        (∀ᶠ s in 𝓝 a, f (s,g s)=0) ∧ (deriv g a ≠ 0 ∨ ∀ᶠ s in 𝓝 a, g s=y) ∧
        (∀ᶠ p : ℝ × ℝ in 𝓝 (a,y), f p=0 ↔ p.2=g p.1) ∧
        (∀ b, AnalyticAt ℝ (mark b) (a,y) → mark b (a,y)=0 → ∀ᶠ s in 𝓝 a, mark b (s,g s)=0) := by
  classical
  obtain ⟨atlas,count,cover⟩ := countable_graphs f
  let residual (G : Graph ℝ) (j : ℕ) (s : ℝ) := jet f j (s,G.value s)
  let exc (G : Graph ℝ) := (exceptionalZeros (deriv G.value) ∪ ⋃ b, exceptionalZeros (fun s => mark b (s,G.value s))) ∪ ⋃ j, exceptionalZeros (residual G j)
  refine ⟨⋃ G ∈ atlas, exc G,count.biUnion (fun G _ => ((countable_exceptionalZeros _).union (countable_iUnion (fun b : Bool => countable_exceptionalZeros _))).union
    (countable_iUnion (fun j => countable_exceptionalZeros _))),?_⟩
  intro a avoid y af z nf
  obtain ⟨G,hG,mem,eq⟩ := cover a y af z nf
  have good : a ∉ exc G := fun h => avoid (mem_iUnion₂.mpr ⟨G,hG,h⟩)
  have ag := G.analytic a mem
  obtain ⟨n,low,high⟩ := first_nonzero (af.comp (f := fun u : ℝ => (a,u)) (analyticAt_const.prod analyticAt_id)) z nf
  have van (j : ℕ) (hj : j≤n) : ∀ᶠ s in 𝓝 a, jet f j (s,G.value s)=0 := by
    have ar : AnalyticAt ℝ (residual G j) a := ((eq.symm ▸ jet_analytic af j) : AnalyticAt ℝ (jet f j) (a,G.value a)).comp (f := fun s : ℝ => (s,G.value s)) (analyticAt_id.prod ag)
    exact Classical.byContradiction (fun h => good (.inr (mem_iUnion.mpr ⟨j,ar,by simpa only [residual,eq,jet] using! low j hj,h⟩)))
  have all : ∀ᶠ s in 𝓝 a, ∀ j≤n, jet f j (s,G.value s)=0 :=
    (finite_Iic n).eventually_all.mpr van
  have same : ∀ᶠ s in 𝓝 a, f (s,G.value s)=0 := by simpa [jet] using! van 0 (Nat.zero_le _)
  refine ⟨G.value,ag,eq,same,eq ▸ regular_speed ag (fun h => good (.inl (.inl h))),?_,?_⟩
  swap
  · intro b am zm
    have an : AnalyticAt ℝ (fun s => mark b (s,G.value s)) a := ((eq.symm ▸ am) : AnalyticAt ℝ (mark b) (a,G.value a)).comp
      (f := fun s : ℝ => (s,G.value s)) (analyticAt_id.prod ag)
    exact Classical.byContradiction (fun h => good (.inl (.inr (mem_iUnion.mpr ⟨b,an,by simpa only [eq] using! zm,h⟩))))
  have neighborhood := af.eventually_analyticAt.and ((jet_analytic af (n+1)).continuousAt.eventually_ne high)
  obtain ⟨I,hI,J,hJ,ok⟩ := mem_nhds_prod_iff.mp neighborhood
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp hJ
  have atG : ∀ᶠ s in 𝓝 a, G.value s ∈ ball y r := ag.continuousAt (eq.symm ▸ ball_mem_nhds y rp)
  filter_upwards [prod_mem_nhds (inter_mem hI (all.and (same.and atG))) (ball_mem_nhds y rp)] with p hp
  obtain ⟨⟨ia,lo,same,inside⟩,ib⟩ := hp
  refine ⟨fun h => unique_multiple_root (convex_ball y r).ordConnected (n+1)
      (fun v hv => (@ok (p.1,v) ⟨ia,sub hv⟩).1.comp (f := fun u : ℝ => (p.1,u)) (analyticAt_const.prod analyticAt_id)) inside
      (fun j hj => lo j (Nat.le_of_lt_succ hj)) (fun v hv => (@ok (p.1,v) ⟨ia,sub hv⟩).2) p.2 ib h,?_⟩
  intro h
  change f (p.1,p.2)=0
  rwa [h]

end
end Trefoil.AnalyticRoot
