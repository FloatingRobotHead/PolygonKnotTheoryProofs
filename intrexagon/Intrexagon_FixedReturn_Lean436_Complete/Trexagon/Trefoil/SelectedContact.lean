import TrexagonCompat
import Trefoil.LossStatus
import PhysicalEventApproximation
import Trefoil.SharedRulingBranch

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

theorem excludesLoss_iff_not_all_scales {K : AnalyticKnot} {a t i : ℝ} :
    ExcludesLoss K a t i ↔ ¬ LossAtAllScales K a t i := by
  classical
  simp [ExcludesLoss, LossAtAllScales]

noncomputable def supportingLineHits (K : AnalyticKnot) (a t lo hi : ℝ) : Set ℝ :=
  {u ∈ Icc lo hi | ∃ z : ℝ, K.curve u = edge (K.curve a) (K.curve t) z}

theorem finite_supportingLineHits (K : AnalyticKnot) (a t lo hi : ℝ) :
    (supportingLineHits K a t lo hi).Finite := by
  apply (finite_line_hits K (K.curve a) (K.curve t - K.curve a) lo hi).subset
  rintro u ⟨hu,z,hz⟩
  refine ⟨hu,z,?_⟩
  rw [hz]
  unfold edge
  module

theorem supportingLineHits_near (K : AnalyticKnot) {a t lo hi : ℝ}
    (distinct : K.curve t ≠ K.curve a) {U : Set ℝ} (op : IsOpen U)
    (cover : supportingLineHits K a t lo hi ⊆ U) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,t), supportingLineHits K p.1 p.2 lo hi ⊆ U := by
  obtain ⟨k,hk⟩ : ∃ k, K.curve t k - K.curve a k ≠ 0 := by
    by_contra! h
    exact distinct (by ext j; exact sub_eq_zero.mp (h j))
  let d (p : ℝ × ℝ) := K.curve p.2 k - K.curve p.1 k
  let z (v : (ℝ × ℝ) × ℝ) := (K.curve v.2 k - K.curve v.1.1 k) / d v.1
  let residual (v : (ℝ × ℝ) × ℝ) :=
    K.curve v.2 - edge (K.curve v.1.1) (K.curve v.1.2) (z v)
  have cont := (K.analytic.contDiff (n := 1)).continuous
  have coord := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp cont
  have cd : Continuous d := (coord.comp continuous_snd).sub (coord.comp continuous_fst)
  have coord_hit (p : ℝ × ℝ) (u w : ℝ) (nd : d p ≠ 0)
      (e : K.curve u = edge (K.curve p.1) (K.curve p.2) w) : z (p,u) = w := by
    apply (div_eq_iff nd).mpr
    have xyz := congrArg (fun v : Space => v k) e
    change K.curve u k = (1-w) * K.curve p.1 k + w * K.curve p.2 k at xyz
    dsimp [d]
    rw [xyz]
    ring
  suffices h : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,t), ∀ u ∈ Icc lo hi,
      (∃ w, K.curve u = edge (K.curve p.1) (K.curve p.2) w) → u ∈ U from
    h.mono (fun _ good u m => good u m.1 m.2)
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro u hu
  by_cases mem : u ∈ U
  · exact ((continuous_snd.continuousAt (x := ((a,t),u))).eventually
      (op.mem_nhds mem)).mono (fun _ h _ => h)
  have miss : residual ((a,t),u) ≠ 0 := fun zero =>
    mem (cover ⟨hu, z ((a,t),u), sub_eq_zero.mp zero⟩)
  have cz : ContinuousAt z ((a,t),u) := ((coord.comp continuous_snd).sub
    (coord.comp continuous_fst.fst)).continuousAt.div (cd.comp continuous_fst).continuousAt hk
  have cr : ContinuousAt residual ((a,t),u) := by
    unfold residual edge
    fun_prop (disch := assumption)
  filter_upwards [cr.eventually_ne miss, (cd.comp continuous_fst).continuousAt.eventually_ne
    (x := ((a,t),u)) hk] with q nonzero den
  rintro ⟨w,hit⟩
  exact (nonzero (sub_eq_zero.mpr (by
    rw [coord_hit q.1 q.2 w den hit]
    exact hit))).elim

theorem selected_loss_with_line_data_with_choice (K : AnalyticKnot)
    (knotted : ¬ IsUnknot (range K.curve)) (skip : Set ℝ) (choose : AnchorChoice K skip) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧
      {s ∈ Ioo a (a+1) | contact K a s}.Finite ∧
      (∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) ∧
      ∃ t ∈ Ioo a (a+1), contact K a t ∧ ∃ i ∈ physicalSites K a t,
        LossAtAllScales K a t i ∧
        (supportingLineHits K a t a (a+1)).Finite ∧
        (∀ U : Set ℝ, IsOpen U → supportingLineHits K a t a (a+1) ⊆ U →
          ∀ᶠ q : ℝ × ℝ in 𝓝 (a,t), supportingLineHits K q.1 q.2 a (a+1) ⊆ U) ∧
        TracksTransverseHits K a t := by
  have np := nonplanar_of_knotted K knotted
  obtain ⟨B,count,finite⟩ := generic_finite_contacts K np
  obtain ⟨T,tcount,tracks⟩ := generic_common_transverse_ruling K
  obtain ⟨J,fin,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  obtain ⟨a,ha,out,ex,t,hit,i,site,loss⟩ := original_contact_with_fixed_active_site_with_choice
    K knotted ((skip ∪ (B ∪ J)) ∪ T) ((choose.union_countable (count.union fin.countable)).union_countable tcount)
  have good : a ∉ skip ∪ (B ∪ J) := fun h => out (Or.inl h)
  obtain ⟨E,loc⟩ := loss 1 one_pos
  have turn : t ∈ Ioo a (a+1) := ⟨site.1.1.trans site.1.2, by
    rw [← loc.anchor]; exact loc.bracket.2.2.1.trans E.times.2.2.2.2.2⟩
  refine ⟨a,ha,fun x => good (Or.inl x),ex,finite a ha (fun x => good (Or.inr (.inl x))) ex,?_,
    t,turn,hit,i,site,loss,finite_supportingLineHits ..,fun _ op cover =>
      supportingLineHits_near K (Cap.distinct_anchor K ha turn) op cover,tracks a (fun h => out (Or.inr h)) t⟩
  · intro s hs
    apply Slide.sourceFan_exists K ha hs ex
    by_cases tan : endpointTangent K a s
    · exact jets a ha (fun x => good (Or.inr (.inr x))) s hs tan
    · exact Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K ha hs) tan

theorem selected_loss_with_line_data (K : AnalyticKnot)
    (knotted : ¬ IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧
      {s ∈ Ioo a (a+1) | contact K a s}.Finite ∧
      (∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) ∧
      ∃ t ∈ Ioo a (a+1), contact K a t ∧ ∃ i ∈ physicalSites K a t,
        LossAtAllScales K a t i ∧
        (supportingLineHits K a t a (a+1)).Finite ∧
        (∀ U : Set ℝ, IsOpen U → supportingLineHits K a t a (a+1) ⊆ U →
          ∀ᶠ q : ℝ × ℝ in 𝓝 (a,t), supportingLineHits K q.1 q.2 a (a+1) ⊆ U) ∧
        TracksTransverseHits K a t :=
  selected_loss_with_line_data_with_choice K knotted skip (.of_countable K small)

end Trefoil.OneHole.Extraction
