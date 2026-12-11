import TrexagonCompat
import Trefoil.ShortcutFan
import Trefoil.SweepSamples
import Trefoil.PlanarUnknot

namespace Trefoil
open Set Filter
open scoped Topology

theorem generic_regular_motion (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a∉bad → Exposed K a →
      ∀ b ∈ Ioo a (a+1), ¬contact K a b → ∀ᶠ s in 𝓝 b,
        AmbientIsotopic (shortcut K a b) (shortcut K a s) := by
  obtain ⟨bad,fin,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  refine ⟨bad,fin,?_⟩
  intro a ha good support b hb safe
  have J : oddRadialJet K a b := by
    by_cases h : endpointTangent K a b
    · exact jets a ha good b hb h
    · exact Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K ha hb) h
  obtain ⟨F⟩ := Slide.sourceFan_exists K ha hb support J
  exact F.regular_motion ha safe

theorem family_motion_on_connected (family : ℝ → Set Space) {I : Set ℝ} (connected : IsPreconnected I)
    (motion : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, AmbientIsotopic (family t) (family s))
    {p q : ℝ} (hp : p∈I) (hq : q∈I) : AmbientIsotopic (family p) (family q) := by
  let U := {s | AmbientIsotopic (family p) (family s)}
  have cover : I⊆interior U ∪ interior Uᶜ := by
    intro t ht
    by_cases yes : t∈U
    · exact Or.inl (mem_interior_iff_mem_nhds.mpr ((motion t ht).mono fun _ m => yes.trans m))
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr ((motion t ht).mono fun s m (h : s∈U) => yes (h.trans m.symm)))
  have disj : Disjoint (interior U) (interior Uᶜ) := (disjoint_compl_right (α := Set ℝ)).mono interior_subset interior_subset
  rcases connected.subset_or_subset isOpen_interior isOpen_interior disj cover with left|right
  · exact (show q∈U from interior_subset (left hq))
  · exact (interior_subset (right hp) (AmbientIsotopic.refl _)).elim

theorem motion_on_connected {K : AnalyticKnot} {a : ℝ} {I : Set ℝ} (connected : IsPreconnected I)
    (motion : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, AmbientIsotopic (shortcut K a t) (shortcut K a s))
    {p q : ℝ} (hp : p∈I) (hq : q∈I) : AmbientIsotopic (shortcut K a p) (shortcut K a q) :=
  family_motion_on_connected (shortcut K a) connected motion hp hq

theorem oriented_physical_transition_with_choice (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (choose : AnchorChoice K skip) :
    ∃ a ∈ Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ p t q : ℝ,
      a<p ∧ p<t ∧ t<q ∧ q<a+1 ∧ contact K a t ∧
      (∀ u ∈ Ico p t, ¬contact K a u ∧ IsUnknot (shortcut K a u)) ∧
      (∀ u ∈ Ioc t q, ¬contact K a u ∧ ¬IsUnknot (shortcut K a u) ∧
        AmbientIsotopic (shortcut K a q) (shortcut K a u)) := by
  classical
  obtain ⟨bad,fin,st⟩ := generic_regular_motion K np
  obtain ⟨sweepA,ha,good,support,events⟩ := exposed_finite_sweep_with_choice K np (skip∪bad) (choose.union_countable fin.countable)
  obtain ⟨S,rfl⟩ := samples_of_finite_contacts K ha events
  obtain ⟨i,yes,no⟩ := first_loss (fun j => IsUnknot (shortcut K S.anchor (S.time j)))
    S.initial (fun h => knotted (S.terminal.mp h))
  let p := S.time i.castSucc
  let q := S.time i.succ
  have pq : p<q := S.ordered (Fin.castSucc_lt_succ (i := i))
  have pre := (S.inTurn i.castSucc).1
  have post := (S.inTurn i.succ).2
  have turn {u} (hu : u∈Icc p q) : u∈Ioo S.anchor (S.anchor+1) := ⟨pre.trans_le hu.1,hu.2.trans_lt post⟩
  have localMotion := st S.anchor ha (fun h => good (Or.inr h)) support
  have openHit {u} (hu : u∈Icc p q) (H : contact K S.anchor u) : u∈Ioo p q := by
    refine ⟨lt_of_le_of_ne hu.1 ?_,lt_of_le_of_ne hu.2 ?_⟩
    · intro e;exact S.regularSamples i.castSucc (show contact K S.anchor p from e.symm ▸ H)
    · intro e;exact S.regularSamples i.succ (show contact K S.anchor q from e ▸ H)
  obtain ⟨t,ht,hit⟩ : ∃ t ∈ Ioo p q, contact K S.anchor t := by
    by_contra missing
    have iso := motion_on_connected (K := K) (a := S.anchor) (I := Icc p q) isPreconnected_Icc
      (fun u hu => localMotion u (turn hu) (fun h => missing ⟨u,openHit hu h,h⟩))
      (left_mem_Icc.mpr pq.le) (right_mem_Icc.mpr pq.le)
    exact no (iso.symm.trans yes)
  have onlyHit {u} (hu : u∈Icc p q) (H : contact K S.anchor u) : u=t := S.isolated i ⟨openHit hu H,H⟩ ⟨ht,hit⟩
  have left {u} (hu : u∈Ico p t) : u∈Icc p q ∧ ¬contact K S.anchor u := by
    have inI : u∈Icc p q := ⟨hu.1,(hu.2.trans ht.2).le⟩
    exact ⟨inI,fun h => hu.2.ne (onlyHit inI h)⟩
  have right {u} (hu : u∈Ioc t q) : u∈Icc p q ∧ ¬contact K S.anchor u := by
    have inI : u∈Icc p q := ⟨(ht.1.trans hu.1).le,hu.2⟩
    exact ⟨inI,fun h => hu.1.ne' (onlyHit inI h)⟩
  refine ⟨S.anchor,ha,fun h => good (Or.inl h),support,p,t,q,pre,ht.1,ht.2,post,hit,?_,?_⟩
  · intro u hu
    have iso := motion_on_connected isPreconnected_Ico
      (fun v (hv : v∈Ico p t) => localMotion v (turn (left hv).1) (left hv).2) (left_mem_Ico.mpr ht.1) hu
    exact ⟨(left hu).2,iso.symm.trans yes⟩
  · intro u hu
    have iso := motion_on_connected isPreconnected_Ioc
      (fun v (hv : v∈Ioc t q) => localMotion v (turn (right hv).1) (right hv).2) (right_mem_Ioc.mpr ht.2) hu
    exact ⟨(right hu).2,fun h => no (iso.trans h),iso⟩

theorem oriented_physical_transition (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ p t q : ℝ,
      a<p ∧ p<t ∧ t<q ∧ q<a+1 ∧ contact K a t ∧
      (∀ u ∈ Ico p t, ¬contact K a u ∧ IsUnknot (shortcut K a u)) ∧
      (∀ u ∈ Ioc t q, ¬contact K a u ∧ ¬IsUnknot (shortcut K a u) ∧
        AmbientIsotopic (shortcut K a q) (shortcut K a u)) :=
  oriented_physical_transition_with_choice K np knotted skip (.of_countable K small)

theorem knotted_has_physical_transition (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ p t q : ℝ,
      a<p ∧ p<t ∧ t<q ∧ q<a+1 ∧ contact K a t ∧
      (∀ u ∈ Ico p t, ¬contact K a u ∧ IsUnknot (shortcut K a u)) ∧
      (∀ u ∈ Ioc t q, ¬contact K a u ∧ ¬IsUnknot (shortcut K a u) ∧
        AmbientIsotopic (shortcut K a q) (shortcut K a u)) :=
  oriented_physical_transition K (nonplanar_of_knotted K knotted) knotted skip small

theorem hexagon_of_oriented_witness (K : AnalyticKnot) (np : ¬LiesInPlane K)
    (knotted : ¬IsUnknot (range K.curve)) (bad : Set ℝ) (small : bad.Countable)
    (witness : ∀ a ∈ Ico (0:ℝ) 1, a∉bad → Exposed K a → ∀ p t q : ℝ,
      a<p → p<t → t<q → q<a+1 → contact K a t →
      (∀ u ∈ Ico p t, ¬contact K a u ∧ IsUnknot (shortcut K a u)) →
      (∀ u ∈ Ioc t q, ¬contact K a u ∧ ¬IsUnknot (shortcut K a u) ∧
        AmbientIsotopic (shortcut K a q) (shortcut K a u)) → HasTrefoilHexagon K) : HasTrefoilHexagon K := by
  obtain ⟨a,ha,good,sup,p,t,q,ap,pt,tq,qa,hit,l,r⟩ := oriented_physical_transition K np knotted bad small
  exact witness a ha good sup p t q ap pt tq qa hit l r

end Trefoil
