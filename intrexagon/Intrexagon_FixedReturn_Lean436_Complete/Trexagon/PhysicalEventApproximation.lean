import TrexagonCompat
import TransferProgress
import Trefoil.CrossingWindow

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

noncomputable def physicalSites (K : AnalyticKnot) (a t : ℝ) : Set ℝ :=
  {u ∈ Ioo a t | ∃ z ∈ Ioo (0:ℝ) 1, K.curve u = edge (K.curve a) (K.curve t) z}

private theorem finite_physicalSites (K : AnalyticKnot) (a t : ℝ) :
    (physicalSites K a t).Finite := by
  apply (finite_line_hits K (K.curve a) (K.curve t-K.curve a) a t).subset
  rintro u ⟨hu,z,_,eq⟩
  refine ⟨Ioo_subset_Icc_self hu,z,?_⟩
  rw [eq]; dsimp [edge]; module

structure LocalizedLoss (K : AnalyticKnot) (a t i ε : ℝ) (E : CrossingWindow K) : Prop where
  anchor : E.a = a
  bracket : t-ε < E.L ∧ E.L < t ∧ t < E.R ∧ E.R < t+ε
  regular : E.b ≠ t ∧ ¬contact K a E.b
  before : ∀ s ∈ Ico E.L t, ¬contact K a s ∧ IsUnknot (shortcut K a s)
  after : ∀ s ∈ Ioc t E.R, ¬contact K a s ∧ ¬IsUnknot (shortcut K a s)
  support : ∀ j, E.D.room j ⊆ ball (K.curve j) ε
  sites : ∀ j, j ∈ E.D.sites ↔ j ∈ physicalSites K a t
  active : i ∈ E.D.sites ∧ E.b ∈ secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R

theorem LocalizedLoss.mono {K : AnalyticKnot} {a t i ε δ : ℝ} {E : CrossingWindow K}
    (h : LocalizedLoss K a t i ε E) (le : ε ≤ δ) : LocalizedLoss K a t i δ E where
  anchor := h.anchor
  bracket := ⟨(sub_le_sub_left le t).trans_lt h.bracket.1,h.bracket.2.1,
    h.bracket.2.2.1,h.bracket.2.2.2.trans_le (add_le_add_right le _)⟩
  regular := h.regular
  before := h.before
  after := h.after
  support := fun j => (h.support j).trans (ball_subset_ball le)
  sites := h.sites
  active := h.active

private theorem fixed_site_of_finite {ι : Type*} {S : Set ι} (finite : S.Finite)
    {P : ι → ℝ → Prop} (mono : ∀ i {e d}, e ≤ d → P i e → P i d) :
    (∀ e > (0:ℝ), ∃ i ∈ S, P i e) → ∃ i ∈ S, ∀ e > (0:ℝ), P i e := by
  classical
  induction S, finite using Set.Finite.induction_on with
  | empty =>
    intro cover
    obtain ⟨i,hi,_⟩ := cover 1 one_pos
    exact False.elim hi
  | @insert i S _ _ ih =>
    intro cover
    by_cases all : ∀ e > (0:ℝ), P i e
    · exact ⟨i,mem_insert i S,all⟩
    push_neg at all
    obtain ⟨d,dp,bad⟩ := all
    have smaller : ∀ e > (0:ℝ), ∃ j ∈ S, P j e := by
      intro e ep
      obtain ⟨j,mem,h⟩ := cover (min e d) (lt_min ep dp)
      rcases mem_insert_iff.mp mem with eq|old
      · subst j; exact False.elim (bad (mono i (min_le_right ..) h))
      · exact ⟨j,old,mono j (min_le_left ..) h⟩
    obtain ⟨j,mem,h⟩ := ih smaller
    exact ⟨j,mem_insert_of_mem i mem,h⟩

theorem original_contact_with_fixed_active_site_with_choice (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (choose : AnchorChoice K skip) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧ ∃ t, contact K a t ∧
      ∃ i ∈ physicalSites K a t, ∀ ε > (0:ℝ), ∃ E : Event K, LocalizedLoss K a t i ε E := by
  have np := nonplanar_of_knotted K knotted
  obtain ⟨bad,fin,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  obtain ⟨a,ha,good,sup,p,t,q,ap,pt,tq,qa,hit,left,right⟩ :=
    oriented_physical_transition_with_choice K np knotted (skip ∪ bad) (choose.union_countable fin.countable)
  refine ⟨a,ha,fun m => good (Or.inl m),sup,t,hit,?_⟩
  apply fixed_site_of_finite (finite_physicalSites K a t)
    (P := fun i ε => ∃ E : Event K, LocalizedLoss K a t i ε E)
    (fun _ _ _ le ⟨E,h⟩ => ⟨E,h.mono le⟩)
  intro ε hε
  obtain ⟨p',ll,lt⟩ := nonempty_Ioo.mpr (max_lt pt (show t-ε<t by linarith))
  obtain ⟨R,tR,rr⟩ := nonempty_Ioo.mpr (lt_min tq (show t<t+ε by linarith))
  have pp := (le_max_left ..).trans_lt ll
  have lo := (le_max_right ..).trans_lt ll
  have Rq := rr.trans_le (min_le_left ..)
  have hi := rr.trans_le (min_le_right ..)
  have Ra := Rq.trans qa
  obtain ⟨L,hL,D,room,sites⟩ := resolve_physical_event_localized K np ha lt tR Ra hit
    (fun s hs => (left s ⟨pp.le.trans hs.1,hs.2⟩).1)
    (fun s hs => (right s ⟨hs.1,hs.2.trans Rq.le⟩).1) ε hε
  have aL := (ap.trans pp).trans hL.1
  have LR := hL.2.trans tR
  have fan (b) (hb : b∈Icc L R) : Nonempty (Slide.SourceFan K a b) := by
    have turn : b∈Ioo a (a+1) := ⟨aL.trans_le hb.1,hb.2.trans_lt Ra⟩
    apply Slide.sourceFan_exists K ha turn sup
    by_cases h : endpointTangent K a b
    · exact jets a ha (fun m => good (Or.inr m)) b turn h
    · exact Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K ha turn) h
  have inside : D.events ⊆ Ioo L R := by
    intro b e; obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp e; exact D.interiorTimes i hi h
  have lh := left L ⟨(pp.trans hL.1).le,hL.2⟩
  have rh := right R ⟨tR,Rq.le⟩
  obtain ⟨b,ev,P,Q,LP,Pb,bQ,QR,only,yes,no⟩ := first_ordinary_loss LR D.family
    D.events_finite inside (fun b hb reg => D.regular_motion ha Ra hb (fan b hb).some reg)
    (D.left.symm.trans lh.2) (fun h => rh.2.1 (D.right.trans h))
  let E : Event K := ⟨a,L,R,b,P,Q,D,ha,⟨aL,LP,Pb,bQ,QR,Ra⟩,ev,only,yes,no,
    D.punctured_motion ha Ra ev (fan b (Ioo_subset_Icc_self (inside ev))).some⟩
  obtain ⟨i,ii,ei⟩ := mem_iUnion₂.mp ev
  have orig := D.originalRegularAtEvents i ii b ei
  refine ⟨i,(sites i).mp ii,E,rfl,⟨lo.trans hL.1,hL.2,tR,hi⟩,
    ⟨fun eq => orig ((show b=t from eq).symm ▸ hit),orig⟩,
    fun s hs => left s ⟨(pp.trans hL.1).le.trans hs.1,hs.2⟩,
    fun s hs => ⟨(right s ⟨hs.1,hs.2.trans Rq.le⟩).1,(right s ⟨hs.1,hs.2.trans Rq.le⟩).2.1⟩,room,sites,⟨ii,ei⟩⟩

theorem original_contact_with_fixed_active_site (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a ∉ skip ∧ Exposed K a ∧ ∃ t, contact K a t ∧
      ∃ i ∈ physicalSites K a t, ∀ ε > (0:ℝ), ∃ E : Event K, LocalizedLoss K a t i ε E :=
  original_contact_with_fixed_active_site_with_choice K knotted skip (.of_countable K small)

theorem original_contact_and_nearby_resolutions (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a ∈ Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ t, contact K a t ∧
      ∀ ε > (0:ℝ), ∃ E : Event K, E.a=a ∧ t-ε<E.L ∧ E.L<t ∧ t<E.R ∧ E.R<t+ε ∧
        E.b≠t ∧ ¬contact K a E.b ∧
        (∀ s∈Ico E.L t, ¬contact K a s ∧ IsUnknot (shortcut K a s)) ∧
        (∀ s∈Ioc t E.R, ¬contact K a s ∧ ¬IsUnknot (shortcut K a s)) := by

  obtain ⟨a,ha,avoid,sup,t,physical,i,_,windows⟩ :=
    original_contact_with_fixed_active_site K knotted skip small
  refine ⟨a,ha,avoid,sup,t,physical,?_⟩
  intro ε ep
  obtain ⟨E,h⟩ := windows ε ep
  exact ⟨E,h.anchor,h.bracket.1,h.bracket.2.1,h.bracket.2.2.1,h.bracket.2.2.2,
    h.regular.1,h.regular.2,h.before,h.after⟩
end Trefoil.OneHole.Extraction
