import TrexagonCompat
import Trefoil.B07ComplementaryArc
import Trefoil.SplitBandEndpointLabels
import TransferInterface

namespace TrexagonTransfer
open Set Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
open private choose_closed_side from Trefoil.SplitBandEndpointLabels
open private strand_in_disk nonvanishing_strand from CrossingBands

private theorem exterior_of_cap (A : CircleMap) (cap : Time → Space) (ac : IsEmbedding A)
    (ec : IsEmbedding cap) (sub : range cap⊆range A) :
    ∃ X : Time → Space, IsEmbedding X ∧ X 0=cap 1 ∧ X 1=cap 0 ∧
      range A=range X∪range cap ∧ ∀ s t, X s=cap t → (s=0 ∧ t=1) ∨ (s=1 ∧ t=0) := by
  let h (t : Time) := ac.toHomeomorph.symm ⟨cap t,sub (mem_range_self t)⟩
  have on (t : Time) : A (h t)=cap t := congrArg Subtype.val (ac.toHomeomorph.apply_symm_apply _)
  have eq : A ∘ h=cap := funext on
  have eh : IsEmbedding h := ac.of_comp_iff.mp (eq ▸ ec)
  obtain ⟨g,eg,first,last,cover,apart⟩ := complementary_circle_arc h eh
  refine ⟨A ∘ g,ac.comp eg,(congrArg A first).trans (on 1),(congrArg A last).trans (on 0),?_,?_⟩
  · rw [←eq,range_comp,range_comp,←image_union,cover,image_univ]
  · intro s t hit
    exact apart s t (ac.injective (hit.trans (on t).symm))

theorem physical_band_trace (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {k : ℝ} (nk : k≠0)
    (small : |k|<1/4) (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 →
      (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z)) (p : Time × Time) :
    (D ∘ chordBand k) p∈S ↔ p.2=0 ∨ p.2=1 := by
  let v := crossingStrand k p.1
  have nz : v≠0 := nonvanishing_strand nk p.1
  have bound : ‖(p.2.val:ℂ)*v‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.2.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.2.property.2).trans (strand_in_disk small p.1).le
  change D (p.1.val,(p.2.val:ℂ)*v)∈S ↔ _
  rw [trace _ _ bound]
  constructor
  · rintro (zero|one)
    · exact .inl (Subtype.ext (Complex.ofReal_injective ((mul_eq_zero.mp zero).resolve_right nz)))
    · exact .inr (Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ nz (one.trans (one_mul v).symm))))
  · rintro (eq|eq) <;> rw [eq] <;> simp [v]

private theorem assign_short_sides {B : Time × Time → Space} (eb : IsEmbedding B)
    {A : Bool → CircleMap} (ea : ∀ e, IsEmbedding (A e)) (disj : Disjoint (range (A false)) (range (A true)))
    {S : Set Space} (surg : bandSmoothing B S=range (A false)∪range (A true))
    (tips : ∀ e, B (face e,0)∈range (A e)) : ∀ e p, B p∈range (A e) ↔ p.1=face e := by
  have closed (e) := (isCompact_range (ea e).continuous).isClosed
  have apart (e : Bool) : Disjoint (range (A e)) (range (A (!e))) := by cases e <;> first | exact disj | exact disj.symm
  have whole (e : Bool) (u : Time) : B (face e,u)∈range (A e) := by
    let cap (v : Time) := B (face e,v)
    have cover : range cap⊆range (A e) ∪ range (A (!e)) := by
      rintro _ ⟨v,rfl⟩
      have m : cap v∈bandSmoothing B S := .inr ⟨(face e,v),by cases e <;> simp [face],rfl⟩
      rw [surg] at m
      cases e <;> first | exact m | exact m.elim Or.inr Or.inl
    rcases choose_closed_side (isPreconnected_range (eb.continuous.comp (continuous_const.prodMk continuous_id)))
      (closed e) (closed (!e)) (apart e) cover with yes|no
    · exact yes (mem_range_self u)
    · exact (disjoint_left.mp (apart e) (tips e) (no (mem_range_self 0))).elim
  intro e p
  constructor
  · intro hp
    have hit : B p∈bandSmoothing B S := by rw [surg]; cases e <;> first | exact .inl hp | exact .inr hp
    rcases hit with away|⟨q,atEnd,eq⟩
    · exact (away.2 (mem_range_self p)).elim
    have same := eb.injective eq
    subst q
    have isEnd : p.1=face e ∨ p.1=face (!e) := by cases e <;> first | exact atEnd | exact atEnd.symm
    apply isEnd.resolve_right
    intro other
    exact disjoint_left.mp (apart e) hp (show B p∈range (A (!e)) from
      (congrArg B (show p=(face (!e),p.2) from Prod.ext other rfl)).symm ▸ whole (!e) p.2)
  · intro eq
    exact (congrArg B (show p=(face e,p.2) from Prod.ext eq rfl)).symm ▸ whole e p.2

theorem frame_from_surgery {B : Time × Time → Space} {A : Bool → CircleMap} {S : Set Space}
    (eb : IsEmbedding B) (ea : ∀ e, IsEmbedding (A e)) (disj : Disjoint (range (A false)) (range (A true)))
    (surg : bandSmoothing B S=range (A false)∪range (A true)) (tips : ∀ e, B (face e,0)∈range (A e))
    (trace : ∀ p, B p∈S ↔ p.2=0 ∨ p.2=1) : ∃ X, Frame S B A X := by
  let cap (e : Bool) (t : Time) := B (face e,t)
  have ends := assign_short_sides eb ea disj surg tips
  have ec (e) : IsEmbedding (cap e) := eb.comp ((continuous_const.prodMk continuous_id).isClosedEmbedding
    (fun _ _ eq => congrArg Prod.snd eq)).isEmbedding
  have sub (e) : range (cap e)⊆range (A e) := by rintro _ ⟨t,rfl⟩; exact (ends e _).2 rfl
  choose X ex start finish parts apart using fun e => exterior_of_cap (A e) (cap e) (ea e) (ec e) (sub e)
  have incident (e) (p) : B p∈range (X e) ↔ p.1=face e ∧ (p.2=0 ∨ p.2=1) := by
    constructor
    · rintro ⟨s,eq⟩
      have faceEq := (ends e p).mp ((parts e).symm ▸ Or.inl (⟨s,eq⟩ : B p∈range (X e)))
      have oncap : X e s=cap e p.2 := eq.trans (congrArg B (Prod.ext faceEq (rfl : p.2=p.2)))
      exact ⟨faceEq,(apart e _ _ oncap).elim (fun q => .inr q.2) (fun q => .inl q.2)⟩
    · rintro ⟨hf,hu|hu⟩
      · exact ⟨1,(finish e).trans (congrArg B (Prod.ext hf.symm hu.symm))⟩
      · exact ⟨0,(start e).trans (congrArg B (Prod.ext hf.symm hu.symm))⟩
  refine ⟨X,⟨eb,ex,start,finish,trace,incident,?_,?_,parts⟩⟩
  · intro e x hx
    by_cases onBand : x∈range B
    · obtain ⟨p,rfl⟩ := onBand
      exact (trace p).mpr ((incident e p).mp hx).2
    · have m : x∈range (A e) := (parts e).symm ▸ Or.inl hx
      have hit : x∈bandSmoothing B S := by rw [surg]; cases e <;> first | exact .inl m | exact .inr m
      exact hit.elim (fun h => h.1) (fun ⟨q,_,eq⟩ => (onBand ⟨q,eq⟩).elim)
  · intro x hx off
    have m : x∈bandSmoothing B S := .inl ⟨hx,off⟩
    rw [surg] at m
    have piece (e) (mem : x∈range (A e)) : x∈range (X e) := ((parts e) ▸ mem).resolve_right
      (fun ⟨t,eq⟩ => off ⟨(face e,t),eq⟩)
    exact m.elim (fun h => ⟨false,piece false h⟩) (fun h => ⟨true,piece true h⟩)

end
end TrexagonTransfer
