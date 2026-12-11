import TrexagonCompat
import Trefoil.B07PhysicalFrame
import Trefoil.B07TrivialBand
import Trefoil.PhysicalB08

namespace TrexagonTransfer
open Set Filter Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open Trefoil.OneHole.Extraction.ProofBlocks MarkedCrossingChart
open scoped Topology
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
open private straightCoordinates strandExtension strandExtension_ne from Trefoil.OrdinaryBandCollar
open private strand_in_disk from CrossingBands

theorem physical_inset_neighborhood (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {k : ℝ} (nk : k≠0)
    (small : |k|<1/4) (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 →
      (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z)) (d : Time) (hd : 0<d) (sm : d.val<1/2) :
    RailNeighborhood S ((material k nk d sm).trans D) := by
  let M := material k nk d sm
  let U := {p : ℝ × ℂ | (M p).1∈Ioo (0:ℝ) 1 ∧ ‖(M p).2‖<1}
  have op : IsOpen U := (isOpen_Ioo.preimage (continuous_fst.comp M.continuous)).inter
    (isOpen_lt ((continuous_snd.comp M.continuous).norm) continuous_const)
  refine ⟨U,op,?_,?_⟩
  · intro q
    change (M (coord q)).1∈Ioo (0:ℝ) 1 ∧ ‖(M (coord q)).2‖<1
    rw [show M (coord q)=chordBand k (core d sm q) from material_on_square nk d sm q]
    obtain ⟨l,r⟩ := inset_bounds d (far d) (ordered sm) q.1
    have farLt : (far d).val<1 := by change 1-d.val<1; linarith [show 0<d.val from hd]
    refine ⟨⟨lt_of_lt_of_le (show 0<d.val from hd) l,lt_of_le_of_lt r farLt⟩,?_⟩
    change ‖(q.2.val:ℂ)*crossingStrand k (core d sm q).1‖<1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg q.2.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) q.2.property.2).trans_lt (strand_in_disk small _)
  · intro p hp
    have hz : (M p).1∈Ioo (0:ℝ) 1 := hp.1
    let z : Time := ⟨(M p).1,Ioo_subset_Icc_self hz⟩
    let v := strandExtension k z.val
    have st : crossingStrand k z=v := rfl
    have form : (M p).2=p.2*v := rfl
    have nz : v≠0 := strandExtension_ne nk _
    change D (M p)∈S ↔ _
    rw [show M p=(z.val,(M p).2) from rfl,trace z _ (le_of_lt hp.2),form,st]
    constructor
    · rintro (zero|one)
      · exact .inl ((mul_eq_zero.mp zero).resolve_right nz)
      · exact .inr (mul_right_cancel₀ nz (one.trans (one_mul v).symm))
    · rintro (h|h) <;> rw [h] <;> simp

noncomputable def InsetSpanSupplyFor (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (k : ℝ) (nk : k ≠ 0) : Prop :=
  ∀ (d : Time) (sm : d.val < 1/2) (A : Bool → CircleMap) (inside : Bool),
    let J := (material k nk d sm).trans D
    StandardBandSum S (J ∘ coord) A inside → RailNeighborhood S J →
    ∃ (W : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e) ⊆ side W r inside e) ∧
      Nonempty (Span (J ∘ coord) W r)

private theorem standard_sample_span (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    {k : ℝ} (cs : IsCompact S) (unk : IsUnknot S) (nk : k≠0) (small : |k|<1/4)
    (insets : InsetSpanSupplyFor D S k nk)
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (A : Bool → CircleMap) (i : Bool) (ea : ∀ e, IsEmbedding (A e))
    (surgery : bandSmoothing (D ∘ chordBand k) S=range (A false)∪range (A true))
    (tips : ∀ e, (D ∘ chordBand k) (face e,0)∈range (A e))
    (W : Space ≃ₜ Space) {r : ℝ} (rp : 0<r) (old : ∀ e, range (A e)⊆side W r i e) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e)⊆side V q i e) ∧ Nonempty (Span (D ∘ chordBand k) V q) := by
  let B := D ∘ chordBand k
  let J := (straightCoordinates k nk).trans D
  have rect (p) : J (coord p)=B p := rfl
  have eb := D.isEmbedding.comp (chordBand_isEmbedding nk)
  have disj := (side_disjoint W r i).mono (old false) (old true)
  obtain ⟨X,F⟩ := frame_from_surgery eb ea disj surgery tips (physical_band_trace D nk small trace)
  obtain ⟨d,hd,sm,wings⟩ := F.choose_inset (side W r i) (side_open W r i) old
  obtain ⟨A',emb,parts⟩ := F.inset_circles d hd
  have chosen (e) : range (A' e)⊆side W r i e := by
    rw [parts]
    exact (union_subset_union_right _ (image_mono (Set.sep_subset _ _))).trans (wings e)
  obtain ⟨surg,inv,feet⟩ := F.inset_surgery d hd sm A' parts
  let J' := (material k nk d sm).trans D
  have sq (p) : J' (coord p)=B (core d sm p) := rfl
  obtain ⟨U,op,sub,rails⟩ := physical_inset_neighborhood D nk small trace d hd sm
  have standard : StandardBandSum S (B ∘ core d sm) A' i :=
    ⟨eb.comp (core_embedding d sm),emb,(side_disjoint W r i).mono (chosen false) (chosen true),feet,
      surg,inv,split_sides.mpr ⟨W,r,rp,chosen⟩,unk,J',U,op,fun p => ⟨sub p,sq p⟩,rails,
      local_surgery_coordinates surg J' U sq rails⟩
  obtain ⟨R⟩ := F.reduction_of_presentation J rect cs.isClosed hd standard parts
  obtain ⟨V,q,lab,⟨P⟩⟩ := insets R.d R.small R.link i R.standard
    (physical_inset_neighborhood D nk small trace R.d R.pos R.small)
  obtain ⟨H,Q,sides,_,_⟩ := R.lift_span V q lab P
  exact ⟨H,q,sides,⟨Q⟩⟩

theorem physical_span_of_inset_supply (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {k : ℝ}
    (cs : IsCompact S) (unk : IsUnknot S) (nk : k≠0) (small : |k|<1/4)
    (insets : InsetSpanSupplyFor D S k nk)
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (f g : CircleMap) (ef : IsEmbedding f) (eg : IsEmbedding g)
    (surg : bandSmoothing (D ∘ chordBand k) S=range f∪range g)
    {W : Space ≃ₜ Space} {r : ℝ} (rp : 0<r) (ins : MapsTo W (range f) (ball 0 r))
    (out : MapsTo W (range g) (closedBall 0 r)ᶜ) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), MapsTo V (range f) (ball 0 q) ∧
      MapsTo V (range g) (closedBall 0 q)ᶜ ∧ Nonempty (Span (D ∘ chordBand k) V q) := by
  let B := D ∘ chordBand k
  have apart : Disjoint (range f) (range g) := disjoint_left.mpr fun _ hx hy => out hy (ball_subset_closedBall (ins hx))
  have first : B (0,0)∈S := (physical_band_trace D nk small trace (0,0)).mpr (.inl rfl)
  have ends := split_surgery_tip_labels (D.continuous.comp (chordBand_isEmbedding nk).continuous)
    (unknot_preconnected unk) first surg (isCompact_range ef.continuous).isClosed (isCompact_range eg.continuous).isClosed
    apart (range_nonempty _) (range_nonempty _)
  obtain left|right := ends
  · let A (e : Bool) : CircleMap := if e then f else g
    have ea (e) : IsEmbedding (A e) := by cases e <;> first | exact ef | exact eg
    have feet (e) : B (face e,0)∈range (A e) := by cases e <;> first | exact left.2 | exact left.1
    have lab (e) : range (A e)⊆side W r true e := by cases e <;> first | exact out | exact ins
    obtain ⟨V,q,sides,P⟩ := standard_sample_span D cs unk nk small insets trace A true ea
      (surg.trans (union_comm _ _)) feet W rp lab
    exact ⟨V,q,sides true,sides false,P⟩
  · let A (e : Bool) : CircleMap := if e then g else f
    have ea (e) : IsEmbedding (A e) := by cases e <;> first | exact ef | exact eg
    have feet (e) : B (face e,0)∈range (A e) := by cases e <;> first | exact right.2 | exact right.1
    have lab (e) : range (A e)⊆side W r false e := by cases e <;> first | exact out | exact ins
    obtain ⟨V,q,sides,P⟩ := standard_sample_span D cs unk nk small insets trace A false ea surg feet W rp lab
    exact ⟨V,q,sides false,sides true,P⟩

theorem physical_span_of_B07 (b07 : B07SpanSupply) (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {k : ℝ}
    (cs : IsCompact S) (unk : IsUnknot S) (nk : k≠0) (small : |k|<1/4)
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (f g : CircleMap) (ef : IsEmbedding f) (eg : IsEmbedding g)
    (surg : bandSmoothing (D ∘ chordBand k) S=range f∪range g)
    {W : Space ≃ₜ Space} {r : ℝ} (rp : 0<r) (ins : MapsTo W (range f) (ball 0 r))
    (out : MapsTo W (range g) (closedBall 0 r)ᶜ) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), MapsTo V (range f) (ball 0 q) ∧
      MapsTo V (range g) (closedBall 0 q)ᶜ ∧ Nonempty (Span (D ∘ chordBand k) V q) := by
  apply physical_span_of_inset_supply D cs unk nk small _ trace f g ef eg surg rp ins out
  intro d sm A inside
  dsimp only
  exact b07 _ S A inside

theorem physical_topological_spans_of_B07 (b07 : B07SpanSupply) : SplitResolutionTopologicalSpans := by
  intro D S k cs unk nk small trace split
  obtain ⟨W,r,rp,f,g,ef,eg,surg,ins,out⟩ := split
  obtain ⟨V,q,fin,gout,P⟩ := physical_span_of_B07 b07 D cs unk nk small trace f g ef eg surg rp ins out
  exact ⟨V,q,⟨f,g,ef,eg,surg,fin,gout⟩,P⟩

theorem manuscript_of_B07 (b07 : B07SpanSupply) : Manuscript.ManuscriptClaim :=
  manuscript_of_topological_resolution_spans (physical_topological_spans_of_B07 b07)

theorem manuscript_of_spherical_trivial_band (classicalBand : SphericalTrivialBand) : Manuscript.ManuscriptClaim :=
  manuscript_of_B07 (b07_of_spherical_trivial_band classicalBand)

end
end TrexagonTransfer
