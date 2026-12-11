import TrexagonCompat
import CrossingBands

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

noncomputable def bandSmoothing {X : Type*} (B : Time × Time → X) (K : Set X) : Set X :=
  (K \ range B) ∪ B '' {p | p.1 = 0 ∨ p.1 = 1}

theorem band_surgery_inverse {X : Type*} {B : Time × Time → X} (inj : Function.Injective B)
    {K : Set X} (meets : ∀ p : Time × Time, B p ∈ K ↔ p.2=0 ∨ p.2=1) :
    (∀ p : Time × Time, B p ∈ bandSmoothing B K ↔ p.1=0 ∨ p.1=1) ∧
      bandSmoothing (B ∘ Prod.swap) (bandSmoothing B K) = K := by
  have ran : range (B ∘ Prod.swap) = range B := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩; exact ⟨p.swap,rfl⟩
    · rintro ⟨⟨u,v⟩,rfl⟩; exact ⟨(v,u),rfl⟩
  constructor
  · intro p
    constructor
    · rintro (outside|⟨q,hq,eq⟩)
      · exact (outside.2 ⟨p,rfl⟩).elim
      · exact inj eq ▸ hq
    · exact fun h => Or.inr ⟨p,h,rfl⟩
  · ext x
    change (x ∈ bandSmoothing B K ∧ x ∉ range (B ∘ Prod.swap)) ∨
      x ∈ (B ∘ Prod.swap) '' _ ↔ x ∈ K
    rw [ran]
    constructor
    · rintro (⟨(outside|⟨p,_,rfl⟩),out⟩|⟨p,hp,rfl⟩)
      · exact outside.1
      · exact (out ⟨p,rfl⟩).elim
      · exact (meets p.swap).2 hp
    · intro hx
      by_cases h : x ∈ range B
      · obtain ⟨⟨u,v⟩,rfl⟩ := h
        exact Or.inr ⟨(v,u),(meets (u,v)).1 hx,rfl⟩
      · exact Or.inl ⟨Or.inl ⟨hx,h⟩,h⟩

theorem inverse_bands_at_loss {K : AnalyticKnot} (E : OneHole.Event K) :
    ∃ i ∈ E.D.sites, E.b ∈ secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
    ∃ (left right : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (h : C(ℝ,ℝ)),
      left∈Ioo E.p E.b ∧ right∈Ioo E.b E.q ∧
      IsUnknot (E.D.family left) ∧ ¬IsUnknot (E.D.family right) ∧
      (∀ s ∈ ({left,right}:Set ℝ),
        let B := box s ∘ chordBand (h s)
        let S := bandSmoothing B (E.D.family s)
        Topology.IsEmbedding B ∧ OrientedBandRails K E.a (E.D.cut i).1 (E.D.cut i).2 s B ∧
        (∀ p : Time × Time, B p ∈ E.D.family s ↔ p.2=0 ∨ p.2=1) ∧
        (∀ p : Time × Time, B p ∈ S ↔ p.1=0 ∨ p.1=1) ∧
        bandSmoothing (B ∘ Prod.swap) S = E.D.family s) ∧
      (∀ u : Time, chordBand (h left) (0,u) = chordBand (h right) (0,u) ∧
        chordBand (h left) (1,u) = chordBand (h right) (1,u)) ∧
      ∃ L : C(Time,ℂ), L 0=0 ∧ L 1=2 * Real.pi * Complex.I ∧
        ∀ z u : Time, Complex.exp (L z)*(chordBand (h left) (z,u)).2=(chordBand (h right) (z,u)).2 := by
  obtain ⟨i,hi,ev,x,y,box,h,hx,hy,ux,ny,bands,twist⟩ := oriented_band_pair_at_loss E
  refine ⟨i,hi,ev,x,y,box,h,hx,hy,ux,ny,?_,chordBand_short_edges _ _,twist⟩
  intro s hs
  obtain ⟨embedded,rails,hit⟩ := bands s hs
  exact ⟨embedded,rails,hit,band_surgery_inverse embedded.injective hit⟩

end Trefoil.Tangle
