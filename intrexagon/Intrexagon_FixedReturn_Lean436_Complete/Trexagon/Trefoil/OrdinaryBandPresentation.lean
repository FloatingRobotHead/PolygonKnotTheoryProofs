import TrexagonCompat
import Trefoil.BandCompactification
import Trefoil.BandExteriorCylinder
import Trefoil.OrdinaryBandCollar

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section

private theorem rectangle_coordinates (J : (ℝ × ℂ) ≃ₜ Space) (B : Time × Time → Space)
    (rect : ∀ q : Time × Time, J (q.1.val,(q.2.val:ℂ))=B q) (p : ℝ × ℂ) :
    (J p∈range B ↔ p.1∈Icc (0:ℝ) 1 ∧ ∃ u : Time, p.2=(u.val:ℂ)) ∧
    (J p∈B '' {q | q.1=0 ∨ q.1=1} ↔ (p.1=0 ∨ p.1=1) ∧ ∃ u : Time, p.2=(u.val:ℂ)) := by
  constructor
  · constructor
    · rintro ⟨q,h⟩
      obtain rfl := J.injective ((rect q).trans h)
      exact ⟨q.1.property,q.2,rfl⟩
    · rintro ⟨z,u,hu⟩
      exact ⟨(⟨p.1,z⟩,u),(rect _).symm.trans (congrArg J (Prod.ext rfl hu.symm))⟩
  · constructor
    · rintro ⟨q,hq,h⟩
      obtain rfl := J.injective ((rect q).trans h)
      refine ⟨?_,q.2,rfl⟩
      exact hq.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro ⟨hz,u,hu⟩
      have z : p.1∈Icc (0:ℝ) 1 := by rcases hz with h|h <;> rw [h] <;> norm_num
      refine ⟨(⟨p.1,z⟩,u),hz.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h),?_⟩
      exact (rect _).symm.trans (congrArg J (Prod.ext rfl hu.symm))

theorem local_surgery_coordinates {S L : Set Space} {B : Time × Time → Space}
    (surgery : bandSmoothing B S=L) (J : (ℝ × ℂ) ≃ₜ Space) (U : Set (ℝ × ℂ))
    (rect : ∀ q : Time × Time, J (q.1.val,(q.2.val:ℂ))=B q)
    (rails : ∀ p∈U, J p∈S ↔ p.2=0 ∨ p.2=1) :
    ∀ p∈U, J p∈L ↔
      ((p.2=0 ∨ p.2=1) ∧ p.1∉Icc (0:ℝ) 1) ∨
      ((p.1=0 ∨ p.1=1) ∧ ∃ u : Time, p.2=(u.val:ℂ)) := by
  rintro p hp
  obtain ⟨whole,ends⟩ := rectangle_coordinates J B rect p
  rw [←surgery]
  change (J p∈S ∧ J p∉range B) ∨ J p∈B '' _ ↔ _
  rw [rails p hp,whole,ends]
  apply or_congr_left
  constructor
  · rintro ⟨side,h⟩
    refine ⟨side,fun hz => h ⟨hz,?_⟩⟩
    rcases side with zero|one
    · exact ⟨0,zero⟩
    · exact ⟨1,one⟩
  · exact fun h => ⟨h.1,fun member => h.2 member.1⟩

theorem exterior_neighborhood_of_surgery {S L : Set Space} {B : Time × Time → Space}
    (band : Continuous B) (surgery : bandSmoothing B S=L) {x : Space} (off : x∉range B) :
    ∃ V : Set Space, IsOpen V ∧ x∈V ∧ Disjoint V (range B) ∧ S ∩ V=L ∩ V := by
  refine ⟨(range B)ᶜ,(isCompact_range band).isClosed.isOpen_compl,off,disjoint_compl_left,?_⟩
  rw [←surgery]
  ext y
  constructor
  · rintro ⟨hy,hv⟩; exact ⟨.inl ⟨hy,hv⟩,hv⟩
  · rintro ⟨⟨hy,_⟩|⟨p,_,rfl⟩,hv⟩
    · exact ⟨hy,hv⟩
    · exact (hv (mem_range_self p)).elim

structure StandardBandSum (S : Set Space) (B : Time × Time → Space)
    (A : Bool → AddCircle (3:ℝ) → Space) (inside : Bool := false) : Prop where
  band_embedded : IsEmbedding B
  circles_embedded : ∀ e, IsEmbedding (A e)
  circles_disjoint : Disjoint (range (A false)) (range (A true))
  short_sides : ∀ e p, B p∈range (A e) ↔ p.1=MarkedCrossingChart.face e
  forward_surgery : bandSmoothing B S=range (A false) ∪ range (A true)
  inverse_surgery : bandSmoothing (B ∘ Prod.swap) (range (A false) ∪ range (A true))=S
  split : SphereSeparated (range (A inside)) (range (A (!inside)))
  unknot : IsUnknot S
  neighborhood : ∃ (J : (ℝ × ℂ) ≃ₜ Space) (U : Set (ℝ × ℂ)), IsOpen U ∧
    (∀ p : Time × Time, (p.1.val,(p.2.val:ℂ))∈U ∧ J (p.1.val,(p.2.val:ℂ))=B p) ∧
    (∀ p∈U, J p∈S ↔ p.2=0 ∨ p.2=1) ∧
    ∀ p∈U, J p∈range (A false) ∪ range (A true) ↔
      ((p.2=0 ∨ p.2=1) ∧ p.1∉Icc (0:ℝ) 1) ∨
      ((p.1=0 ∨ p.1=1) ∧ ∃ u : Time, p.2=(u.val:ℂ))

open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem split_in_three_sphere {A B : Set Space} (separated : SphereSeparated A B)
    (pole : AmbientThreeSphere) :
    let j := compactificationToSphere pole ∘ ((↑) : Space → OnePoint Space)
    ∃ (W : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (r : ℝ), 0<r ∧ W pole=pole ∧
      MapsTo W (j '' A) (j '' ball 0 r) ∧ MapsTo W (j '' B) (j '' closedBall 0 r)ᶜ := by
  let F := compactificationToSphere pole
  let j := F ∘ ((↑) : Space → OnePoint Space)
  obtain ⟨H,r,rp,left,right⟩ := separated
  let W := (F.symm.trans H.onePointCongr).trans F
  have acts (x : Space) : W (j x)=j (H x) := by
    change F (H.onePointCongr (F.symm (F _)))=_
    rw [F.symm_apply_apply]
    rfl
  have fixes : W pole=pole := by
    change F (H.onePointCongr (F.symm pole))=pole
    have atPole : F.symm pole=OnePoint.infty := F.injective (F.apply_symm_apply pole)
    rw [atPole]
    rfl
  refine ⟨W,r,rp,fixes,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨H x,left hx,(acts x).symm⟩
  · rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have same : y=H x := OnePoint.coe_injective (F.injective (eq.trans (acts x)))
    exact right hx (same ▸ hy)

theorem MarkedCrossingChart.labelled_band_sum_of_neighborhood {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (inside : Bool) :
    ∀ᶠ s in 𝓝[≠] E.b, (∃ (J : (ℝ × ℂ) ≃ₜ Space) (U : Set (ℝ × ℂ)),
      IsOpen U ∧ (∀ q : Time × Time, (q.1.val,(q.2.val:ℂ))∈U ∧
        J (q.1.val,(q.2.val:ℂ))=(C.box s ∘ chordBand (C.height s)) q) ∧
      ∀ p∈U, J p∈E.D.family s ↔ p.2=0 ∨ p.2=1) →
      IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s inside)) (range (C.smoothingCircle s (!inside))) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) inside := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.common_oriented_surgery,C.smoothingCircles_bandSurgery,
    C.local_tangle,(small.and C.smoothingCircles_trace).filter_mono nhdsWithin_le_nhds]
    with s common surg model h
  intro collar unk split
  obtain ⟨J,U,op,rect,rails⟩ := collar
  let B := C.box s ∘ chordBand (C.height s)
  let R (q : Time × Time) : ℝ × ℂ := (q.1.val,(q.2.val:ℂ))
  have emb : IsEmbedding B := (C.box s).isEmbedding.comp (chordBand_isEmbedding (nonzero_of_model model))
  have meets (q : Time × Time) : B q∈E.D.family s ↔ q.2=0 ∨ q.2=1 := by
    have atQ : J (R q)=B q := (rect q).2
    rw [←atQ,rails (R q) (rect q).1]
    constructor
    · intro side
      exact side.imp (fun eq => Subtype.ext (Complex.ofReal_injective eq))
        (fun eq => Subtype.ext (Complex.ofReal_injective eq))
    · intro side
      exact side.imp (fun eq => congrArg (fun u : Time => (u.val:ℂ)) eq)
        (fun eq => congrArg (fun u : Time => (u.val:ℂ)) eq)
  exact ⟨emb,fun e => (h.2.1 e).1,h.2.2,(common _ h.1).2.2,surg,
    surg ▸ (band_surgery_inverse emb.injective meets).2,split,unk,
    J,U,op,rect,rails,local_surgery_coordinates surg J U (fun q => (rect q).2) rails⟩

theorem MarkedCrossingChart.standard_band_sum_of_neighborhood {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, (∃ (J : (ℝ × ℂ) ≃ₜ Space) (U : Set (ℝ × ℂ)),
      IsOpen U ∧ (∀ q : Time × Time, (q.1.val,(q.2.val:ℂ))∈U ∧
        J (q.1.val,(q.2.val:ℂ))=(C.box s ∘ chordBand (C.height s)) q) ∧
      ∀ p∈U, J p∈E.D.family s ↔ p.2=0 ∨ p.2=1) →
      IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) :=
  C.labelled_band_sum_of_neighborhood false

theorem MarkedCrossingChart.labelled_band_sum_of_smooth_geometry {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) (inside : Bool) :
    ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s inside)) (range (C.smoothingCircle s (!inside))) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) inside := by
  filter_upwards [C.standard_band_neighborhood g,C.labelled_band_sum_of_neighborhood inside] with s collar assemble
  exact assemble collar

theorem MarkedCrossingChart.standard_band_sum_of_smooth_geometry {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) :=
  C.labelled_band_sum_of_smooth_geometry g false

theorem ordinary_window_standard_band_sum {K : AnalyticKnot} (E : OneHole.CrossingWindow K)
    (fan : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, ∀ᶠ s in 𝓝[≠] E.b,
      IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s false)) (range (C.smoothingCircle s true)) →
      StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s)) (C.smoothingCircle s) := by
  obtain ⟨C,g⟩ := marked_crossing_window_smooth_geometry E fan
  exact ⟨C,C.standard_band_sum_of_smooth_geometry g⟩

theorem unknot_status_of_standard_band_spheres {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) (fan : Slide.SourceFan K E.a E.b)
    (split : SphereSeparated (range (C.smoothingCircle E.b false)) (range (C.smoothingCircle E.b true)))
    (spheres : ∀ s, StandardBandSum (E.D.family s) (C.box s ∘ chordBand (C.height s))
      (C.smoothingCircle s) → Nonempty (TransverseBandSphere (C.box s) (C.height s) (E.D.family s))) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      (IsUnknot (E.D.family s) ↔ IsUnknot (E.D.family t)) := by
  apply OneHole.Extraction.unknot_iff_of_eventually_split_band_sphere C fan split
  filter_upwards [C.standard_band_sum_of_smooth_geometry g] with s verified
  intro unk _ _ _ separated
  exact spheres s (verified unk separated)

end
end Trefoil.Tangle
