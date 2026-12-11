import Intrexagon.FixedReturn.OrderedChords
import IntrexagonContactWindows436

/-!
# Preparing protection for every earlier unsupported chord

The contact windows and a positive source budget are fixed before choosing
the nearby return or any chord endpoints.  Unsupported original windows
supply actual transverse chords.  The proved contact-order theorem then
orders each earlier selected contact before every contact in the later arc.
Compact cone stability consequently protects the literal union of previous
chords, including the full closed late corner triangle.

No clearance of the previous chords is assumed in the final theorem.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section

/-- A supporting plane contains the fixed return and puts the entire
original source window in one of its closed half-spaces. -/
def SupportedWindow (K : AnalyticKnot) (a f l r : ℝ) : Prop :=
  ∃ H : Space →L[ℝ] ℝ, H ≠ 0 ∧ H (K.curve f) = H (K.curve a) ∧
    ∀ s ∈ Icc l r, H (K.curve a) ≤ H (K.curve s)

/-- Absence of a supporting plane gives a proper chord with original
interior endpoints and transversality at both endpoints. -/
theorem available_of_unsupported_window
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K)
    (ρ : Space →L[ℝ] ℝ) (P : Space →L[ℝ] ℂ)
    (chart : Function.Bijective (fun x => (ρ x,P x)))
    {a f l r : ℝ} (lr : l<r) (regular : ¬contact K a f)
    (positive : ∀s∈Icc l r, 0<ρ (K.curve s-K.curve a))
    (before : ∀s∈Icc l r, ρ (K.curve s-K.curve a)<ρ (K.curve f-K.curve a))
    (strict : a<l ∧ r<f) (unsupported : ¬SupportedWindow K a f l r) :
    _root_.Intrexagon.ContactOrder.Available K (K.curve a) (K.curve f) l r := by
  by_contra unavailable
  have outside : _root_.Intrexagon.ContactOrder.radialProjection ρ P (K.curve a) (K.curve f) ∉
      interior (convexHull ℝ
        ((fun s => _root_.Intrexagon.ContactOrder.radialProjection ρ P (K.curve a) (K.curve s)) ''
          Icc l r)) := fun inside => unavailable
    (_root_.Intrexagon.ContactOrder.available_of_hull_at_regular_return K ρ P chart.1 lr regular
      positive before inside strict)
  have full := Intrexagon.Availability.projected_knot_hull_interior_nonempty
    K nonplanar ρ P chart.2 lr positive
  have terminalPositive : 0<ρ (K.curve f-K.curve a) :=
    (positive l (left_mem_Icc.mpr lr.le)).trans (before l (left_mem_Icc.mpr lr.le))
  obtain ⟨H,nonzero,returnPlane,side⟩ :=
    Intrexagon.Availability.supporting_plane_of_not_mem_projected_hull
      ρ P chart.2 (A:=K.curve a) (D:=K.curve f) (S:=K.curve '' Icc l r)
      terminalPositive (by rintro _ ⟨s,hs,rfl⟩; exact positive s hs)
      (by simpa only [image_image,Function.comp_def] using full)
      (by simpa only [_root_.Intrexagon.ContactOrder.radialProjection,image_image,
        Function.comp_def] using outside)
  exact unsupported ⟨H,nonzero,returnPlane,fun s hs => side _ ⟨s,hs,rfl⟩⟩

/-- Two station comparisons include every proper return contact of the
whole late original arc, not only the selected windows. -/
theorem station_order_before_late_contacts
    (K : AnalyticKnot) {a t i j : ℝ} (short : t<a+1)
    (x : ℝ → ℝ)
    (positions : ∀p∈physicalSites K a t, x p∈Ioo (0:ℝ) 1 ∧
      K.curve p=edge (K.curve a) (K.curve t) (x p))
    (hi : i∈physicalSites K a t) (hj : j∈physicalSites K a t)
    (first : x i<x j)
    (later : ∀k∈physicalSites K a t, j<k → x i<x k) :
    Intrexagon.BeforeLateContacts K a t i j := by
  have distinct := curve_distinct_short K (hj.1.1.trans hj.1.2) short
  have injective : Function.Injective (edge (K.curve a) (K.curve t)) := by
    intro u v eq
    have zero : (u-v) • (K.curve t-K.curve a)=0 := by
      calc
        _ = edge (K.curve a) (K.curve t) u-edge (K.curve a) (K.curve t) v := by
          unfold edge
          module
        _ = 0 := by rw [eq,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr distinct))
  refine ⟨x i,(positions i hi).1,(positions i hi).2,?_⟩
  intro s hs z hz hit
  have beforeTerminal : s<t := by
    apply lt_of_le_of_ne hs.2
    intro eq
    subst s
    have z1 : z=1 := injective (by simpa [edge] using hit.symm)
    exact hz.2.ne z1
  have physical : s∈physicalSites K a t :=
    ⟨⟨hj.1.1.trans_le hs.1,beforeTerminal⟩,z,hz,hit⟩
  have station : z=x s := injective (hit.symm.trans (positions s physical).2)
  rw [station]
  rcases hs.1.eq_or_lt with same|after
  · simpa only [←same] using first
  · exact later s physical after

/-- The manuscript's order conclusion follows for any two unsupported
windows at the fixed nearby return.  The auxiliary return change occurs
only in the proof of the order theorem. -/
theorem unsupported_windows_before_late_contacts
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K) (noHex : ¬HasTrefoilHexagon K)
    {a t f i j : ℝ} (C : Intrexagon.ContactWindows K a t)
    (short : t<a+1) (near : |f-t|<C.terminalRadius)
    (regular : ¬contact K a f)
    (countable : (Intrexagon.obstructedSecants K f).Countable)
    (hi : i∈physicalSites K a t) (hj : j∈physicalSites K a t) (ij : i<j)
    (unsupportedI : ¬SupportedWindow K a f (i-C.radius) (i+C.radius))
    (unsupportedJ : ¬SupportedWindow K a f (j-C.radius) (j+C.radius)) :
    Intrexagon.BeforeLateContacts K a t i j := by
  have nearData := C.nearReturn f near
  have window (p : ℝ) (hp : p∈physicalSites K a t) :
      a<p-C.radius ∧ p-C.radius<p ∧ p<p+C.radius ∧ p+C.radius<f :=
    ⟨(C.bounds p hp).1,sub_lt_self _ C.positiveRadius,
      lt_add_of_pos_right _ C.positiveRadius,(nearData.2.2 p hp).1⟩
  have available (p : ℝ) (hp : p∈physicalSites K a t)
      (unsupported : ¬SupportedWindow K a f (p-C.radius) (p+C.radius)) :
      _root_.Intrexagon.ContactOrder.Available K (K.curve a) (K.curve f)
        (p-C.radius) (p+C.radius) :=
    available_of_unsupported_window K nonplanar C.depth C.screen C.chart
      ((window p hp).2.1.trans (window p hp).2.2.1) regular (C.positive p hp)
      (nearData.2.2 p hp).2 ⟨(window p hp).1,(window p hp).2.2.2⟩ unsupported
  let x (p : ℝ) := C.depth (K.curve p-K.curve a)
  have positions (p : ℝ) (hp : p∈physicalSites K a t) :
      x p∈Ioo (0:ℝ) 1 ∧ K.curve p=edge (K.curve a) (K.curve t) (x p) :=
    Intrexagon.physical_station_in_chart C.depth C.normalized hp
  obtain ⟨first,later⟩ := _root_.Intrexagon.ContactOrder.available_contacts_order
    K nonplanar noHex C.depth C.screen C.chart nearData.1.2
    (physicalSites K a t) (fun p => (p-C.radius,p+C.radius)) x positions window
    (fun p hp q hq pq => (C.sourceOrder p hp q hq pq).le)
    C.positive (fun p hp => (nearData.2.2 p hp).2) C.depthOrder countable
    hi hj ij (available i hi unsupportedI) (available j hj unsupportedJ)
  exact station_order_before_late_contacts K short x positions hi hj first later

/-- A single budget works simultaneously for every physical-contact pair
whose station order protects the late original arc.  It is fixed before
the nearby terminal, crossing point, or spectator set is supplied. -/
theorem common_fixed_return_cone_budget
    (K : AnalyticKnot) {a t : ℝ} (exposed : Exposed K a) (short : t<a+1) :
    ∃ δ>0, ∀i∈physicalSites K a t, ∀j∈physicalSites K a t,
      Intrexagon.BeforeLateContacts K a t i j →
      ∀ (r f : ℝ) (P : Space) (J : Set Space),
        |r-j|<δ → |f-t|<δ → dist P (K.curve j)≤δ →
        J⊆AlignedCut.balls δ {K.curve i} →
        Disjoint (AlignedCut.sweep (K.curve f)
          (K.curve '' Icc r f ∪ triangleDisk P (K.curve f) (K.curve r))) J := by
  have finite := finite_physicalSites K a t
  have each (i : ℝ) (_hi : i∈physicalSites K a t) (j : ℝ)
      (hj : j∈physicalSites K a t) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, Intrexagon.BeforeLateContacts K a t i j →
        ∀ (r f : ℝ) (P : Space) (J : Set Space),
          |r-j|<δ → |f-t|<δ → dist P (K.curve j)≤δ →
          J⊆AlignedCut.balls δ {K.curve i} →
          Disjoint (AlignedCut.sweep (K.curve f)
            (K.curve '' Icc r f ∪ triangleDisk P (K.curve f) (K.curve r))) J := by
    by_cases ordered : Intrexagon.BeforeLateContacts K a t i j
    · obtain ⟨x,hx,station,later⟩ := ordered
      obtain ⟨ε,positive,clear⟩ := Intrexagon.near_late_arc_and_corner_clear
        exposed hj.1.1 hj.1.2.le short station hx.2 later
      filter_upwards [(eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds] with δ small
      intro _ r f P J hr hf hp hj
      apply clear r f P J (hr.trans small) (hf.trans small) (hp.trans small.le)
      intro Y hY
      obtain ⟨Z,hZ,near⟩ := hj hY
      exact ⟨Z,hZ,near.trans small.le⟩
    · exact Eventually.of_forall (fun _ h => (ordered h).elim)
  have all := finite.eventually_all.mpr (fun i hi => finite.eventually_all.mpr (each i hi))
  have positive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0<δ := self_mem_nhdsWithin
  obtain ⟨δ,δpos,clear⟩ := (positive.and all).exists
  exact ⟨δ,δpos,clear⟩

private theorem chord_near_contact {K : AnalyticKnot} {i l r δ : ℝ}
    (left : dist (K.curve l) (K.curve i)≤δ)
    (right : dist (K.curve r) (K.curve i)≤δ) :
    chordTrace K.curve l r ⊆ AlignedCut.balls δ {K.curve i} := by
  rintro Y ⟨q,hq,rfl⟩
  exact ⟨K.curve i,by simp,convex_closedBall (K.curve i) δ left right
    (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel 1 q)⟩

/-- A uniform source radius turns the preceding spatial budget into
clearance for the actual closed chords and every point of the active chord. -/
theorem uniform_source_window_cone_clearance
    (K : AnalyticKnot) {a t : ℝ} (exposed : Exposed K a) (short : t<a+1) :
    ∃ η>0, ∀i∈physicalSites K a t, ∀j∈physicalSites K a t,
      Intrexagon.BeforeLateContacts K a t i j →
      ∀ (f c d l r : ℝ) (P : Space),
        |f-t|<η → |c-j|<η → |d-j|<η → |l-i|<η → |r-i|<η →
        P∈chordTrace K.curve c d →
        Disjoint (chordTrace K.curve l r)
          (AlignedCut.sweep (K.curve f) (originalArc K d f) ∪
            triangleDisk P (K.curve f) (K.curve d)) := by
  obtain ⟨δ,δpos,clear⟩ := common_fixed_return_cone_budget K exposed short
  have finite := finite_physicalSites K a t
  have each (i : ℝ) (_hi : i∈physicalSites K a t) :
      ∀ᶠ η : ℝ in 𝓝[>] 0, ∀s, |s-i|<η → dist (K.curve s) (K.curve i)<δ := by
    obtain ⟨ε,positive,near⟩ := Metric.continuousAt_iff.mp K.analytic.continuous.continuousAt δ δpos
    filter_upwards [(eventually_lt_nhds positive).filter_mono nhdsWithin_le_nhds] with η small
    intro s hs
    apply near
    rw [Real.dist_eq]
    exact hs.trans small
  have all := finite.eventually_all.mpr each
  have positive : ∀ᶠ η : ℝ in 𝓝[>] 0, 0<η := self_mem_nhdsWithin
  obtain ⟨η,ηpos,small,near⟩ :=
    (positive.and (((eventually_lt_nhds δpos).filter_mono nhdsWithin_le_nhds).and all)).exists
  refine ⟨η,ηpos,?_⟩
  intro i hi j hj ordered f c d l r P hf hc hd hl hr hp
  have nearChord := chord_near_contact (near i hi l hl).le (near i hi r hr).le
  obtain ⟨Z,hZ,atP⟩ := chord_near_contact (near j hj c hc).le (near j hj d hd).le hp
  have same : Z=K.curve j := hZ
  rw [same] at atP
  have result := clear i hi j hj ordered d f P (chordTrace K.curve l r)
    (hd.trans small) (hf.trans small) atP nearChord
  apply result.symm.mono_right
  rintro Y (⟨q,hq,X,hX,eq⟩ | onTriangle)
  · exact ⟨q,hq,X,Or.inl hX,eq⟩
  · exact ⟨1,by simp,Y,Or.inr onTriangle,by simp⟩

/-- Actual earlier unsupported edits miss the entire late cone and its
closed corner.  The radius is chosen before the return and every endpoint;
the conclusion concerns the literal `previousChords` of the ordered stage. -/
theorem contact_windows_protect_previous_chords
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K) (noHex : ¬HasTrefoilHexagon K)
    {a t : ℝ} (exposed : Exposed K a) (short : t<a+1)
    (C : Intrexagon.ContactWindows K a t) :
    ∃ η>0, η≤C.radius ∧ η≤C.terminalRadius ∧
      ∀ f : ℝ, |f-t|<η → ¬contact K a f →
        (Intrexagon.obstructedSecants K f).Countable →
      ∀ (n : ℕ) (W : OrderedWindows a f n) (site : Fin n → ℝ),
        (∀i,site i∈physicalSites K a t) → StrictMono site →
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) →
        (∀i,¬SupportedWindow K a f (site i-C.radius) (site i+C.radius)) →
      ∀ (j : Fin n) (d : ℝ), d∈Icc (W.left j) (W.right j) →
      ∀P∈chordTrace K.curve (W.left j) d,
        Disjoint (W.previousChords K.curve j.val)
          (AlignedCut.sweep (K.curve f) (originalArc K d f) ∪
            triangleDisk P (K.curve f) (K.curve d)) := by
  obtain ⟨ε,εpos,clear⟩ := uniform_source_window_cone_clearance K exposed short
  let η := min ε (min C.radius C.terminalRadius)
  have ηpos : 0<η := lt_min εpos (lt_min C.positiveRadius C.positiveTerminalRadius)
  have ηε : η≤ε := min_le_left _ _
  have ηterminal : η≤C.terminalRadius := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,ηpos,(min_le_right _ _).trans (min_le_left _ _),ηterminal,?_⟩
  intro f hf regular countable n W site physical ordered close unsupported j d hd P hp
  have dclose : |d-site j|<η := by
    rw [abs_lt]
    have l := abs_lt.mp (close j).1
    have r := abs_lt.mp (close j).2
    constructor <;> linarith [hd.1,hd.2]
  apply disjoint_left.mpr
  intro Y previous obstacle
  obtain ⟨i,earlier,onChord⟩ := mem_iUnion₂.mp previous
  have before := unsupported_windows_before_late_contacts K nonplanar noHex C short
    (hf.trans_le ηterminal) regular countable (physical i) (physical j)
    (ordered (show i<j from earlier)) (unsupported i) (unsupported j)
  have apart := clear (site i) (physical i) (site j) (physical j) before
    f (W.left j) d (W.left i) (W.right i) P
    (hf.trans_le ηε) ((close j).1.trans_le ηε) (dclose.trans_le ηε)
    ((close i).1.trans_le ηε) ((close i).2.trans_le ηε) hp
  exact disjoint_left.mp apart onChord obstacle

end
end Trefoil.FixedReturn
