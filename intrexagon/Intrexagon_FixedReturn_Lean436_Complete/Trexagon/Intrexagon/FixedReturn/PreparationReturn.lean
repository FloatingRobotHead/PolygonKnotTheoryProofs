import Intrexagon.FixedReturn.PreparationCones
import Trefoil.PhysicalTransition

/-!
# Exposed transitions and generic fixed-return endpoints

The original shortcut transition is supplied from a knotted analytic curve.
Its exposed anchor is chosen outside the countable exceptional set for
obstructed secants.  Every open terminal interval then contains a return
whose entire line has no third original point, whose two endpoint tangents
are not parallel to the line, and whose unobstructed original partners are
dense.  These choices precede any final application to edited shortcut
statuses; no such status comparison is assumed or claimed here.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section

private theorem countable_of_finite_bounded_intersections {S : Set ℝ}
    (finite : ∀n:ℕ, (S ∩ Icc (-(n:ℝ)) (n:ℝ)).Finite) : S.Countable := by
  apply (countable_iUnion (fun n => (finite n).countable)).mono
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n,hx,(abs_lt.mp hn).1.le,(abs_lt.mp hn).2.le⟩

/-- Geometric and countability properties of a fixed original return.
The tangent exclusions are stated on the original curve, without choosing
any plane through the return. -/
structure ReturnCenter (K : AnalyticKnot) (a f : ℝ) : Prop where
  distinct : K.curve f ≠ K.curve a
  unobstructed : f ∉ Intrexagon.obstructedSecants K a
  partners : (Intrexagon.obstructedSecants K f).Countable
  terminal_transverse : ¬endpointTangent K a f
  anchor_transverse : ∀k:ℝ, K.curve f ≠ K.curve a+k • deriv K.curve a

/-- Outside a countable set, nearby terminals simultaneously satisfy all
the generic return requirements used in the fixed-return argument. -/
theorem dense_return_centers
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K) {a : ℝ}
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable) :
    Dense {f | ReturnCenter K a f} := by
  obtain ⟨bad,count,partners⟩ := Intrexagon.generic_countable_obstructed_secants K nonplanar
  let terminalBad : Set ℝ := {f | endpointTangent K a f}
  let anchorBad : Set ℝ := {f | ∃k:ℝ, K.curve f=K.curve a+k • deriv K.curve a}
  have terminalCount : terminalBad.Countable := countable_of_finite_bounded_intersections
    (fun n => (finite_endpoint_tangents K a (-(n:ℝ)) (n:ℝ)).subset
      (fun _ h => ⟨h.2,h.1⟩))
  have anchorCount : anchorBad.Countable := countable_of_finite_bounded_intersections
    (fun n => (finite_line_hits K (K.curve a) (deriv K.curve a) (-(n:ℝ)) (n:ℝ)).subset
      (fun _ h => ⟨h.2,h.1⟩))
  let forbidden := bad ∪ Intrexagon.obstructedSecants K a ∪ terminalBad ∪ anchorBad
  have countForbidden : forbidden.Countable :=
    ((count.union anchor_partners).union terminalCount).union anchorCount
  apply (countForbidden.dense_compl ℝ).mono
  intro f outside
  have noAnchor : f∉anchorBad := fun h => outside (Or.inr h)
  exact ⟨fun same => noAnchor ⟨0,by simpa using same⟩,
    fun h => outside (Or.inl (Or.inl (Or.inr h))),
    partners f (fun h => outside (Or.inl (Or.inl (Or.inl h)))),
    fun h => outside (Or.inl (Or.inr h)),fun k eq => noAnchor ⟨k,eq⟩⟩

namespace ReturnCenter

/-- The full supporting line, not just the open return segment, contains
only the two original endpoint points. -/
theorem line_clear {K : AnalyticKnot} {a f : ℝ} (F : ReturnCenter K a f)
    (u z : ℝ) (hit : K.curve u=edge (K.curve a) (K.curve f) z) :
    K.curve u=K.curve a ∨ K.curve u=K.curve f := by
  by_contra missing
  have missing := not_or.mp missing
  have z0 : z≠0 := by
    intro zero
    exact missing.1 (by simpa [zero,edge] using hit)
  have z1 : z≠1 := by
    intro one
    exact missing.2 (by simpa [one,edge] using hit)
  exact F.unobstructed ⟨u,z,z0,z1,hit,missing.1⟩

/-- Source order and the original embedding turn full-line clearance into
the actual contact-free shortcut condition. -/
theorem no_contact {K : AnalyticKnot} {a f : ℝ} (F : ReturnCenter K a f)
    (short : f<a+1) : ¬contact K a f := by
  rintro ⟨u,hu,z,_,hit⟩
  rcases F.line_clear u z hit with atA|atF
  · exact curve_distinct_short K hu.1 (hu.2.trans short) atA
  · exact (curve_distinct_short K hu.2 (by linarith [hu.1])).symm atF

theorem dense_partners {K : AnalyticKnot} {a f : ℝ} (F : ReturnCenter K a f) :
    Dense (Intrexagon.obstructedSecants K f)ᶜ :=
  Intrexagon.dense_unobstructed_secants F.partners

end ReturnCenter

/-- A return may be fixed inside any prescribed nonempty terminal interval. -/
theorem choose_return_center_in_interval
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K) {a l r : ℝ}
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable) (lr : l<r) :
    ∃f∈Ioo l r, ReturnCenter K a f := by
  obtain ⟨f,good,inside⟩ := (dense_return_centers K nonplanar anchor_partners).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr lr)
  exact ⟨f,inside,good⟩

/-- Any open condition already true at a terminal survives choosing the
terminal from the dense generic set. -/
theorem choose_return_center_near
    (K : AnalyticKnot) (nonplanar : ¬LiesInPlane K) {a t : ℝ}
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable)
    {P : ℝ → Prop} (near : ∀ᶠ f in 𝓝 t, P f) :
    ∃f, P f ∧ ReturnCenter K a f := by
  obtain ⟨f,good,hP⟩ := ((mem_closure_iff_frequently.mp
    (dense_return_centers K nonplanar anchor_partners t)).and_eventually near).exists
  exact ⟨f,hP,good⟩

/-- An arbitrary knotted analytic curve supplies an exposed anchor with
countably obstructed secants, an actual original-shortcut status transition,
finitely many physical contacts, fixed contact windows, and dense generic
terminal choices.  The status comparison here is for the original shortcut
on the two sides of the transition; it is not a comparison with an edited
curve at one fixed terminal. -/
theorem exposed_transition_with_generic_returns
    (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve)) :
    ∃a∈Ico (0:ℝ) 1, Exposed K a ∧
      (Intrexagon.obstructedSecants K a).Countable ∧ Dense {f | ReturnCenter K a f} ∧
    ∃p t q:ℝ, a<p ∧ p<t ∧ t<q ∧ q<a+1 ∧ contact K a t ∧
      (physicalSites K a t).Finite ∧ Nonempty (Intrexagon.ContactWindows K a t) ∧
      (∀u∈Ico p t, ¬contact K a u ∧ IsUnknot (shortcut K a u)) ∧
      (∀u∈Ioc t q, ¬contact K a u ∧ ¬IsUnknot (shortcut K a u) ∧
        AmbientIsotopic (shortcut K a q) (shortcut K a u)) := by
  have nonplanar := nonplanar_of_knotted K knotted
  obtain ⟨bad,count,partners⟩ := Intrexagon.generic_countable_obstructed_secants K nonplanar
  obtain ⟨a,ha,outside,exposed,p,t,q,ap,pt,tq,qa,hit,before,after⟩ :=
    knotted_has_physical_transition K knotted bad count
  have generic := partners a outside
  exact ⟨a,ha,exposed,generic,dense_return_centers K nonplanar generic,
    p,t,q,ap,pt,tq,qa,hit,finite_physicalSites K a t,
    Intrexagon.contact_windows_exist K ⟨ap.trans pt,tq.trans qa⟩,before,after⟩

end
end Trefoil.FixedReturn
