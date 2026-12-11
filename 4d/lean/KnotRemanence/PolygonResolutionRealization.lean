module
public import KnotRemanence.DeletionCutVisits
public import KnotRemanence.ResolutionClosure

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Orient each pair of visits in traversal order. The branch identifiers
used to record the raw diagram need not already have this order. -/
def traversalBranch {J : Type*} (τ : J × Bool → ℝ) (j : J) (e : Bool) : Bool :=
  if τ (j,true) < τ (j,false) then !e else e

theorem traversalBranch_involutive {J : Type*} (τ : J × Bool → ℝ) (j : J) (e : Bool) :
    traversalBranch τ j (traversalBranch τ j e) = e := by
  by_cases h : τ (j,true) < τ (j,false) <;> simp [traversalBranch,h]

theorem traversalBranch_not {J : Type*} (τ : J × Bool → ℝ) (j : J) (e : Bool) :
    traversalBranch τ j (!e) = !(traversalBranch τ j e) := by
  by_cases h : τ (j,true) < τ (j,false) <;> simp [traversalBranch,h]

def planarCurveOfVisits {J : Type*} (p : ℝ → ProjectionPlane) (hp : Continuous p)
    (τ : J × Bool → ℝ) (hi : Function.Injective τ)
    (hpair : ∀ j, p (τ (j,false)) = p (τ (j,true)))
    (hcomplete : ∀ x y, x ≠ y → p x = p y → ∃ j e, x = τ (j,e) ∧ y = τ (j,!e)) :
    PlanarPairedCurve J where
  curve := p
  continuous := hp
  endpoints := fun q => τ (q.1,traversalBranch τ q.1 q.2)
  injective_endpoints := by
    rintro ⟨a,e⟩ ⟨b,f⟩ h
    obtain ⟨rfl,hh⟩ := Prod.mk.inj (hi h)
    have he := congrArg (traversalBranch τ a) hh
    simpa only [traversalBranch_involutive] using congrArg (Prod.mk a) he
  ordered_endpoints := by
    intro j
    have hn : τ (j,false) ≠ τ (j,true) := hi.ne (by simp)
    rcases lt_or_gt_of_ne hn with hl | hl
    · simpa [traversalBranch,not_lt_of_gt hl] using hl
    · simp [traversalBranch,hl]
  paired := by
    intro j
    by_cases h : τ (j,true) < τ (j,false)
    · simpa [traversalBranch,h] using (hpair j).symm
    · simpa [traversalBranch,h] using hpair j
  complete := by
    intro x y hn he
    obtain ⟨j,e,hx,hy⟩ := hcomplete x y hn he
    exact ⟨j,traversalBranch τ j e,by simpa only [traversalBranch_involutive] using hx,
      by simpa only [traversalBranch_not,traversalBranch_involutive] using hy⟩

theorem FlatCutCurve.long_projection_closed (A : FlatCutCurve) (k : ℝ) :
    IsClosedMap (fun t => pullProjection (A.long k t)) := by
  apply planarProjection_closed_of_standard_tails _ (pullProjection_continuous.comp (A.long_continuous k)) A.radius
  intro t ht
  change pullProjection (A.long k t) = (t,0)
  rcases le_abs.mp ht with h | h
  · rw [A.long_right_tail _ _ h]
    rfl
  · rw [A.long_left_tail _ _ (by linarith)]
    rfl

/-- Actual cut and canonical amplitudes on the complete plane projection.
The polygon and the canonical resolution have ambient-isotopic closures. -/
theorem IndependentDeletion.RegularGaussSlice.canonical_polygon_resolution
    {n r : ℕ} (D : IndependentDeletion (Fin n) r) (hn : 5 ≤ n) (hrot : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B) :
    let P := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    let J := {b : DeletionGaussLabel D // B.present b = true}
    ∃ (a : D.Retained x) (cut : PolygonLongCut P a N j) (C : PlanarPairedCurve J)
      (τ : J × Bool → ℝ) (amplitude : J → ℝ),
      C.curve = (fun u => pullProjection (cut.arc.long cut.coneBound u)) ∧
      (∀ b e, C.endpoints (b,e) = τ (b,traversalBranch τ b e)) ∧
      (∀ u v, B.before (u.1.val,u.2) (v.1.val,v.2) = true ↔ τ u < τ v) ∧
      IsClosedMap C.curve ∧ (∀ b, amplitude b ≠ 0) ∧
      (∀ b e, C.resolutionLift amplitude (τ (b,e)) 2 -
        C.resolutionLift amplitude (τ (b,!e)) 2 =
        cut.arc.long cut.coneBound (τ (b,e)) 2 - cut.arc.long cut.coneBound (τ (b,!e)) 2) ∧
      (∃ H : AmbientIsotopy (OnePoint PullSpace),
        H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' P.trace =
          longClosureTrace (C.resolutionLift amplitude)) := by
  classical
  obtain ⟨a,cut,τ,hi,ho,hp',_,hcomp⟩ :=
    hreg.long_cut_complete_visits D hn hrot p hp N j hj t hgp x B hrep
  let L := cut.arc.long cut.coneBound
  let J := {b : DeletionGaussLabel D // B.present b = true}
  let C := planarCurveOfVisits (fun u => pullProjection (L u))
    (pullProjection_continuous.comp (cut.arc.long_continuous cut.coneBound)) τ hi hp' hcomp
  have hc : IsClosedMap C.curve := cut.arc.long_projection_closed _
  let height (t : ℝ) := L t 2
  let α (b : J) := (height (C.endpoints (b,false)) - height (C.endpoints (b,true)))/2
  have orderGap (b : J) : height (C.endpoints (b,false)) ≠ height (C.endpoints (b,true)) := by
    intro hh
    have h := C.paired b
    change pullProjection (L _) = pullProjection (L _) at h
    have hfull : L (C.endpoints (b,false)) = L (C.endpoints (b,true)) := by
      funext k
      fin_cases k
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · exact hh
    exact (C.ordered_endpoints b).ne (cut.arc.long_injective _ hfull)
  have hrel := C.canonical_resolution_related hc height
    ((continuous_apply 2).comp (cut.arc.long_continuous _))
  have hrepl : (fun t => pullPoint (C.curve t).1 (C.curve t).2 (height t)) = L := by
    funext t i
    fin_cases i <;> rfl
  rw [hrepl] at hrel
  obtain ⟨F,hF⟩ := ambientRelated_closure hrel
  refine ⟨a,cut,C,τ,α,rfl,fun _ _ => rfl,ho,hc,?_,?_,cut.closure.trans F,?_⟩
  · intro b
    exact div_ne_zero (sub_ne_zero.mpr (orderGap b)) (by norm_num)
  · intro b e
    have hh := C.resolutionLift_gap α b
    have hh' : C.resolutionLift α (C.endpoints (b,false)) 2 - C.resolutionLift α (C.endpoints (b,true)) 2 =
        height (C.endpoints (b,false)) - height (C.endpoints (b,true)) := by
      rw [hh]
      dsimp only [α]
      ring
    change C.resolutionLift α (τ (b,traversalBranch τ b false)) 2 -
      C.resolutionLift α (τ (b,traversalBranch τ b true)) 2 =
      height (τ (b,traversalBranch τ b false)) - height (τ (b,traversalBranch τ b true)) at hh'
    change C.resolutionLift α (τ (b,e)) 2 - C.resolutionLift α (τ (b,!e)) 2 =
      height (τ (b,e)) - height (τ (b,!e))
    by_cases h : τ (b,true) < τ (b,false) <;> simp [traversalBranch,h] at hh' <;>
      cases e <;> simp only [Bool.not_true,Bool.not_false] <;> linarith
  · change (F.homeomorph 1 ∘ cut.closure.homeomorph 1) '' _ = _
    rw [Set.image_comp]
    rw [cut.closure_trace]
    exact hF
end
end KnotRemanence
