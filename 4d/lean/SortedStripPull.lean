import CanonicalStripPull
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Topology
noncomputable section

variable {n : ℕ}

def flipBit (flip b : Bool) := if flip then !b else b

private theorem flip_involutive (f b : Bool) : flipBit f (flipBit f b)=b := by
  cases f <;> cases b <;> rfl

private theorem flip_comp (f b : Bool) : flipBit f (!b)= !(flipBit f b) := by
  cases f <;> cases b <;> rfl

def flipVisits (S : OneHole.PeriodicShadow n) (f : Fin n → Bool) : OneHole.PeriodicShadow n where
  curve := S.curve
  periodic := S.periodic
  smooth := S.smooth
  regular := S.regular
  visit := fun j => S.visit (j.1,flipBit (f j.1) j.2)
  inPeriod := fun j => S.inPeriod _
  distinct := by
    rintro ⟨j,b⟩ ⟨k,c⟩ eq
    obtain rfl : j=k := congrArg Prod.fst (S.distinct eq)
    have h := congrArg (flipBit (f j)) (congrArg Prod.snd (S.distinct eq))
    exact Prod.ext rfl (by simpa only [flip_involutive] using h)
  pair := by
    intro j
    cases eq : f j
    · exact S.pair j
    · exact (S.pair j).symm
  transverse := by
    intro j
    cases eq : f j
    · exact S.transverse j
    · intro bad
      apply S.transverse j
      change pullPlaneDet (deriv S.curve (S.visit (j,true))) (deriv S.curve (S.visit (j,false)))=0 at bad
      unfold pullPlaneDet at bad ⊢
      linear_combination -bad
  complete := by
    intro s hs t ht ne eq
    obtain ⟨j,b,h,q⟩ := S.complete s hs t ht ne eq
    exact ⟨j,flipBit (f j) b,by simpa only [flip_involutive] using h, by simpa only [flip_comp,flip_involutive] using q⟩

def laterFirst (S : OneHole.PeriodicShadow n) (j : Fin n) :=
  decide (S.visit (j,true) < S.visit (j,false))

def sortedShadow (S : OneHole.PeriodicShadow n) := flipVisits S (laterFirst S)

theorem sorted_visit_lt (S : OneHole.PeriodicShadow n) (j : Fin n) :
    (sortedShadow S).visit (j,false)<(sortedShadow S).visit (j,true) := by
  have ne : S.visit (j,false)≠S.visit (j,true) := S.distinct.ne (by simp)
  rcases lt_or_gt_of_ne ne with h|h
  · simpa [sortedShadow,flipVisits,laterFirst,flipBit,not_lt_of_gt h] using h
  · simp [sortedShadow,flipVisits,laterFirst,flipBit,h]

/-- Swapping the two visits changes the displayed lower-branch bit by the
same swap. Every canonical resolution represents the same oriented knot. -/
theorem flipVisits_corner (S : OneHole.PeriodicShadow n) (f : Fin n → Bool) (σ : Cube n) :
    AmbientRelated (closedSource 1 0 (S.lift σ))
      (closedSource 1 0 ((flipVisits S f).lift (fun j => flipBit (f j) (σ j)))) := by
  let h := OneHole.periodicVisitHeight S.visit (OneHole.PeriodicShadow.values σ)
  have fits : PullValue.fits (flipVisits S f) (fun j => flipBit (f j) (σ j)) h := by
    intro j
    change if flipBit (f j) (σ j)=true then
      h (S.visit (j,flipBit (f j) true)) < h (S.visit (j,flipBit (f j) false)) else
      h (S.visit (j,flipBit (f j) false)) < h (S.visit (j,flipBit (f j) true))
    simp only [h,OneHole.periodicVisitHeight_at _ _ S.inPeriod S.distinct,OneHole.PeriodicShadow.values]
    cases f j <;> cases σ j <;> norm_num [flipBit]
  change AmbientRelated (closedSource 1 0 (PullValue.xyz (flipVisits S f) h)) _
  exact PullValue.canonical_height (flipVisits S f) (fun j => flipBit (f j) (σ j)) h (OneHole.periodicVisitHeight_smooth _ _).continuous
    (OneHole.periodicVisitHeight_periodic _ _) fits

variable {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

def roleFlip (E : Selected S) : PullLabel E → Bool
  | .inl _ => false
  | .inr none => !E.e
  | .inr (some _) => !(decide (E.remote < E.other))

def roleMask (E : Selected S) (j : Fin (n+2)) :=
  roleFlip E ((Fintype.equivFinOfCardEq (card_pull_label E)).symm j)

def roleShadow {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) :=
  flipVisits (pulledShadow B L hr hw hs) (roleMask E)

theorem role_corner_transport {ρ : ℝ} (hr : 0<ρ) (hw : ρ<B.width) (hs : ρ<1/4) (σ : Cube n) :
    AmbientRelated (closedSource 1 0 (S.lift σ))
      (closedSource 1 0 ((roleShadow B L hr hw.le hs.le).lift
        (fun j => flipBit (roleMask E j) (transportedBits E σ j)))) :=
  ambientRelated_trans (canonical_corner_transport B L hr hw hs σ)
    (flipVisits_corner _ _ _)

theorem sorted_corner_transport {ρ : ℝ} (hr : 0<ρ) (hw : ρ<B.width) (hs : ρ<1/4) (σ : Cube n) :
    let T := pulledShadow B L hr hw.le hs.le
    AmbientRelated (closedSource 1 0 (S.lift σ))
      (closedSource 1 0 ((sortedShadow T).lift (fun j => flipBit (laterFirst T j) (transportedBits E σ j)))) :=
  ambientRelated_trans (canonical_corner_transport B L hr hw hs σ)
    (flipVisits_corner _ _ _)

end
end KnotRemanence.Oriented.EdgeStrip.Selected
