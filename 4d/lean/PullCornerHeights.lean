import NamedResolutionValue
namespace KnotRemanence.Oriented.PullValue
open Set Topology
open GPVPositionedWord GPVPositionedWord.BackwardSplit BackwardValue
open scoped ContDiff
noncomputable section

def xyz {n : ℕ} (S : OneHole.PeriodicShadow n) (h : ℝ → ℝ) (t : ℝ) :=
  pullPoint (S.curve t).1 (S.curve t).2 (h t)

def fits {n : ℕ} (S : OneHole.PeriodicShadow n) (bits : Fin n → Bool) (h : ℝ → ℝ) :=
  ∀ j, if bits j then h (S.visit (j,true)) < h (S.visit (j,false))
      else h (S.visit (j,false)) < h (S.visit (j,true))

theorem canonical_height {n : ℕ} (S : OneHole.PeriodicShadow n) (bits : Fin n → Bool)
    (h : ℝ → ℝ) (ch : Continuous h) (ph : Function.Periodic h 1) (pos : fits S bits h) :
    AmbientRelated (closedSource 1 0 (xyz S h)) (closedSource 1 0 (S.lift bits)) := by
  let k := OneHole.periodicVisitHeight S.visit (OneHole.PeriodicShadow.values bits)
  have signed (j : Fin n) : 0 < S.heightGap k j / S.heightGap h j := by
    have atCrossing := pos j
    unfold OneHole.PeriodicShadow.heightGap
    simp only [k,OneHole.periodicVisitHeight_at _ _ S.inPeriod S.distinct,OneHole.PeriodicShadow.values]
    cases e : bits j <;> simp [e] at atCrossing ⊢
    · exact div_pos_of_neg_of_neg (by norm_num) (sub_neg.mpr atCrossing)
    · exact atCrossing
  obtain ⟨H,hH⟩ := S.periodic_height_isotopy h k ch (OneHole.periodicVisitHeight_smooth _ _).continuous
    ph (OneHole.periodicVisitHeight_periodic _ _) signed
  exact ⟨H,fun x => hH (AddCircle.equivIco (1:ℝ) 0 x).val⟩

def key (W : GPVPositionedWord) (j : W.ActiveLabel) : Option ℕ :=
  if j.val ∈ W.arrows then none else some j.val

def bits {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n) (p : ℕ → Bool) :=
  heightBits S L (resolvedBy (W.mixed sg) Subtype.val p)

theorem bits_at_key {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n) (p : ℕ → Bool) (j : Fin n) :
    let b := ((key W (L.symm j)).map p).getD false
    bits W sg S L p j = bits W sg S L (fun _ => b) j := by
  by_cases ha : (L.symm j).val ∈ W.arrows <;>
    simp [bits,heightBits,resolvedBy,GPVPositionedWord.mixed,key,ha,GaussMark.resolve]

def switch (x : ℝ) := x^2/(x^2+(1-x)^2)
private theorem denom (x : ℝ) : 0 < x^2+(1-x)^2 := by nlinarith [sq_nonneg (x-1/2)]
theorem switch_smooth : ContDiff ℝ ∞ switch := by
  apply ContDiff.div (by fun_prop) (by fun_prop) (fun x => (denom x).ne')
theorem switch_bounds (x : ℝ) : switch x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg _) (denom x).le,(div_le_iff₀ (denom x)).mpr (by nlinarith [sq_nonneg (1-x)])⟩

/-- All named visit constraints from both shadows are interpolated on one
periodic clock. The smooth saturation fixes 0 and 1 and bounds the entire
function even when the trigonometric interpolant overshoots between visits. -/
structure Sites where
  points : Finset ℝ
  inPeriod : ∀ t ∈ points, t ∈ Ico (0:ℝ) 1
  tag : ℝ → Option ℕ

namespace Sites
variable (E : Sites)
def α (p : ℕ → Bool) (t : ℝ) :=
  switch (OneHole.periodicVisitHeight (fun i : E.points => i.val)
    (fun i => if ((E.tag i.val).map p).getD false then 1 else 0) t)

theorem α_smooth (p : ℕ → Bool) : ContDiff ℝ ∞ (E.α p) :=
  switch_smooth.comp (OneHole.periodicVisitHeight_smooth _ _)
theorem α_periodic (p : ℕ → Bool) : Function.Periodic (E.α p) 1 :=
  fun t => congrArg switch (OneHole.periodicVisitHeight_periodic _ _ t)
theorem α_at (p : ℕ → Bool) (t : ℝ) (ht : t ∈ E.points) :
    E.α p t = if ((E.tag t).map p).getD false then 1 else 0 := by
  unfold α
  rw [show t = (⟨t,ht⟩ : E.points).val from rfl,
    OneHole.periodicVisitHeight_at _ _ (fun j => E.inPeriod _ j.property) Subtype.val_injective]
  split <;> norm_num [switch]

def mix (h : Bool → ℝ → ℝ) (p : ℕ → Bool) (t : ℝ) :=
  (1-E.α p t)*h false t + E.α p t*h true t

theorem mix_smooth (h : Bool → ℝ → ℝ) (hs : ∀ b, ContDiff ℝ ∞ (h b)) (p : ℕ → Bool) :
    ContDiff ℝ ∞ (E.mix h p) :=
  ((contDiff_const.sub (E.α_smooth p)).mul (hs false)).add ((E.α_smooth p).mul (hs true))
theorem mix_periodic (h : Bool → ℝ → ℝ) (hp : ∀ b, Function.Periodic (h b) 1) (p : ℕ → Bool) :
    Function.Periodic (E.mix h p) 1 := fun t => by simp only [mix,E.α_periodic p t,hp _ t]
theorem mix_at (h : Bool → ℝ → ℝ) (p : ℕ → Bool) {t : ℝ} (ht : t ∈ E.points) :
    E.mix h p t = h (((E.tag t).map p).getD false) t := by
  rw [mix,E.α_at p t ht]
  cases ((E.tag t).map p).getD false <;> simp

structure Tracks {n : ℕ} (W : GPVPositionedWord) (S : OneHole.PeriodicShadow n)
    (L : W.ActiveLabel ≃ Fin n) : Prop where
  covers : ∀ j, S.visit j ∈ E.points
  label : ∀ j e, E.tag (S.visit (j,e)) = key W (L.symm j)

theorem mix_fits {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool) (S : OneHole.PeriodicShadow n)
    (L : W.ActiveLabel ≃ Fin n) (tracks : E.Tracks W S L) (h : Bool → ℝ → ℝ)
    (test : ∀ b, fits S (bits W sg S L (fun _ => b)) (h b)) (p : ℕ → Bool) :
    fits S (bits W sg S L p) (E.mix h p) := by
  intro j
  rw [bits_at_key W sg S L p j]
  simp only [E.mix_at h p (tracks.covers _),tracks.label]
  exact test _ j

end Sites
end
end KnotRemanence.Oriented.PullValue
