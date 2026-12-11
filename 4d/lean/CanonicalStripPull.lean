import StripResolvedKnots
import ActualPullShadow
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Topology
noncomputable section

variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

/-- At each exceptional crossing the moving branch occupies the false slot.
It is the lower branch precisely when the original remote visit was lower. -/
def transportedBit (E : Selected S) (σ : Cube n) : PullLabel E → Bool
  | .inl j => σ j.val
  | .inr _ => (!E.e) != σ E.i

def transportedBits (E : Selected S) (σ : Cube n) : Cube (n+2) :=
  fun j => transportedBit E σ ((Fintype.equivFinOfCardEq (card_pull_label E)).symm j)

private theorem still_outside {ε ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4)
    (ew : ε≤B.width) (j : Option Bool) : ε < |clock E.remote (still B L ρ j)| := by
  let u := offset ρ j
  have us : |u|≤B.width := (offset_small hr j).le.trans hw
  have inside := in_box B L (ρ:=ρ) us
  have away : pushed L ρ u ≠ E.a := by
    rcases j with _|(_|_) <;> dsimp [u,offset]
    · rw [pushed_center]; exact (E.before.trans (pivot_beyond B L)).ne'
    · rw [(pushed_crossings L hr _).mpr (Or.inl rfl)]; exact E.before.ne'
    · rw [(pushed_crossings L hr _).mpr (Or.inr rfl)]; exact E.before.ne'
  have hit := (newPair_hit B L hr hw (new_at B L hr hs j)).2
  have eq : S.curve (still B L ρ j) = point B L ρ (.inr j) :=
    (pulled_fixed B L hr hit.le).symm.trans (raw_at B L hr hw hs (.inr j) true)
  exact stationary_at B ew inside away eq

/-- Every corner of a marked source cube has the same knot type as the
corresponding corner of the actual pull shadow. This statement uses the
canonical lifts on both sides. -/
theorem canonical_corner_transport {ρ : ℝ} (hr : 0<ρ) (hw : ρ<B.width) (hs : ρ<1/4) (σ : Cube n) :
    AmbientRelated (closedSource 1 0 (S.lift σ))
      (closedSource 1 0 ((pulledShadow B L hr hw.le hs.le).lift (transportedBits E σ))) := by
  let ε := min B.width (1/4:ℝ)
  have re : ρ<ε := lt_min hw hs
  have ew : ε≤B.width := min_le_left ..
  have eh : ε≤1/2 := (min_le_right ..).trans (by norm_num)
  have sep (j : Fin n × Bool) (ne : j≠(E.i,!E.e)) : ε ≤ |clock E.remote (S.visit j)| :=
    (old_stationary B ew ne).le
  obtain ⟨_,H⟩ := resolved_motion B L hr re eh ew sep (σ E.i)
  obtain ⟨h,sm,per,fit,inner,outer,_,_,start⟩ := H σ rfl
  let T := pulledShadow B L hr hw.le hs.le
  have rawFits (k : PullLabel E) :
      if transportedBit E σ k then h (raw B L ρ k true)<h (raw B L ρ k false)
      else h (raw B L ρ k false)<h (raw B L ρ k true) := by
    rcases k with k|j
    · exact fit k.val
    · change if ((!E.e) != σ E.i) = true then h (still B L ρ j)<h (E.remote+offset ρ j)
        else h (E.remote+offset ρ j)<h (still B L ρ j)
      have small := offset_small hr j
      have near : |offset ρ j| < 1/2 := by linarith
      have c := clock_near (r:=E.remote) (abs_lt.mp near).1.le (abs_lt.mp near).2
      rw [inner (E.remote+offset ρ j) (by rw [c]; exact small.le)]
      rcases abs_le.mp (outer _ (still_outside B L hr hw.le hs.le ew j).le) with ⟨lo,hi⟩
      by_cases eq : (!E.e) = σ E.i
      · rw [ite_eq_right (by simp [eq]),level,ite_eq_left eq]; linarith
      · have diff : ((!E.e) != σ E.i) = true := by simpa only [bne_iff_ne] using eq
        rw [ite_eq_left diff,level,ite_eq_right eq]; linarith
  have fitsT : PullValue.fits T (transportedBits E σ) h := by
    intro j
    let k := (Fintype.equivFinOfCardEq (card_pull_label E)).symm j
    have atTime (c : Bool) : h (T.visit (j,c))=h (raw B L ρ k c) :=
      (timeEq_apply per (timeEq_fract _)).symm
    simp only [atTime]
    exact rawFits k
  exact ambientRelated_trans start (PullValue.canonical_height T _ h sm.continuous per fitsT)

end
end KnotRemanence.Oriented.EdgeStrip.Selected
