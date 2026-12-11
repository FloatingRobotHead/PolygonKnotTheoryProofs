import GPVPullVisitOrder
import PullChildLabels
import SortedStripPull
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set GPVPositionedWord GPVPositionedWord.ChordSplit GPVPositionedWord.PullRule PullValue
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

def rawDetBit (ρ : ℝ) (k : PullLabel E) := decide (0<tangentDet (pulled B L ρ) (raw B L ρ k false) (raw B L ρ k true))
def heightSign (e : Bool) : ℝ := if e then 1 else -1

theorem det_antisym (f : ℝ→Plane) (s t : ℝ) : tangentDet f s t = -tangentDet f t s := by
  unfold tangentDet pullPlaneDet; ring

private theorem height_bit {x : ℝ} (hx : x≠0) (e : Bool) :
    decide (0<heightSign e*x) = (e == decide (0<x)) := by
  cases e <;> rcases lt_or_gt_of_ne hx with h|h <;> simp [heightSign,h,not_lt_of_gt h]

theorem rawDet_survivor {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4)
    (k : {j : Fin n // j≠E.i}) : rawDetBit B L ρ (.inl k) = detBit S k.val := by
  have off (b : Bool) := old_stationary B hw (q:=(k.val,b)) (fun h => k.property (congrArg Prod.fst h))
  simp only [rawDetBit,tangentDet,raw,detBit,
    (pulled_eq_near_stationary B L hr hs (off false)).deriv_eq,(pulled_eq_near_stationary B L hr hs (off true)).deriv_eq]

/-- The order bit and the three named writhe bits as actually read from
the moved curve, with raw slots oriented moving then stationary. -/
theorem gpv_raw_signs {W : GPVPositionedWord} {sg : ℕ → Bool} {I : W.ActiveLabel ≃ Fin n}
    (D : Display W sg S I) {a c : ℕ} (ha : a∈W.arrows) (hc : c∉W.arrows)
    (hi : (I.symm E.i).val=a) (hj : (I.symm E.j).val=c) (fwd : W.forward a=true)
    {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) :
    pairing sg a c E.e = decide (0<B.k) ∧
    sg a = (E.e == rawDetBit B L ρ (.inr none)) ∧
    firstSign E.e (sg c) = (E.e == rawDetBit B L ρ (.inr (some false))) ∧
    secondSign E.e (sg c) = (E.e == rawDetBit B L ρ (.inr (some true))) := by
  have pa := D.sign (I.symm E.i)
  simp only [Equiv.apply_symm_apply,mixed,hi,ha,ite_true,correctMark,fwd,Bool.true_beq] at pa
  have pc := D.sign (I.symm E.j)
  simp only [Equiv.apply_symm_apply,mixed,hj,hc,ite_false,correctMark] at pc
  let Z := heightSign E.e
  have endBit : decide (0<Z)=E.e := by cases h : E.e <;> simp [Z,heightSign,h]
  have nz : Z≠0 := by cases h : E.e <;> simp [Z,heightSign,h]
  have pivot : decide (0 < -Z*tangentDet S.curve E.a E.remote)=sg a := by
    rw [pa]
    change decide (0< -(heightSign E.e)*tangentDet S.curve (S.visit (E.i,E.e)) (S.visit (E.i,!E.e))) =
      decide (0<tangentDet S.curve (S.visit (E.i,false)) (S.visit (E.i,true)))
    cases h : E.e
    · simp [heightSign]
    · simp only [heightSign,ite_true,Bool.not_true]
      simp only [det_antisym S.curve (S.visit (E.i,true)) (S.visit (E.i,false)), neg_mul,one_mul,neg_neg]
  have chord : decide (0<tangentDet S.curve E.b E.other)=sg c := pc.symm
  have res := geometric_sign_rule B L hr hw hs nz
  dsimp only at res
  rw [endBit,pivot,chord] at res
  have order : decide (E.other+B.k*(-(ρ/2))<E.other+B.k*(ρ/2)) = decide (0<B.k) := by
    rcases B.sign with h|h
    · simp only [h,one_mul]; have d : E.other + -(ρ/2) < E.other+ρ/2 := by linarith
      simp [d]
    · simp only [h,neg_one_mul,neg_neg]; have d : ¬ E.other+ρ/2 < E.other + -(ρ/2) := by linarith
      simp [d]
  have corrected (k : PullLabel E) :
      decide (0<Z*tangentDet (pulled B L ρ) (raw B L ρ k false) (raw B L ρ k true)) =
        (E.e == rawDetBit B L ρ k) := height_bit (raw_transverse B L hr hw hs k) _
  have pp := corrected (.inr none)
  simp only [raw,still,offset,add_zero] at pp
  have pivot' : -Z*tangentDet (pulled B L ρ) (L.f (1/16)) E.remote =
      Z*tangentDet (pulled B L ρ) E.remote (L.f (1/16)) := by
    rw [det_antisym _ (L.f (1/16)) E.remote];ring
  exact ⟨res.2.2.1.trans order,res.2.2.2.trans (by simpa only [pivot'] using pp),
    res.1.trans (corrected (.inr (some false))),res.2.1.trans (corrected (.inr (some true)))⟩

end
end KnotRemanence.Oriented.EdgeStrip.Selected
