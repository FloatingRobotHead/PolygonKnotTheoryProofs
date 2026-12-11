import ActualPullSigns
import Mathlib.Algebra.Order.Field.Pi
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}

/-- An ordered band about every existing visit, contained in one based period. -/
structure VisitRoom (S : OneHole.PeriodicShadow n) (shift w : ℝ) : Prop where
  left : ∀ q, w < S.visit q + shift
  right : ∀ q, S.visit q + shift + w < 1
  separate : ∀ q r, S.visit q < S.visit r → S.visit q + w < S.visit r - w

theorem visit_room (S : OneHole.PeriodicShadow n) {shift : ℝ}
    (lo : ∀ q, 0 < S.visit q + shift) (hi : ∀ q, S.visit q + shift < 1) :
    ∃ w : ℝ, 0<w ∧ VisitRoom S shift w := by
  let P := Fin n × Bool
  let I := {p : P × P // S.visit p.1 < S.visit p.2}
  obtain ⟨d,hd,h⟩ := Pi.exists_forall_pos_add_lt (ι:=I) (x:=fun p => S.visit p.val.1)
    (y:=fun p => S.visit p.val.2) (fun p => p.property)
  obtain ⟨l,hl,u⟩ := Pi.exists_forall_pos_add_lt (x:=fun _ : P => (0:ℝ)) (y:=fun q => S.visit q+shift) lo
  obtain ⟨r,hr,v⟩ := Pi.exists_forall_pos_add_lt (x:=fun q => S.visit q+shift) (y:=fun _ => (1:ℝ)) hi
  let w := min (min l r) (d/3)
  have wl : w≤l := (min_le_left ..).trans (min_le_left ..)
  have wr : w≤r := (min_le_left ..).trans (min_le_right ..)
  have wd : w≤d/3 := min_le_right .. 
  refine ⟨w,lt_min (lt_min hl hr) (by positivity),⟨fun q => wl.trans_lt (by simpa using u q),
    fun q => by linarith [v q],fun q k sep => ?_⟩⟩
  have g := h ⟨(q,k),sep⟩
  change S.visit q+d < S.visit k at g
  linarith

theorem VisitRoom.mono {w v shift : ℝ} (R : VisitRoom S shift w) (hv : v≤w) :
    VisitRoom S shift v := ⟨fun q => hv.trans_lt (R.left q),fun q => by linarith [R.right q],
    fun q r h => by linarith [R.separate q r h]⟩

def CleanBox.shrink (B : E.CleanBox) (w : ℝ) (hw : 0<w) (le : w≤B.width) : E.CleanBox := by
  have inc : E.box w ⊆ E.box B.width := fun p h =>
    ⟨⟨by linarith [h.1.1],by linarith [h.1.2]⟩,⟨by linarith [h.2.1],by linarith [h.2.2]⟩⟩
  exact { B with width:=w,positive:=hw,inside:=inc.trans B.inside,only:=fun p h => B.only p (inc h) }

theorem box_with_room (E : Selected S) {shift : ℝ}
    (lo : ∀ q, 0 < S.visit q + shift) (hi : ∀ q, S.visit q + shift < 1) :
    ∃ B : E.CleanBox, VisitRoom S shift B.width := by
  obtain ⟨B⟩ := E.clean_box
  obtain ⟨v,hv,R⟩ := visit_room S lo hi
  exact ⟨B.shrink (min v B.width) (lt_min hv B.positive) (min_le_right ..),R.mono (min_le_left ..)⟩

def visitCenter (E : Selected S) : PullLabel E → Bool → Fin n × Bool
  | .inl j, b => (j.val,b)
  | .inr _, false => (E.i,!E.e)
  | .inr none,true => (E.j,false)
  | .inr (some _),true => (E.j,true)

def visitSlot (B : E.CleanBox) : PullLabel E → Bool → ℤ
  | .inl _,_ => 0
  | .inr none,false => 0
  | .inr none,true => 1
  | .inr (some f),false => if f then 1 else -1
  | .inr (some f),true => if (f == decide (0<B.k)) then 1 else -1

variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

def amplitude (ρ : ℝ) (c : Fin n × Bool) : ℝ :=
  if c = (E.j,false) then L.f (1/16)-E.b else ρ/2

theorem raw_affine (ρ : ℝ) (j : PullLabel E) (b : Bool) :
    raw B L ρ j b = S.visit (visitCenter E j b) +
      amplitude B L ρ (visitCenter E j b) * (visitSlot B j b : ℝ) := by
  rcases j with j|(_|f)
  · simp [raw,visitCenter,visitSlot]
  · cases b <;> simp [raw,visitCenter,visitSlot,amplitude,still,offset,b]
  · cases b <;> cases f <;> rcases B.sign with h|h <;>
      simp [raw,visitCenter,visitSlot,amplitude,still,offset,E.different,h]

theorem raw_bound {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (j : PullLabel E) (b : Bool) :
    |raw B L ρ j b-S.visit (visitCenter E j b)| < B.width := by
  rcases j with j|(_|f)
  · simp [raw,visitCenter,B.positive]
  · cases b
    · simpa [raw,visitCenter,offset] using B.positive
    · change |L.f (1/16)-E.b| < B.width
      rw [abs_of_pos (sub_pos.mpr (pivot_beyond B L))]
      linarith [(L.range_bound (1/16)).2]
  · cases b <;> cases f <;> rcases B.sign with h|h <;>
      simp [raw,visitCenter,still,offset,h,abs_of_pos (half_pos hr)] <;> linarith

theorem raw_in_period {ρ shift : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (R : VisitRoom S shift B.width)
    (j : PullLabel E) (b : Bool) : raw B L ρ j b + shift ∈ Ioo (0:ℝ) 1 := by
  have bound := abs_lt.mp (raw_bound B L hr hw j b)
  constructor <;> linarith [R.left (visitCenter E j b), R.right (visitCenter E j b)]

/-- Compare every pair of visits, including fresh against old, with the exact
three-slot order about the old centers. A positive shift can keep the seam
outside all visit bands even if a source visit was initially zero. -/
theorem raw_lex {ρ shift : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (R : VisitRoom S shift B.width)
    (i j : PullLabel E) (b c : Bool) :
    Int.fract (raw B L ρ i b + shift) < Int.fract (raw B L ρ j c + shift) ↔
    S.visit (visitCenter E i b) < S.visit (visitCenter E j c) ∨
      visitCenter E i b = visitCenter E j c ∧ visitSlot B i b < visitSlot B j c := by
  have frac (j : PullLabel E) (b : Bool) := Int.fract_eq_self.mpr
    (Ioo_subset_Ico_self (raw_in_period B L hr hw R j b))
  rw [frac,frac,add_lt_add_iff_right]
  have gap (i j : PullLabel E) (b c : Bool) (h : S.visit (visitCenter E i b)<S.visit (visitCenter E j c)) :
      raw B L ρ i b < raw B L ρ j c := by
    have sep := R.separate _ _ h
    linarith [(abs_lt.mp (raw_bound B L hr hw i b)).2,(abs_lt.mp (raw_bound B L hr hw j c)).1]
  rcases lt_trichotomy (S.visit (visitCenter E i b)) (S.visit (visitCenter E j c)) with h|h|h
  · exact ⟨fun _ => .inl h,fun _ => gap _ _ _ _ h⟩
  · have eq := S.distinct h
    rw [raw_affine B L,raw_affine B L,eq]
    simp only [lt_self_iff_false,true_and,false_or,add_lt_add_iff_left]
    have pos : 0 < amplitude B L ρ (visitCenter E j c) := by
      unfold amplitude
      split
      · exact sub_pos.mpr (pivot_beyond B L)
      · exact half_pos hr
    rw [mul_lt_mul_iff_right₀ pos]
    exact Int.cast_lt
  · constructor
    · intro reverse
      exact (lt_asymm reverse (gap _ _ _ _ h)).elim
    · rintro (reverse|⟨eq,_⟩)
      · exact (lt_asymm reverse h).elim
      · rw [eq] at h
        exact (lt_irrefl _ h).elim
end
end KnotRemanence.Oriented.EdgeStrip.Selected
