import PullVisitOrder
import KnotRemanence.GPVPlacedPacket
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}

/-- Label and endpoint bit of each raw geometric visit in the packet word. -/
def packetLabel (E : Selected S) : PullLabel E → Fin n ⊕ Fin 2
  | .inl j => .inl j.val
  | .inr none => .inl E.i
  | .inr (some false) => .inr 0
  | .inr (some true) => .inr 1

def packetEnd (E : Selected S) (p : Fin n × Bool → ℕ) : PullLabel E → Bool → Bool
  | .inl _, b => b
  | .inr none,b => if b then E.e else !E.e
  | .inr (some _),b => b == decide (p (E.i,!E.e)<p (E.j,true))

variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

theorem slot_range (j : PullLabel E) (b : Bool) : -1 ≤ visitSlot B j b ∧ visitSlot B j b ≤ 1 := by
  rcases j with j|(_|f) <;> cases b
  all_goals simp [visitSlot] <;> split <;> omega

/-- The integer position assigned by the GPV reducer equals the integer
center-and-slot expression of the geometric drawing, for every endpoint. -/
theorem packet_position (p : Fin n × Bool → ℕ) (k : PullLabel E) (b : Bool) :
    (chordPullPosition p E.i E.j E.e (decide (0<B.k))
      (packetLabel E k,packetEnd E p k b) : ℤ) =
      4*(p (visitCenter E k b) : ℤ)+2+visitSlot B k b := by
  rcases k with j|(_|f)
  · simp [chordPullPosition,packetLabel,packetEnd,visitCenter,visitSlot,j.property]
  · cases b <;> cases eh : E.e <;> simp [chordPullPosition,packetLabel,packetEnd,visitCenter,visitSlot,eh] <;> omega
  · cases b <;> cases f <;> cases pos : decide (p (E.i,!E.e)<p (E.j,true)) <;> cases dir : decide (0<B.k) <;>
      simp [chordPullPosition,packetLabel,packetEnd,visitCenter,visitSlot,pos,dir] <;> omega

/-- The GPV packet positions and the complete geometric shadow have exactly
the same based strict order, under the endpoint correspondence above. -/
theorem packet_order (p : Fin n × Bool → ℕ) (order : ∀ q r, p q < p r ↔ S.visit q < S.visit r)
    {ρ shift : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (room : VisitRoom S shift B.width)
    (i j : PullLabel E) (b c : Bool) :
    chordPullPosition p E.i E.j E.e (decide (0<B.k)) (packetLabel E i,packetEnd E p i b) <
      chordPullPosition p E.i E.j E.e (decide (0<B.k)) (packetLabel E j,packetEnd E p j c) ↔
    Int.fract (raw B L ρ i b + shift) < Int.fract (raw B L ρ j c + shift) := by
  rw [←Int.ofNat_lt,packet_position B,packet_position B,raw_lex B L hr hw room]
  have inj : Function.Injective p := by
    intro q r eq
    apply S.distinct
    apply le_antisymm <;> apply le_of_not_gt
    · intro h; exact (lt_irrefl _ (eq ▸ (order r q).mpr h))
    · intro h; exact (lt_irrefl _ (eq ▸ (order q r).mpr h))
  rw [←order,←inj.eq_iff]
  have ri := slot_range B i b
  have rj := slot_range B j c
  omega

end
end KnotRemanence.Oriented.EdgeStrip.Selected
