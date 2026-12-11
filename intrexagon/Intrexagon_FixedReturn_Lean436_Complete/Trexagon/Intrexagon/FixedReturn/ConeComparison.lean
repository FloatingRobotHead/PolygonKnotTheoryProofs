import Intrexagon.FixedReturn.CornerClearance
import Intrexagon.FixedReturn.ProtectedContraction

/-!
# Clearing the actual early loop while protecting the late loop

The protected set is constructed explicitly from the untouched late arc,
previous chords, both closed corner triangles, and a closed crossing
neighborhood.  The weak-plane corner lemmas supply the necessary triangle
clearances from actual active-chord attachment conditions.  The resulting
ambient isotopy clears the full early loop from the full late cone except at
the shared crossing point.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole OneHole.Extraction
open scoped Topology
open private trimmed_sub_triangle from SmoothedDiskPiercing
noncomputable section

theorem triangle_weights {P B R x : Space} (hx : x∈triangleDisk P B R) :
    ∃ α β γ : ℝ, 0≤α ∧ 0≤β ∧ 0≤γ ∧ α+β+γ=1 ∧
      x=α • P+β • B+γ • R := by
  obtain ⟨⟨i,j⟩,rfl⟩ := hx
  refine ⟨(1-(j:ℝ))*(1-(i:ℝ)),(1-(j:ℝ))*(i:ℝ),(j:ℝ),
    mul_nonneg (sub_nonneg.mpr j.property.2) (sub_nonneg.mpr i.property.2),
    mul_nonneg (sub_nonneg.mpr j.property.2) i.property.1,j.property.1,by ring,?_⟩
  change edge (edge P B i) R j=_
  unfold edge; module

theorem triangle_mem_of_weights {P B R x : Space} {α β γ : ℝ}
    (ap : 0≤α) (bp : 0≤β) (gp : 0≤γ) (total : α+β+γ=1)
    (eq : x=α • P+β • B+γ • R) : x∈triangleDisk P B R := by
  apply trimmed_sub_triangle P B R 0
  refine ⟨β,γ,bp,gp,add_nonneg bp gp,by linarith,?_⟩
  rw [eq,show α=1-β-γ by linarith]; module

theorem triangle_convex (P B R : Space) : Convex ℝ (triangleDisk P B R) := by
  intro x hx y hy u v hu hv uv
  obtain ⟨α,β,γ,ap,bp,gp,total,xeq⟩ := triangle_weights hx
  obtain ⟨α',β',γ',ap',bp',gp',total',yeq⟩ := triangle_weights hy
  apply triangle_mem_of_weights
    (add_nonneg (mul_nonneg hu ap) (mul_nonneg hv ap'))
    (add_nonneg (mul_nonneg hu bp) (mul_nonneg hv bp'))
    (add_nonneg (mul_nonneg hu gp) (mul_nonneg hv gp'))
    (show (u*α+v*α')+(u*β+v*β')+(u*γ+v*γ')=1 by
      nlinarith [congrArg (fun x : ℝ => u*x) total,congrArg (fun x : ℝ => v*x) total'])
  rw [xeq,yeq]; module

theorem sweep_subset_triangle {P B R : Space} {S : Set Space}
    (sub : S ⊆ triangleDisk P B R) :
    AlignedCut.sweep B S ⊆ triangleDisk P B R := by
  rintro x ⟨t,ht,E,hE,rfl⟩
  exact (triangle_convex P B R) (show B∈triangleDisk P B R from ⟨(1,0),by simp [edge]⟩)
    (sub hE) (sub_nonneg.mpr ht.2) ht.1 (by ring)


theorem triangle_compact (P A C : Space) : IsCompact (triangleDisk P A C) := by
  apply isCompact_range
  change Continuous (fun z : Time × Time => edge (edge P A z.1) C z.2)
  unfold edge
  fun_prop

def cornerArms (P A C : Space) : Set Space := seg P A ∪ seg P C

theorem cornerArms_subset_triangle (P A C : Space) :
    cornerArms P A C ⊆ triangleDisk P A C := by
  rintro Y (⟨t, rfl⟩ | ⟨t, rfl⟩)
  · exact ⟨(t, 0), by simp [edge]⟩
  · exact ⟨(0, t), by simp [edge]⟩

theorem cornerArms_compact (P A C : Space) : IsCompact (cornerArms P A C) := by
  have compact (Y : Space) : IsCompact (seg P Y) := by
    apply isCompact_range
    change Continuous (fun t : Time => edge P Y t)
    unfold edge
    fun_prop
  exact (compact A).union (compact C)

/-- The opposite closed triangles share only the crossing point. -/
theorem opposite_triangles_meet_only_at_crossing
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    triangleDisk P (K.curve a) (K.curve l) ∩
      triangleDisk P (K.curve b) (K.curve r) ⊆ {P} := by
  obtain ⟨H, hB, hR, hA, hL⟩ := sector_separator (K.curve a) (K.curve l) (K.curve r)
    (K.curve b) P (deriv K.curve b) (cut.corner_frame hw pa) hv hw pl pa
  intro Y hY
  obtain ⟨α,β,γ,ap,bp,gp,total,eq⟩ := triangle_weights hY.1
  obtain ⟨α',β',γ',ap',bp',gp',total',eq'⟩ := triangle_weights hY.2
  have late_value : 0 ≤ H (Y-P) := by
    have rep : Y-P = β' • (K.curve b-P)+γ' • (K.curve r-P) := by
      rw [eq', show α'=1-β'-γ' by linarith]
      module
    simpa only [rep, map_add, map_smul, smul_eq_mul, hB, hR, mul_one] using
      add_nonneg bp' gp'
  have early_value : H (Y-P) = β*H (K.curve a-P)+γ*H (K.curve l-P) := by
    have rep : Y-P = β • (K.curve a-P)+γ • (K.curve l-P) := by
      rw [eq, show α=1-β-γ by linarith]
      module
    simp only [rep, map_add, map_smul, smul_eq_mul]
  have bz : β = 0 := by
    by_contra nz
    have strict := mul_neg_of_pos_of_neg (lt_of_le_of_ne bp (Ne.symm nz)) hA
    have weak := mul_nonpos_of_nonneg_of_nonpos gp hL.le
    linarith
  have gz : γ = 0 := by
    by_contra nz
    have strict := mul_neg_of_pos_of_neg (lt_of_le_of_ne gp (Ne.symm nz)) hL
    rw [bz, zero_mul, zero_add] at early_value
    linarith
  have ao : α = 1 := by linarith
  change Y = P
  simpa only [bz, gz, ao, one_smul, zero_smul, add_zero] using eq

theorem ambient_fixing_union {P S T Q : Set Space}
    (motion : AmbientIsotopicFixing P S T) (fixed : Q ⊆ P) :
    AmbientIsotopicFixing P (S ∪ Q) (T ∪ Q) := by
  obtain ⟨H, forward, inverse, start, fixes, finish⟩ := motion
  refine ⟨H, forward, inverse, start, fixes, ?_⟩
  rw [image_union, finish]
  have same : (H 1) '' Q = Q := by
    apply Set.Subset.antisymm
    · rintro _ ⟨Y, hY, rfl⟩
      simpa only [fixes 1 Y (fixed hY)] using hY
    · intro Y hY
      exact ⟨Y, hY, fixes 1 Y (fixed hY)⟩
  rw [same]

/-- The concrete protected set used by the manuscript's cone clearing. -/
def cornerProtection (P A C D F : Space) (T J B : Set Space) : Set Space :=
  T ∪ J ∪ triangleDisk P A C ∪ triangleDisk P F D ∪ B

def contractedEarlyTrace (M P A C : Space) (R J : Set Space)
    (χ : Space → ℝ) (ε : ℝ) : Set Space :=
  ((fun Y => Y+(ε*χ Y) • (M-Y)) '' R ∪ J) ∪ cornerArms P A C

/-- The full actual early loop can be cleared from the full late cone except
at the unchanged crossing.  The assumptions on CD are precisely additional
intersection exclusions for the singular trace; artificial closures are not
required to be disjoint from it. -/
theorem clear_actual_early_loop
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    {R J B : Set Space} (retained_compact : IsCompact R) (chords_compact : IsCompact J)
    (ball_closed : IsClosed B) (retained : R ⊆ originalArc K a l)
    (early_active : R ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve l})
    (late_active : originalArc K r b ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve r})
    (earlier_clear : Disjoint J
      (AlignedCut.sweep (K.curve b) (originalArc K r b) ∪ triangleDisk P (K.curve b) (K.curve r)))
    (crossing_clear : Disjoint R B)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    ∃ (χ : Space → ℝ) (ε : ℝ), ε∈Ioo (0:ℝ) 1 ∧
      LipschitzWith 1 χ ∧ HasCompactSupport χ ∧
      AmbientIsotopicFixing
        (cornerProtection P (K.curve a) (K.curve l) (K.curve r) (K.curve b)
          (originalArc K r b) J B)
        ((R ∪ J) ∪ cornerArms P (K.curve a) (K.curve l))
        (contractedEarlyTrace ((1/2:ℝ) • (K.curve a+K.curve l))
          P (K.curve a) (K.curve l) R J χ ε) ∧
      IsCompact (contractedEarlyTrace ((1/2:ℝ) • (K.curve a+K.curve l))
        P (K.curve a) (K.curve l) R J χ ε) ∧
      AlignedCut.sweep (K.curve b)
        (originalArc K r b ∪ cornerArms P (K.curve b) (K.curve r)) ∩
          contractedEarlyTrace ((1/2:ℝ) • (K.curve a+K.curve l))
            P (K.curve a) (K.curve l) R J χ ε ⊆ {P} := by
  let T := originalArc K r b
  let earlyTriangle := triangleDisk P (K.curve a) (K.curve l)
  let lateTriangle := triangleDisk P (K.curve b) (K.curve r)
  let fixedSet := cornerProtection P (K.curve a) (K.curve l) (K.curve r) (K.curve b) T J B
  let cone := AlignedCut.sweep (K.curve b) T
  have Tcompact : IsCompact T :=
    isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous
  have fixed_closed : IsClosed fixedSet :=
    (((Tcompact.isClosed.union chords_compact.isClosed).union
      (triangle_compact P (K.curve a) (K.curve l)).isClosed).union
      (triangle_compact P (K.curve b) (K.curve r)).isClosed).union ball_closed
  have retained_late_clear : Disjoint R T := by
    apply Set.disjoint_left.mpr
    intro Y hY hT
    obtain ⟨s,hs,rfl⟩ := retained hY
    obtain ⟨t,ht,same⟩ := hT
    exact curve_distinct_short K
      (by linarith [hs.2, ht.1, cut.order.2.1] : s<t)
      (by linarith [hs.1, ht.2, cut.order.2.2.2]) same
  have retained_corner : Disjoint R lateTriangle :=
    retained_originals_miss_late_triangle cut noHex retained early_active hv hw pl pa
  have early_triangle_clear : Disjoint cone earlyTriangle :=
    late_cone_misses_early_triangle cut noHex late_active hv hw pl pa
  obtain ⟨chord_cone, chord_corner⟩ := disjoint_union_right.mp earlier_clear
  have protected_clear : Disjoint (R ∩ fixedSet) cone := by
    apply Set.disjoint_left.mpr
    intro Y hY on_cone
    rcases hY.2 with (((late | chord) | early_triangle) | late_triangle) | in_ball
    · exact Set.disjoint_left.mp retained_late_clear hY.1 late
    · exact Set.disjoint_left.mp chord_cone chord on_cone
    · exact Set.disjoint_left.mp early_triangle_clear on_cone early_triangle
    · exact Set.disjoint_left.mp retained_corner hY.1 late_triangle
    · exact Set.disjoint_left.mp crossing_clear hY.1 in_ball
  have chords_fixed : J ⊆ fixedSet := fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
  have corner_fixed : lateTriangle ⊆ fixedSet := fun _ h => Or.inl (Or.inr h)
  obtain ⟨χ,ε,he,lip,support,bounds,zero_iff,motion,cleared⟩ :=
    protected_early_path_contraction cut noHex retained_compact fixed_closed retained
      chords_fixed corner_fixed protected_clear chord_cone
      (disjoint_union_left.mpr ⟨retained_corner, chord_corner⟩)
  let moved : Set Space := (fun Y => Y+(ε*χ Y) • (((1/2:ℝ) • (K.curve a+K.curve l))-Y)) '' R ∪ J
  have arms_fixed : cornerArms P (K.curve a) (K.curve l) ⊆ fixedSet :=
    fun Y hY => Or.inl (Or.inl (Or.inr (cornerArms_subset_triangle _ _ _ hY)))
  have full_motion := ambient_fixing_union motion arms_fixed
  have moved_compact : IsCompact moved := by
    obtain ⟨H,_,_,_,_,finish⟩ := motion
    dsimp only [moved]
    rw [←finish]
    exact (retained_compact.union chords_compact).image (H 1).continuous
  have cone_bound : AlignedCut.sweep (K.curve b)
      (T ∪ cornerArms P (K.curve b) (K.curve r)) ⊆ cone ∪ lateTriangle := by
    rintro Y ⟨t,ht,Z,(late | arm),eq⟩
    · exact Or.inl ⟨t,ht,Z,late,eq⟩
    · exact Or.inr (sweep_subset_triangle (cornerArms_subset_triangle P (K.curve b) (K.curve r))
        ⟨t,ht,Z,arm,eq⟩)
  refine ⟨χ,ε,he,lip,support,full_motion,
    moved_compact.union (cornerArms_compact P (K.curve a) (K.curve l)), ?_⟩
  intro Y hY
  rcases hY.2 with in_moved | arm
  · exact (Set.disjoint_left.mp cleared in_moved (cone_bound hY.1)).elim
  · have early_tri := cornerArms_subset_triangle P (K.curve a) (K.curve l) arm
    rcases cone_bound hY.1 with in_cone | in_corner
    · exact (Set.disjoint_left.mp early_triangle_clear in_cone early_tri).elim
    · exact opposite_triangles_meet_only_at_crossing cut hv hw pl pa ⟨early_tri,in_corner⟩

end
end Trefoil.FixedReturn
