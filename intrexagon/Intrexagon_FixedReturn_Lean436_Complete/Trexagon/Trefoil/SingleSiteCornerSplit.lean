import TrexagonCompat
import RestoreSingleContact
import Trexagon

namespace Trefoil.OneHole.Extraction
open Set
open private opposite_sides_disjoint from TransferGeometry

private theorem reverse_open_edge (A P : Space) :
    edge P A '' Ioo (0:ℝ) 1 ⊆ edge A P '' Ioo 0 1 := by
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨1-k,⟨by linarith [hk.2],by linarith [hk.1]⟩,by unfold edge; module⟩

private theorem closedArc_open_side (K : AnalyticKnot) {a b : ℝ} (ab : a ≤ b) :
    closedArc K a b = K.curve '' Icc a b ∪ edge (K.curve b) (K.curve a) '' Ioo 0 1 := by
  apply Subset.antisymm _ (union_subset_union_right _ (image_mono Ioo_subset_Icc_self))
  rintro x (arc | ⟨z,hz,rfl⟩)
  · exact Or.inl arc
  · rcases hz.1.eq_or_lt with h | pos
    · subst z; exact Or.inl ⟨b,right_mem_Icc.mpr ab,by simp [edge]⟩
    rcases hz.2.eq_or_lt with h | lt
    · subst z; exact Or.inl ⟨a,left_mem_Icc.mpr ab,by simp [edge]⟩
    · exact Or.inr ⟨z,⟨pos,lt⟩,rfl⟩

theorem single_transverse_corner_loops_split_with_clearance (K : AnalyticKnot) (noHex : ¬ HasTrefoilHexagon K)
    {a t i : ℝ} (span : t < a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j = i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t - K.curve a, deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t - K.curve a, deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E →
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      simpleClosure K E.a l ∧ simpleClosure K r E.b ∧
        Disjoint (closedArc K E.a l) (closedArc K r E.b) ∧
        SphereSeparated (closedArc K E.a l) (closedArc K r E.b) ∧
        ∃ v ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
          let X := edge (K.curve l) (K.curve r) v
          X = edge (K.curve E.a) (K.curve E.b) w ∧
          (∀ g f : ℝ, f < 1 → Disjoint
            (Tangle.movingStrip X (K.curve E.a) (K.curve l) g f ∪
             Tangle.movingStrip X (K.curve E.b) (K.curve r) g f)
            (K.curve '' Icc E.a l ∪ K.curve '' Icc r E.b)) ∧
          ∀ g ∈ Ioo (0:ℝ) 1, SphereSeparated
            (K.curve '' Icc E.a l ∪ Tangle.cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
            (K.curve '' Icc r E.b ∪ Tangle.cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) := by
  obtain ⟨ε,ep,restore⟩ := straightening_with_open_sides_at_single_contact K span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc
  obtain ⟨v,hv,w,hw,hit,clear,transfer⟩ := restore E loc
  let l := (E.D.cut i).1
  let r := (E.D.cut i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve l
  let Q := K.curve r
  let S := K.curve '' Icc E.a l
  let T := K.curve '' Icc r E.b
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  obtain ⟨_,LP,Pb,bQ,QR,Ra⟩ := E.times
  have lr : l < r := li.trans ir
  have rb : r < E.b := rL.trans (LP.trans Pb)
  have turn : E.b < E.a+1 := (bQ.trans QR).trans Ra
  have arcs : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨u,hu,eq⟩
    exact curve_distinct_short K (hs.2.trans_lt (lr.trans_le hu.1))
      (by linarith [hs.1,hu.2]) eq
  have clearSides := clear 0 0 zero_lt_one
  have early : Disjoint (edge P A '' Ioo 0 1) (S ∪ T) :=
    clearSides.mono_left ((reverse_open_edge A P).trans
      (subset_union_right.trans subset_union_left))
  have late : Disjoint (edge B Q '' Ioo 0 1) (S ∪ T) :=
    clearSides.mono_left (subset_union_right.trans subset_union_right)
  have sc : simpleClosure K E.a l := early.mono_right subset_union_left
  have tc : simpleClosure K r E.b := late.mono_right subset_union_right
  have tr := E.D.transverse i loc.active.1 E.b loc.active.2
  have sides := (opposite_sides_disjoint hv hw hit tr).mono
    (image_mono Ioo_subset_Icc_self) (image_mono Ioo_subset_Icc_self)
  have apart : Disjoint (closedArc K E.a l) (closedArc K r E.b) := by
    rw [closedArc_open_side K al.le, closedArc_open_side K rb.le]
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨arcs,
      (late.mono_right subset_union_left).symm⟩,disjoint_union_right.mpr
        ⟨early.mono_right subset_union_right,sides⟩⟩
  have split : SphereSeparated (closedArc K E.a l) (closedArc K r E.b) := by
    by_contra linked
    exact noHex (trexagon_of_nonsplit_quad (a := E.a) (l := l) (r := r) (b := E.b)
      ⟨al,lr,rb,turn,⟨v,hv,w,hw,hit⟩,⟨E.b,by simp,tr⟩,sc,tc,apart,linked⟩)
  exact ⟨sc,tc,apart,split,v,hv,w,hw,hit,fun g f hf => (clear g f hf).mono_left
    (union_subset_union subset_union_left subset_union_left),fun g hg =>
    Classical.byContradiction (fun ns => transfer g hg ns split)⟩

theorem single_transverse_corner_loops_split (K : AnalyticKnot) (noHex : ¬ HasTrefoilHexagon K)
    {a t i : ℝ} (span : t < a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j = i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t - K.curve a, deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t - K.curve a, deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E →
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      simpleClosure K E.a l ∧ simpleClosure K r E.b ∧
        Disjoint (closedArc K E.a l) (closedArc K r E.b) ∧
        SphereSeparated (closedArc K E.a l) (closedArc K r E.b) ∧
        ∃ v ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
          let X := edge (K.curve l) (K.curve r) v
          X = edge (K.curve E.a) (K.curve E.b) w ∧
          ∀ g ∈ Ioo (0:ℝ) 1, SphereSeparated
            (K.curve '' Icc E.a l ∪ Tangle.cornerArc X (K.curve E.a) (K.curve l) g '' Icc (-1:ℝ) 1)
            (K.curve '' Icc r E.b ∪ Tangle.cornerArc X (K.curve E.b) (K.curve r) g '' Icc (-1:ℝ) 1) := by
  obtain ⟨ε,ep,restore⟩ := single_transverse_corner_loops_split_with_clearance K noHex span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc
  obtain ⟨sc,tc,dis,split,v,hv,w,hw,hit,_,corners⟩ := restore E loc
  exact ⟨sc,tc,dis,split,v,hv,w,hw,hit,corners⟩

end Trefoil.OneHole.Extraction
