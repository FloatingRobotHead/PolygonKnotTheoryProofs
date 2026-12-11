import TrexagonCompat
import NondevelopableUniformGeometry

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Filter GraphMetric IntervalPartition OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

private theorem movingReturn_start_of_base_zero (h : ℝ) (j : Fin (E.m+1))
    (base : (B.returnIntervals E j).1=0) : (B.movingReturnIntervals E h j).1=0 := by
  have no : ¬0<j.val := by
    intro positive
    have eq : B.returnRight E ⟨j.val-1,by omega⟩=0 := by
      simpa only [returnIntervals,gapStart,dif_pos positive] using! base
    have holes := B.return_holes E
    have nonzero := (holes.1 ⟨j.val-1,by omega⟩).trans (holes.2.1 ⟨j.val-1,by omega⟩)
    rw [eq] at nonzero
    exact lt_irrefl _ nonzero
  simp only [movingReturnIntervals,gapStart,dif_neg no]

private theorem movingReturn_end_of_base_one (h : ℝ) (j : Fin (E.m+1))
    (base : (B.returnIntervals E j).2=1) : (B.movingReturnIntervals E h j).2=1 := by
  have no : ¬j.val<E.m := by
    intro internal
    have eq : B.returnLeft E ⟨j.val,internal⟩=1 := by
      simpa only [returnIntervals,gapEnd,dif_pos internal] using! base
    have holes := B.return_holes E
    have less := (holes.2.1 ⟨j.val,internal⟩).trans (holes.2.2.1 ⟨j.val,internal⟩)
    rw [eq] at less
    exact lt_irrefl _ less
  simp only [movingReturnIntervals,gapEnd,dif_neg no]

private theorem movingSource_end_of_base_terminal (ab : a<d) (h : ℝ) (i : Fin (E.n+1))
    (base : (B.sourceIntervals E 0 i).2=d) : (B.sourceIntervals E h i).2=d+h := by
  have no : ¬i.val<E.n := by
    intro internal
    have eq : B.sourceLeft E ⟨i.val,internal⟩=d := by
      simpa only [sourceIntervals,gapEnd,dif_pos internal] using! base
    have holes := B.source_holes E ab
    have less := (holes.2.1 ⟨i.val,internal⟩).trans (holes.2.2.1 ⟨i.val,internal⟩)
    rw [eq] at less
    exact lt_irrefl _ less
  simp only [sourceIntervals,gapEnd,dif_neg no]

theorem movingExterior_preserves_coincidences (ab : a<d) (h : ℝ) :
    ∀ i j (s t : Time), B.baseExterior E i s=B.baseExterior E j t →
      B.movingExterior E h i s=B.movingExterior E h j t := by
  obtain ⟨sourceOrder,sourceInside,sourceApart⟩ := B.source_interval_properties E ab
  obtain ⟨returnOrder,returnInside,returnApart⟩ := B.return_interval_properties E
  have attachmentsLeft (i : Fin (E.n+1)) (j : Fin (E.m+1))
      (si : (B.sourceIntervals E 0 i).1=a) (rj : (B.returnIntervals E j).1=0) :
      K.curve (B.sourceIntervals E h i).1=
        edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h j).1 := by
    have same : (B.sourceIntervals E h i).1=(B.sourceIntervals E 0 i).1 := rfl
    rw [same,si,B.movingReturn_start_of_base_zero E h j rj]
    simp [edge]
  have attachmentsRight (i : Fin (E.n+1)) (j : Fin (E.m+1))
      (si : (B.sourceIntervals E 0 i).2=d) (rj : (B.returnIntervals E j).2=1) :
      K.curve (B.sourceIntervals E h i).2=
        edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h j).2 := by
    rw [B.movingSource_end_of_base_terminal E ab h i si,B.movingReturn_end_of_base_one E h j rj]
    simp [edge]
  have compatible := F.exterior_coincidences_match (B.sourceIntervals E 0) (B.returnIntervals E)
    sourceOrder sourceInside sourceApart (B.source_intervals_remove_sites E)
    returnOrder returnInside returnApart (B.sourceIntervals E h)
    (fun j => edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h j).1)
    (fun j => edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h j).2)
    attachmentsLeft attachmentsRight
  exact compatible

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
