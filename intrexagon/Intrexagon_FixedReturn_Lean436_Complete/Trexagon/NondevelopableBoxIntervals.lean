import TrexagonCompat
import NondevelopableSimultaneousBoxes
import NondevelopableBoxReturnTrace
import NondevelopableIntervalPartition

namespace Trefoil.Nondevelopable
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

theorem interval_order_of_disjoint {l r L R c C : ℝ}
    (lo : c∈Ioo l r) (hi : C∈Ioo L R) (order : c<C)
    (apart : Disjoint (Icc l r) (Icc L R)) : r<L := by
  apply lt_of_not_ge
  intro overlap
  apply disjoint_left.mp apart
    (show max l L∈Icc l r from ⟨le_max_left ..,max_le (lo.1.trans lo.2).le overlap⟩)
  exact ⟨le_max_right ..,max_le ((lo.1.trans order).trans hi.2).le (hi.1.trans hi.2).le⟩

namespace WallData.SimultaneousBoxes
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O)

theorem source_interval_in_solid (i : WallData.Site (K:=K) (a:=a) (d:=d)) {s : ℝ}
    (hs : s∈Icc ((B.data i).model.source 0) ((B.data i).model.source 1)) :
    K.curve s∈F.solidBox (B.data i) := by
  have ranges := (B.exhaustive i).2.2.2.2.1
  rw [←ranges] at hs
  obtain ⟨v,rfl⟩ := hs
  refine ⟨(v.val,(B.data i).model.first v),⟨v.property,?_⟩,(B.data i).model.source_eq v⟩
  simpa using! ((B.data i).model.source_inside v).le

theorem source_intervals_disjoint : Pairwise
    (fun i j : WallData.Site (K:=K) (a:=a) (d:=d) =>
      Disjoint (Icc ((B.data i).model.source 0) ((B.data i).model.source 1))
        (Icc ((B.data j).model.source 0) ((B.data j).model.source 1))) := by
  intro i j ne
  apply disjoint_left.mpr
  intro s hi hj
  exact disjoint_left.mp (B.disjoint ne) (B.source_interval_in_solid i hi) (B.source_interval_in_solid j hj)

theorem source_intervals_ordered {i j : WallData.Site (K:=K) (a:=a) (d:=d)}
    (order : i.val<j.val) : (B.data i).model.source 1<(B.data j).model.source 0 := by
  have ne : i≠j := by intro eq; exact order.ne (congrArg Subtype.val eq)
  exact interval_order_of_disjoint
    ⟨(B.exhaustive i).2.1,(B.exhaustive i).2.2.1⟩
    ⟨(B.exhaustive j).2.1,(B.exhaustive j).2.2.1⟩
    order (B.source_intervals_disjoint ne)

theorem source_interval_bounds (i : WallData.Site (K:=K) (a:=a) (d:=d)) :
    a<(B.data i).model.source 0 ∧
      (B.data i).model.source 0<(B.data i).model.source 1 ∧
      (B.data i).model.source 1<d :=
  ⟨((B.data i).source_inside_wall 0).1,
    ((B.exhaustive i).2.1).trans (B.exhaustive i).2.2.1,
    ((B.data i).source_inside_wall 1).2⟩

theorem return_interval_in_solid (i : WallData.Site (K:=K) (a:=a) (d:=d)) {q : ℝ}
    (hq : q∈Icc (F.x i.val-(B.data i).radius) (F.x i.val+(B.data i).radius)) :
    edge (K.curve a) (K.curve d) q∈F.solidBox (B.data i) := by
  let D := B.data i
  have mono : StrictMono D.baseFraction := by
    intro u v lt
    change F.x i.val+D.radius*(2*(u:ℝ)-1)<F.x i.val+D.radius*(2*(v:ℝ)-1)
    have uv : (u:ℝ)<v := lt
    nlinarith [D.radius_pos]
  have atZero : D.baseFraction 0=F.x i.val-D.radius := by
    norm_num [WallData.ChartedResolution.baseFraction]
    ring
  have atOne : D.baseFraction 1=F.x i.val+D.radius := by
    norm_num [WallData.ChartedResolution.baseFraction]
  have ranges := monotone_source_range D.baseFraction mono
  rw [atZero,atOne] at ranges
  rw [←ranges] at hq
  obtain ⟨v,rfl⟩ := hq
  rw [←D.base_return_eq]
  exact ⟨(v.val,0),⟨v.property,by simp⟩,rfl⟩

theorem return_intervals_disjoint : Pairwise
    (fun i j : WallData.Site (K:=K) (a:=a) (d:=d) =>
      Disjoint (Icc (F.x i.val-(B.data i).radius) (F.x i.val+(B.data i).radius))
        (Icc (F.x j.val-(B.data j).radius) (F.x j.val+(B.data j).radius))) := by
  intro i j ne
  apply disjoint_left.mpr
  intro q hi hj
  exact disjoint_left.mp (B.disjoint ne) (B.return_interval_in_solid i hi) (B.return_interval_in_solid j hj)

theorem return_intervals_ordered {i j : WallData.Site (K:=K) (a:=a) (d:=d)}
    (order : F.x i.val<F.x j.val) : F.x i.val+(B.data i).radius<F.x j.val-(B.data j).radius := by
  have ne : i≠j := by intro eq; exact order.ne (congrArg (fun k => F.x k.val) eq)
  apply interval_order_of_disjoint (c:=F.x i.val) (C:=F.x j.val)
    _ _ order (B.return_intervals_disjoint ne)
  · constructor <;> linarith [(B.data i).radius_pos]
  · constructor <;> linarith [(B.data j).radius_pos]

theorem return_interval_bounds (i : WallData.Site (K:=K) (a:=a) (d:=d)) :
    0<F.x i.val-(B.data i).radius ∧
      F.x i.val-(B.data i).radius<F.x i.val+(B.data i).radius ∧
      F.x i.val+(B.data i).radius<1 := by
  have left := (B.data i).radius_inside.trans_le (min_le_left ..)
  have right := (B.data i).radius_inside.trans_le (min_le_right ..)
  constructor
  · linarith
  constructor <;> linarith [(B.data i).radius_pos]

end WallData.SimultaneousBoxes
end
end Trefoil.Nondevelopable
