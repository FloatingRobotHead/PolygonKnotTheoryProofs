import TrexagonCompat
import NondevelopableUniformGeometry

namespace Trefoil.Nondevelopable
open Set Filter GraphMetric CylinderGluing IntervalPartition OneHole.Extraction
open scoped Topology
noncomputable section

private theorem affine_time_range {l r : ℝ} (lr : l<r) :
    range (fun s : Time => l+(s:ℝ)*(r-l))=Icc l r := by
  let q : C(Time,ℝ) := ⟨fun s => l+(s:ℝ)*(r-l),by fun_prop⟩
  have mono : StrictMono q := by
    intro s t st
    change l+(s:ℝ)*(r-l)<l+(t:ℝ)*(r-l)
    exact add_lt_add_right (mul_lt_mul_of_pos_right (show (s:ℝ)<(t:ℝ) from st)
      (sub_pos.mpr lr)) l
  simpa [q] using! monotone_source_range q mono

private theorem sourceEdge_range (K : AnalyticKnot) {l r : ℝ} (lr : l<r) :
    range (fun s : Time => sourceEdge K (l,r) s)=K.curve '' Icc l r := by
  rw [←affine_time_range lr,←range_comp]
  rfl

private theorem lineEdge_fraction_range (P Q : Space) {l r : ℝ} (lr : l<r) :
    range (fun s : Time => lineEdge (edge P Q l) (edge P Q r) s)=
      edge P Q '' Icc l r := by
  rw [←affine_time_range lr,←range_comp]
  apply congrArg range
  funext s
  dsimp [lineEdge,edge]
  module

private theorem edge_reverse_image (P Q : Space) :
    edge Q P '' Icc (0:ℝ) 1=edge P Q '' Icc (0:ℝ) 1 := by
  have reverse (s : ℝ) : edge Q P s=edge P Q (1-s) := by
    dsimp [edge]
    module
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,(reverse s).symm⟩
  · rintro ⟨s,hs,rfl⟩
    exact ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,by rw [reverse,sub_sub_cancel]⟩

private theorem image_interval_partition {n : ℕ} (f : ℝ → Space)
    {a b : ℝ} (left right : Fin n → ℝ) (ab : a<b)
    (lower : ∀ i, a<left i) (width : ∀ i, left i<right i)
    (upper : ∀ i, right i<b) (ordered : ∀ i j, i<j → right i<left j) :
    (⋃ i : Fin (n+1), f '' Icc (gapStart a right i) (gapEnd b left i)) ∪
      (⋃ j : Fin n, f '' Icc (left j) (right j))=f '' Icc a b := by
  rw [←image_iUnion,←image_iUnion,←image_union,
    full_union left right ab lower width upper ordered]

namespace WallData.SimultaneousBoxes
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

theorem eventually_source_holes (ab : a<d) :
    ∀ᶠ h in 𝓝 (0:ℝ), a<d+h ∧
      (∀ i, a<B.sourceLeft E i) ∧
      (∀ i, B.sourceLeft E i<B.sourceRight E i) ∧
      (∀ i, B.sourceRight E i<d+h) ∧
      (∀ i j, i<j → B.sourceRight E i<B.sourceLeft E j) := by
  obtain ⟨lower,width,upper,ordered⟩ := B.source_holes E ab
  have cont : ContinuousAt (fun h : ℝ => d+h) 0 := by fun_prop
  have endpoint : ∀ᶠ h in 𝓝 (0:ℝ), a<d+h :=
    continuousAt_const.eventually_lt cont (by simpa using! ab)
  have last : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, B.sourceRight E i<d+h :=
    Filter.eventually_all.mpr (fun i =>
      continuousAt_const.eventually_lt cont (by simpa using! upper i))
  filter_upwards [endpoint,last] with h ah last
  exact ⟨ah,lower,width,last,ordered⟩

theorem eventually_return_holes :
    ∀ᶠ h in 𝓝 (0:ℝ),
      (∀ i : Fin E.m, 0<B.faceFractions (E.returned i) h 0) ∧
      (∀ i : Fin E.m, B.faceFractions (E.returned i) h 0<
        B.faceFractions (E.returned i) h 1) ∧
      (∀ i : Fin E.m, B.faceFractions (E.returned i) h 1<1) ∧
      (∀ i j : Fin E.m, i<j → B.faceFractions (E.returned i) h 1<
        B.faceFractions (E.returned j) h 0) := by
  obtain ⟨lower,width,upper,ordered⟩ := B.return_holes E
  have cont (i : Fin E.m) (v : Time) :
      Continuous (fun h => B.faceFractions (E.returned i) h v) :=
    continuous_eval.comp ((B.faceFractions_continuous (E.returned i)).prodMk continuous_const)
  have atLeft (i : Fin E.m) : B.faceFractions (E.returned i) 0 0=B.returnLeft E i := by
    rw [B.faceFractions_zero]
    norm_num [WallData.ChartedResolution.baseFraction,returnLeft,sub_eq_add_neg]
  have atRight (i : Fin E.m) : B.faceFractions (E.returned i) 0 1=B.returnRight E i := by
    rw [B.faceFractions_zero]
    norm_num [WallData.ChartedResolution.baseFraction,returnRight]
  have lo : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i : Fin E.m, 0<B.faceFractions (E.returned i) h 0 :=
    Filter.eventually_all.mpr (fun i => continuousAt_const.eventually_lt (cont i 0).continuousAt
      (by rw [atLeft]; exact lower i))
  have hi : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i : Fin E.m, B.faceFractions (E.returned i) h 1<1 :=
    Filter.eventually_all.mpr (fun i => (cont i 1).continuousAt.eventually_lt continuousAt_const
      (by rw [atRight]; exact upper i))
  have apart : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i j : Fin E.m, i<j →
      B.faceFractions (E.returned i) h 1<B.faceFractions (E.returned j) h 0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases ij : i<j
    · filter_upwards [(cont i 1).continuousAt.eventually_lt (cont j 0).continuousAt
        (by rw [atRight,atLeft]; exact ordered i j ij)] with h bound
      exact fun _ => bound
    · exact Filter.Eventually.of_forall (fun _ h => (ij h).elim)
  filter_upwards [lo,hi,apart] with h lower upper ordered
  exact ⟨lower,fun i => B.faceFractions_strictMono (E.returned i) h
    (show (0:Time)<1 by norm_num),upper,ordered⟩

private theorem source_box_range
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    K.curve '' Icc ((B.data j).model.source 0) ((B.data j).model.source 1)=
      range (strand (B.data j).model.box 0 1 (B.data j).model.first) := by
  rw [←(B.exhaustive j).2.2.2.2.1,←range_comp]
  apply congrArg range
  funext v
  simpa [strand,slabPoint] using! ((B.data j).model.source_eq v).symm

theorem source_trace_decomposition (ab : a<d) :
    ∀ᶠ h in 𝓝 (0:ℝ),
      K.curve '' Icc a (d+h)=
        (⋃ i : Fin (E.n+1), range (fun v : Time => sourceEdge K (B.sourceIntervals E h i) v)) ∪
        ⋃ j : WallData.Site (K:=K) (a:=a) (d:=d),
          range (strand (B.data j).model.box 0 1 (B.data j).model.first) := by
  filter_upwards [B.eventually_source_holes E ab] with h holes
  obtain ⟨ah,lower,width,upper,ordered⟩ := holes
  have bounds := gap_bounds (B.sourceLeft E) (B.sourceRight E) ah lower width upper ordered
  calc
    K.curve '' Icc a (d+h) =
        (⋃ i : Fin (E.n+1), K.curve '' Icc
          (gapStart a (B.sourceRight E) i) (gapEnd (d+h) (B.sourceLeft E) i)) ∪
        ⋃ j : Fin E.n, K.curve '' Icc (B.sourceLeft E j) (B.sourceRight E j) :=
      (image_interval_partition K.curve (B.sourceLeft E) (B.sourceRight E)
        ah lower width upper ordered).symm
    _ = _ := by
      congr 1
      · apply iUnion_congr
        intro i
        exact (sourceEdge_range K (bounds i).2.1).symm
      · calc
          (⋃ j : Fin E.n, K.curve '' Icc (B.sourceLeft E j) (B.sourceRight E j)) =
              ⋃ j : Fin E.n, range (strand (B.data (E.source j)).model.box 0 1
                (B.data (E.source j)).model.first) := by
            apply iUnion_congr
            intro j
            exact B.source_box_range (E.source j)
          _ = _ := E.source.surjective.iUnion_comp
            (fun j => range (strand (B.data j).model.box 0 1 (B.data j).model.first))

private theorem moving_return_box_range (h : ℝ)
    (mark : ∀ (j : WallData.Site (K:=K) (a:=a) (d:=d)) (v : Time),
      (B.data j).model.box (v.val,B.faceScreen j h v)=
        edge (K.curve a) (K.curve (d+h)) (B.faceFractions j h v))
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    edge (K.curve a) (K.curve (d+h)) '' Icc (B.faceFractions j h 0) (B.faceFractions j h 1)=
      range (strand (B.data j).model.box 0 1 (B.faceScreen j h)) := by
  rw [←monotone_source_range (B.faceFractions j h) (B.faceFractions_strictMono j h),←range_comp]
  apply congrArg range
  funext v
  simpa [strand,slabPoint] using! (mark j v).symm

theorem return_trace_decomposition :
    ∀ᶠ h in 𝓝 (0:ℝ),
      edge (K.curve a) (K.curve (d+h)) '' Icc (0:ℝ) 1=
        (⋃ i : Fin (E.m+1), range (fun v : Time => lineEdge
          (edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h i).1)
          (edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h i).2) v)) ∪
        ⋃ j : WallData.Site (K:=K) (a:=a) (d:=d),
          range (strand (B.data j).model.box 0 1 (B.faceScreen j h)) := by
  filter_upwards [B.eventually_return_holes E,B.faceScreen_mark_eventually] with h holes mark
  obtain ⟨lower,width,upper,ordered⟩ := holes
  let left := fun i => B.faceFractions (E.returned i) h 0
  let right := fun i => B.faceFractions (E.returned i) h 1
  have bounds := gap_bounds left right zero_lt_one lower width upper ordered
  calc
    edge (K.curve a) (K.curve (d+h)) '' Icc (0:ℝ) 1=
        (⋃ i : Fin (E.m+1), edge (K.curve a) (K.curve (d+h)) ''
          Icc (gapStart 0 right i) (gapEnd 1 left i)) ∪
        ⋃ j : Fin E.m, edge (K.curve a) (K.curve (d+h)) '' Icc (left j) (right j) :=
      (image_interval_partition (edge (K.curve a) (K.curve (d+h))) left right
        zero_lt_one lower width upper ordered).symm
    _ = _ := by
      congr 1
      · apply iUnion_congr
        intro i
        exact (lineEdge_fraction_range (K.curve a) (K.curve (d+h)) (bounds i).2.1).symm
      · calc
          (⋃ j : Fin E.m, edge (K.curve a) (K.curve (d+h)) '' Icc (left j) (right j)) =
              ⋃ j : Fin E.m, range (strand (B.data (E.returned j)).model.box 0 1
                (B.faceScreen (E.returned j) h)) := by
            apply iUnion_congr
            intro j
            exact B.moving_return_box_range h mark (E.returned j)
          _ = _ := E.returned.surjective.iUnion_comp
            (fun j => range (strand (B.data j).model.box 0 1 (B.faceScreen j h)))

theorem shortcut_trace_decomposition (ab : a<d) :
    ∀ᶠ h in 𝓝 (0:ℝ), shortcut K a (d+h)=
      assembledTrace (B.movingExterior E h) (fun j => (B.data j).model.box)
        (fun _ => 0) (fun _ => 1) (fun j => (B.data j).model.first)
        (fun j => B.faceScreen j h) := by
  filter_upwards [B.source_trace_decomposition E ab,B.return_trace_decomposition E]
    with h source returned
  rw [shortcut,edge_reverse_image,source,returned]
  simp only [assembledTrace,movingExterior,Set.iUnion_sum,Sum.elim_inl,Sum.elim_inr,
    iUnion_union_distrib]
  ac_rfl

end WallData.SimultaneousBoxes
end
end Trefoil.Nondevelopable
