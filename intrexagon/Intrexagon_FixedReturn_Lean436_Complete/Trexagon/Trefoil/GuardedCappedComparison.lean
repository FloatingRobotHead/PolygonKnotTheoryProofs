import TrexagonCompat
import Trefoil.AmbientPrivateCaps
import Trefoil.SectionCProgress

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle GraphMetric
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}
variable {i : Fin P.index.m} {m : P.RoomMargin} {z : Marks}
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

structure Guard.Inner (guard : Guard m) (i : Fin P.index.m) where
  room : Set Space
  open_room : IsOpen room
  contains : F.solidBox D[i]⊆room
  sourceRoom : room⊆P.rooms (P.index.returned i)
  localSource : ∀ s∈Icc P.L P.U, K.curve s∈room → s∈ball (P.site i) (P.boxes.tolerance (P.index.returned i))
  width : ℝ
  positive : 0<width
  bound : width≤guard.radius
  buffer : ∀ x y, y∈room → dist x y<width → x∈guard.room i

theorem Guard.inner (guard : Guard m) (i : Fin P.index.m) (O : P.CapObserver i) :
    ∃ U : guard.Inner i, U.room⊆P.rooms (P.index.returned i) := by
  let S := F.solidBox D[i]
  have comp : IsCompact S := (isCompact_Icc.prod (isCompact_closedBall (0:ℂ) 1)).image D[i].model.box.continuous
  obtain ⟨r,rp,near⟩ := comp.exists_cthickening_subset_open (guard.opened i) (guard.contains i)
  let η := min guard.radius (r/3)
  have pos : 0<η := lt_min guard.pos (by positivity)
  let V := ball (P.site i) (P.boxes.tolerance (P.index.returned i))
  let remote := K.curve '' (Icc P.L P.U ∩ Vᶜ)
  have closed : IsClosed remote := ((isCompact_Icc.inter_right isOpen_ball.isClosed_compl).image
    (K.analytic.contDiff (n:=1)).continuous).isClosed
  have clean : S⊆remoteᶜ := by
    rintro _ hs ⟨s,⟨win,far⟩,rfl⟩
    obtain ⟨v,eq⟩ := P.boxes.source_witness P.short (P.index.returned i) win hs
    apply far
    rw [←eq]
    simpa only [V,mem_ball,Real.dist_eq] using! D[i].model.source_near v
  let work := thickening η S ∩ (P.rooms (P.index.returned i) ∩ remoteᶜ)
  have incl : S⊆work := subset_inter (self_subset_thickening pos S)
    (subset_inter (P.boxes.exhaustive (P.index.returned i)).2.2.2.2.2.1 clean)
  have wr : work⊆P.rooms (P.index.returned i) := fun _ h => h.2.1
  refine ⟨⟨work,isOpen_thickening.inter (O.opened.inter closed.isOpen_compl),incl,wr,?_,η,pos,min_le_left ..,?_⟩,wr⟩
  · intro s win here
    by_contra far
    exact here.2.2 ⟨s,⟨win,far⟩,rfl⟩
  intro x y hy small
  obtain ⟨u,hu,close⟩ := mem_thickening_iff.mp hy.1
  apply near
  apply mem_cthickening_of_dist_le _ u r _ hu
  have gap := dist_triangle x y u
  have le : η≤r/3 := min_le_right ..
  linarith

namespace CapData
variable (C : P.CapData i z)

noncomputable def bent (b : Bool) : Set Space := range (C.sourceLeg b) ∪ range (C.returnLeg b)
noncomputable def flat (b : Bool) : Set Space := segment ℝ (C.sourceLeg b 0) (C.returnLeg b 0)

theorem bent_in_cell (A : PreparedPrivate i z m) (b : Bool) : C.bent b⊆C.capCell b :=
  union_subset (C.cell_legs A.plane A.cut b).1 (C.cell_legs A.plane A.cut b).2

theorem flat_in_cell (A : PreparedPrivate i z m) (b : Bool) : C.flat b⊆C.capCell b :=
  (C.cell_convex b).segment_subset ((C.cell_legs A.plane A.cut b).1 (mem_range_self 0))
    ((C.cell_legs A.plane A.cut b).2 (mem_range_self 0))

end CapData

structure GuardedComparison (A : PreparedPrivate i z m) (C : P.CapData i z)
    (O : P.CapObserver i) (guard : Guard m) (U : guard.Inner i) where
  capped : P.CappedComparison i z A C U.width
  adjust : Space ≃ₜ Space
  off : ∀ x, x∉U.room → adjust x=x
  straight : ∀ b, adjust '' C.bent b=C.flat b
  fixed : ∀ x, (∀ b : Bool, x∉U.room ∩ C.halfRoom b ∨
    CapData.orientedHeight O b x∉Ioo (CapData.orientedHeight O b (C.sourceLeg b 0))
      (CapData.orientedHeight O b (C.returnLeg b 0))) → adjust x=x

theorem guarded_comparison (ab : a<t) (O : P.CapObserver i) (guard : Guard m) (U : guard.Inner i) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ (A : PreparedPrivate i z m) (C : P.CapData i z),
      (∀ b : Bool, O.height (cutEnds (K:=K) b z).2<O.height (cutEnds (K:=K) b z).1) →
      Nonempty (GuardedComparison A C O guard U) := by
  filter_upwards [P.capped_comparison_near i ab U.positive] with z fit
  intro A C down
  obtain ⟨J⟩ := fit m A C
  obtain ⟨H,fix,arc⟩ := C.ambient_cap_pair A.plane A.cut O down U.open_room U.contains
  let W := (H false).trans (H true)
  have fixed (x : Space) (hx : ∀ b : Bool, x∉U.room ∩ C.halfRoom b ∨
      CapData.orientedHeight O b x∉Ioo (CapData.orientedHeight O b (C.sourceLeg b 0))
        (CapData.orientedHeight O b (C.returnLeg b 0))) : W x=x := by
    change H true (H false x)=x
    rw [fix false x (hx false),fix true x (hx true)]
  refine ⟨⟨J,W,fun x hx => fixed x (fun _ => Or.inl (fun h => hx h.1)),?_,fixed⟩⟩
  have same (g : Space ≃ₜ Space) (S : Set Space) (h : ∀ x∈S, g x=x) : g '' S=S := by
    calc g '' S = id '' S := image_congr h
         _ = S := image_id S
  intro b
  change (H true ∘ H false) '' C.bent b=C.flat b
  rw [image_comp]
  cases b
  · rw [show H false '' C.bent false=C.flat false from arc false]
    apply same
    intro x hx
    exact fix true x (.inl (fun h => disjoint_left.mp C.halfRoom_disjoint
      (C.cell_in_halfRoom false (C.flat_in_cell A false hx)) h.2))
  · have id : H false '' C.bent true=C.bent true := by
      apply same
      intro x hx
      exact fix false x (.inl (fun h => disjoint_left.mp C.halfRoom_disjoint h.2
        (C.cell_in_halfRoom true (C.bent_in_cell A true hx))))
    rw [id]; exact arc true

namespace GuardedComparison
variable {A : PreparedPrivate i z m} {C : P.CapData i z} {O : P.CapObserver i} {guard : Guard m} {U : guard.Inner i}
variable (T : GuardedComparison A C O guard U)

noncomputable def map : Space ≃ₜ Space := (A.motion.map 1).trans (T.adjust.trans T.capped.map.symm)

private noncomputable def correction : Space ≃ₜ Space := T.capped.map.trans (T.adjust.trans T.capped.map.symm)

private theorem small_inverse (x : Space) : dist (T.capped.map.symm x) x≤guard.radius := by
  have close := (T.capped.small (T.capped.map.symm x)).le.trans U.bound
  simpa only [Homeomorph.apply_symm_apply,dist_comm] using! close

private theorem correction_supported (x : Space) (off : x∉guard.room i) : T.correction x=x := by
  have out : T.capped.map x∉U.room := fun h => off (U.buffer x _ h (by rw [dist_comm]; exact T.capped.small x))
  change T.capped.map.symm (T.adjust (T.capped.map x))=x
  rw [T.off _ out,T.capped.map.symm_apply_apply]

private theorem factors : T.map=(A.motion.map 1).trans (T.capped.map.symm.trans T.correction) := by
  ext x
  simp [map,correction]

theorem inverse_rooms (ab : a<t) :
    ∀ j, P.site j∈F.later (P.site i) → MapsTo T.map.symm ((P.bandedDiagram ab).room j)
      (cthickening (m.width i) (K.curve '' F.later (P.site i))) := by
  apply m.inverse_rooms ab i
  intro j later x hx
  rw [T.factors]
  exact A.composite_inverse_bound guard 1 T.capped.map.symm T.correction T.small_inverse
    T.correction_supported j later x ((P.bandedDiagram ab).contained j hx)

theorem fits_of_trace (tr : T.map '' (closedArc K z.1.1 z.1.2 ∪ closedArc K z.2.1 z.2.2)=
    P.surgery i (fun _ => P.color i)) : A.FitsSurgery guard := by
  refine ⟨T.capped.map.symm,T.correction,T.small_inverse,T.correction_supported,?_⟩
  rw [←image_comp]
  rw [T.factors] at tr
  exact tr

end GuardedComparison
end
end Trefoil.Nondevelopable.WallData.ProtectedCube
