import TrexagonCompat
import Trefoil.LocalizedSpectatorMarks
import Trefoil.AsymmetricSmoothing

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section
open private strand_in_disk from CrossingBands
open private edge_segment from Trefoil.AccessiblePhysicalSmoothing

private theorem return_marks_on_arms {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝 E.b, ∀ (j ρ : ℝ) (G : SpectatorSphereData E j ρ) (w : ℝ), w∈Icc (0:ℝ) 1 →
      edge (K.curve E.a) (K.curve s) w∈sphere (K.curve j) ρ →
      ∃ (e : Bool) (v : Time), edge (C.physicalPath s e).endPoint (C.physicalPath s e).returnFoot v.val =
        edge (K.curve E.a) (K.curve s) w := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.marks,C.cylinder_in_room,C.feet_order,small] with s marks room order sk
  intro j ρ G w hw on
  let A := K.curve E.a
  let B := K.curve s
  let rail := edge A B
  let p := C.returnFoot s false
  let q := C.returnFoot s true
  obtain ⟨d,_,cover,miss⟩ := G.rooms C.i C.site
  have feet (e : Bool) : rail (C.returnFoot s e)∈ball (K.curve C.i) d := by
    have m := (marks (face e)).2.2.2
    change C.box s ((face e).val,crossingStrand (C.height s) (face e))=rail (C.returnFoot s e) at m
    exact m ▸ cover (room (face e) _ (strand_in_disk sk _).le)
  have bound : w≤p ∨ q≤w := by
    by_contra! inside
    have arc : rail w∈segment ℝ (rail p) (rail q) := by
      rw [←edge_interval A B order.2.2.le]; exact ⟨w,⟨inside.1.le,inside.2.le⟩,rfl⟩
    exact Set.disjoint_left.mp miss ((convex_ball _ _).segment_subset (feet false) (feet true) arc) on
  rcases bound with early|late
  · have member : rail w∈segment ℝ A (rail p) := by
      have h := edge_interval A B (order.1 false).2.1.le
      rw [show edge A B 0=A by simp [edge]] at h
      exact h ▸ (show rail w∈edge A B '' Icc 0 p from ⟨w,⟨hw.1,early⟩,rfl⟩)
    rw [←edge_segment] at member
    obtain ⟨v,hv,eq⟩ := member
    exact ⟨false,⟨v,hv⟩,eq⟩
  · have member : rail w∈segment ℝ B (rail q) := by
      have h := edge_interval A B (order.1 true).2.2.le
      rw [show edge A B 1=B by simp [edge],segment_symm] at h
      exact h ▸ (show rail w∈edge A B '' Icc q 1 from ⟨w,⟨late,hw.2⟩,rfl⟩)
    rw [←edge_segment] at member
    obtain ⟨v,hv,eq⟩ := member
    exact ⟨true,⟨v,hv⟩,eq⟩

noncomputable def FourSpectatorMarks {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E)
    (s j ρ : ℝ) (p : Marks) (H : Space ≃ₜ Space) : Prop :=
  ∃ (G : SpectatorSphereData E j ρ) (w₀ w₁ : ℝ), 0<w₀ ∧ w₀<w₁ ∧ w₁<1 ∧
    (∀ w, edge (K.curve E.a) (K.curve s) w∈sphere (K.curve j) ρ ↔ w=w₀ ∨ w=w₁) ∧
    (∀ u∈({G.u,G.v} : Set ℝ), H (K.curve u)=K.curve u) ∧
    ∀ w∈({w₀,w₁} : Set ℝ), ∃ (e : Bool) (v : Time),
      H (privateSidePoint K p e (v.val/4))=edge (K.curve E.a) (K.curve s) w ∧
      edge (C.physicalPath s e).endPoint (C.physicalPath s e).returnFoot v.val=edge (K.curve E.a) (K.curve s) w

theorem accessible_smoothing_with_four_spectator_marks (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E, C.AccessibleSlice E.b ∅ →
      ∀ᶠ s in 𝓝 E.b, C.AccessibleSlice s ∅ →
        ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut C.i).1),((E.D.cut C.i).2,E.b)), ∃ G : GoodCut K,
          PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
          ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
            Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
            H 1 '' closedArc K p.1.1 p.1.2=range (C.smoothingCircle s false) ∧
            H 1 '' closedArc K p.2.1 p.2.2=range (C.smoothingCircle s true) ∧
            (∀ e (u : Time), H 1 (privateSidePoint K p e ((2-u.val)/4))=C.endCap s (face e) u) ∧
            ∀ j∈E.D.sites.erase C.i, FourSpectatorMarks C s j ρ p (H 1) := by
  filter_upwards [localized_spectator_spheres K turn] with ρ geometry
  obtain ⟨ε,ep,all⟩ := geometry
  refine ⟨ε,ep,?_⟩
  intro i E loc fan
  obtain ⟨C,use⟩ := accessible_smoothing_with_sphere_marks knotted E fan
  have marks := all i E loc
  have away (j) (hj : j∈E.D.sites.erase C.i) (u) (key : u∈({E.a,(E.D.cut C.i).1,(E.D.cut C.i).2} : Set ℝ)) :
      K.curve u∉sphere (K.curve j) ρ := by
    obtain ⟨G⟩ := marks j (Finset.mem_of_mem_erase hj)
    rcases key with h|h|h
    · subst u
      have eq := G.source E.a ⟨le_rfl,by linarith⟩
      exact fun on => (eq.mp on).elim G.first.1.ne ((G.first.1.trans (G.first.2.trans G.last.1)).ne)
    · subst u
      obtain ⟨_,_,into,sep⟩ := G.rooms C.i C.site
      exact Set.disjoint_left.mp sep (into (E.D.localArc C.i C.site ⟨_,left_mem_Icc.mpr
        ((E.D.order C.i C.site).2.1.trans (E.D.order C.i C.site).2.2.1).le,rfl⟩))
    · obtain rfl : u=(E.D.cut C.i).2 := h
      obtain ⟨_,_,into,sep⟩ := G.rooms C.i C.site
      exact Set.disjoint_left.mp sep (into (E.D.localArc C.i C.site ⟨_,right_mem_Icc.mpr
        ((E.D.order C.i C.site).2.1.trans (E.D.order C.i C.site).2.2.1).le,rfl⟩))
  refine ⟨C,?_⟩
  intro center
  have bs : E.b∈Ioo E.L E.R := ⟨E.times.2.1.trans E.times.2.2.1,E.times.2.2.2.1.trans E.times.2.2.2.2.1⟩
  filter_upwards [use (fun _ => ρ) away center,return_marks_on_arms C,isOpen_Ioo.mem_nhds bs] with s motions arms inside
  intro access
  apply (motions access).mono
  rintro p ⟨cut,pc,H,cf,ci,z,fix,early,late,material⟩
  refine ⟨cut,pc,H,cf,ci,z,early,late,fun e u => (material e u).2.1,?_⟩
  intro j hj
  obtain ⟨G⟩ := marks j (Finset.mem_of_mem_erase hj)
  obtain ⟨w₀,w₁,wp,wlt,w1,exactW⟩ := G.returning s (Ioo_subset_Icc_self inside)
  refine ⟨G,w₀,w₁,wp,wlt,w1,exactW,?_,?_⟩
  · intro u hu
    have kept : u∈E.D.retainedParams E.L := by rcases hu with h|h; exacts [h ▸ G.keepFirst,(show u=G.v from h) ▸ G.keepLast]
    have on : K.curve u∈sphere (K.curve j) ρ := (G.source u ⟨kept.1.1,kept.1.2.trans
      ((bs.1.trans bs.2).trans E.times.2.2.2.2.2).le⟩).mpr hu
    exact fix _ ⟨⟨u,kept,rfl⟩,mem_iUnion₂.mpr ⟨j,hj,on⟩⟩
  · intro w hw
    have inW : w∈Icc (0:ℝ) 1 := by
      rcases hw with h|h
      · exact h ▸ ⟨wp.le,(wlt.trans w1).le⟩
      · exact (show w=w₁ from h) ▸ ⟨(wp.trans wlt).le,w1.le⟩
    obtain ⟨e,v,eq⟩ := arms j ρ G w inW ((exactW w).mpr hw)
    exact ⟨e,v,((material e v).1).trans eq,eq⟩

end
end Trefoil.OneHole.Extraction
