import TrexagonCompat
import TrexagonPinningTilt
import TrexagonPinningWindowBridge

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Filter Metric Topology Trefoil Trefoil.DirectSlab
noncomputable section

noncomputable def straightReturn (c : ℝ) (c0 : 0<c) (c1 : c<1) : SplitEdge where
  point s := (0,(s-c,0))
  start := 0
  active := c
  finish := 1
  before := c0
  after := c1
  continuous := by fun_prop
  injective := by
    intro s _ t _ eq
    have h := congrArg (fun p : XYZ => p.2.1) eq
    dsimp at h
    linarith
  centered := by simp

noncomputable def returnSpeeds (c : ℝ) (c0 : 0<c) (c1 : c<1) : EdgeSpeeds (straightReturn c c0 c1) where
  dh := fun _ => 0
  dx := fun _ => 1
  heightCont := continuousAt_const
  axisCont := continuousAt_const
  tangent := .of_forall fun s =>
    ⟨hasDerivAt_const s 0,by simpa [straightReturn] using! (hasDerivAt_id s).sub_const c⟩

theorem spectator_sector_signs (F : SplitEdge) (h P : ℝ → ℝ) (signed : ℝ)
    (factor : ∀ s ∈ Icc F.start F.finish, (F.point s).1 = h s + signed * P s)
    (sign : 0 ≤ signed) (pf : ∀ s ∈ Icc F.active F.finish, 0 ≤ P s)
    (off : ∀ s ∈ Icc F.start F.active, P s = 0)
    (earlyRaw : ∀ s ∈ Icc F.start F.active, h s ≤ 0)
    (lateRaw : ∀ s ∈ Icc F.active F.finish, 0 ≤ h s) :
    (∀ p ∈ F.early, p.1 ≤ 0) ∧ (∀ p ∈ F.late, 0 ≤ p.1) := by
  constructor
  · rintro p ⟨s,hs,rfl⟩
    rw [factor _ ⟨hs.1,hs.2.trans F.after.le⟩,off _ hs,mul_zero,add_zero]
    exact earlyRaw _ hs
  · rintro p ⟨s,hs,rfl⟩
    rw [factor _ ⟨F.before.le.trans hs.1,hs.2⟩]
    exact add_nonneg (lateRaw _ hs) (mul_nonneg sign (pf _ hs))

theorem spectator_common_slab (F : SplitEdge) (D : EdgeSpeeds F)
    (c b speed : ℝ) (c0 : 0<c) (c1 : c<1) (bc : b<c) (sp : 0<speed)
    (sourceSpeed : D.dh F.active = speed*(c-b))
    (frame : Space ≃ₜ XYZ)
    (start : F.point F.start = (0,(-c,0))) (finish : F.point F.finish = (0,(1-c,0)))
    (meet : ∀ s ∈ Ioo F.start F.finish, ∀ t ∈ Ioo (0:ℝ) 1,
      F.point s = (0,(t-c,0)) → s=F.active ∧ t=c)
    (h P : ℝ → ℝ) (signed : ℝ)
    (factor : ∀ s ∈ Icc F.start F.finish, (F.point s).1 = h s + signed * P s)
    (sign : 0 ≤ signed) (pf : ∀ s ∈ Icc F.active F.finish, 0 ≤ P s)
    (off : ∀ s ∈ Icc F.start F.active, P s=0)
    (earlyRaw : ∀ s ∈ Icc F.start F.active, h s ≤ 0)
    (lateRaw : ∀ s ∈ Icc F.active F.finish, 0 ≤ h s) :
    ∃ η > (0:ℝ), η ≤ 1 ∧ ∃ r > (0:ℝ), ∃ V : XYZ ≃ₜ XYZ, ∃ α > (0:ℝ),
      (∀ p, (V p).2 = p.2) ∧ (∀ p, ‖p.2‖ ≤ r → (V p).1 = p.1+η*p.2.1) ∧
      Nonempty (EdgeWindow F V r α) ∧ Nonempty (EdgeWindow (straightReturn c c0 c1) V r α) ∧
      Nonempty (MonotoneWindow (physicalSlabChart frame V) (physicalArc F frame) (-α) α) ∧
      Nonempty (MonotoneWindow (physicalSlabChart frame V)
        (physicalArc (straightReturn c c0 c1) frame) (-α) α) := by
  let G := straightReturn c c0 c1
  have ends : F.point F.start = G.point G.start := by simpa [G,straightReturn] using! start
  have far : (F.point F.start).2 ≠ 0 := by
    rw [start]
    intro eq
    have n := congrArg Prod.fst eq
    change -c=0 at n
    linarith
  obtain ⟨l,u⟩ := spectator_sector_signs F h P signed factor sign pf off earlyRaw lateRaw
  have lo (p : XYZ) (hp : p ∈ F.early ∪ G.early) : p.1 ≤ 0 := by
    rcases hp with hp|⟨s,_,rfl⟩
    · exact l _ hp
    · exact le_rfl
  have hi (p : XYZ) (hp : p ∈ F.late ∪ G.late) : 0 ≤ p.1 := by
    rcases hp with hp|⟨s,_,rfl⟩
    · exact u _ hp
    · exact le_rfl
  obtain ⟨η,ep,el,r,rp,V,α,ap,xy,core,⟨wf⟩,⟨wg⟩⟩ := common_slab_from_tangents F G D
    (returnSpeeds c c0 c1) (sourceSpeed ▸ mul_pos sp (sub_pos.mpr bc))
    rfl one_pos ends finish meet far lo hi
  exact ⟨η,ep,el,r,rp,V,α,ap,xy,core,⟨wf⟩,⟨wg⟩,⟨wf.monotoneWindow frame⟩,⟨wg.monotoneWindow frame⟩⟩

end
end TrexagonTransfer.MarkedBandBall.DirectPin
