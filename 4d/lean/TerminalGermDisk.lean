import TerminalDiskLocalization
import SeamDiskPole
namespace KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Partial
open Set Filter Topology Metric GPVPositionedWord MarkedPlane Progress.ExteriorLayers
noncomputable section

private theorem power_disk (x : ProjectionPlane) :
    x∈roundDisk (1,0) 1 ↔ diskPower 1 x≤0 := by
  rw [roundDisk_iff (by norm_num)]
  unfold diskPower; simp

private theorem power_interior {p : ProjectionPlane} (hp : p∈interior (roundDisk (1,0) 1)) :
    diskPower 1 p<0 := by
  let f := Complex.equivRealProdCLM.toHomeomorph.trans (Homeomorph.addLeft ((1,0):ProjectionPlane))
  have disk : f '' closedBall (0:ℂ) 1=roundDisk (1,0) 1 := by
    unfold roundDisk; rw [image_image]; rfl
  rw [←disk,←f.image_interior,interior_closedBall _ (by norm_num : (1:ℝ)≠0)] at hp
  obtain ⟨z,hz,rfl⟩ := hp
  have n : ‖z‖<1 := by simpa [mem_ball] using hz
  have q : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  change z.re*z.re+z.im*z.im<1 at q
  change (1+z.re-1)^2+(0+z.im)^2-1^2<0
  nlinarith

private theorem sq_positive {x : ProjectionPlane} (ne : x≠0) : 0<normSquare x := by
  by_contra! bad
  change x.1^2+x.2^2≤0 at bad
  apply ne
  exact Prod.ext (by change x.1=0; nlinarith [sq_nonneg x.2]) (by change x.2=0; nlinarith [sq_nonneg x.1])

variable {W V : GPVPositionedWord} {s t : ℕ→Bool}
variable {D : Drawing W s} {F : Drawing V t} {r : W.chordLabels ≃ V.chordLabels} {C : TreeClock D F r}

/-- A full match of the terminal tree and local branches constructs the
entire disk, its unused pole, and both sets of connector height intervals. -/
theorem terminal_disk_of_germs (P : C.Partial Finset.univ) (od : W.Ordered) (ov : V.Ordered)
    (td : W.Terminal) (tv : V.Terminal) (intD : ∀ q, 0<D.shadow.visit q) (intF : ∀ q, 0<F.shadow.visit q)
    (g : P.Germs) :
    ∃ (K : DescendingOutsideIntervals (Option W.chordLabels)) (chart : ProjectionPlane ≃ₜ ProjectionPlane),
      (∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) ∧
      (∀ i : W.ActiveLabel, i.val∈W.arrows → ∀ b, ∃ j, D.shadow.visit (D.labels i,b)∈Ioo (K.left j) (K.right j)) ∧
      (∀ i : V.ActiveLabel, i.val∈V.arrows → ∀ b, ∃ j, C.f.symm (F.shadow.visit (F.labels i,b))∈Ioo (K.left j) (K.right j)) ∧
      DiskPeriod K 1 chart P.p P.q := by
  obtain ⟨U,op,tree,avoid⟩ := P.common_difference_neighborhood od ov td tv intD intF g
  obtain ⟨chart,inner,limited,off⟩ := P.shared_tree_disk_with_pole ov tv intD intF
    (g.1.filter_mono nhdsWithin_le_nhds) (g.2.1.filter_mono nhdsWithin_le_nhds) op tree
  have pos {p : ProjectionPlane} (outside : p∉U) : 0<diskPower 1 (chart p) :=
    lt_of_not_ge (fun bad => outside (limited ((power_disk _).mpr bad)))
  obtain ⟨K,sub,src,dst,period⟩ := P.disk_period od ov td tv intD intF g chart
    (fun p hp => power_interior (inner hp))
    (fun u hu diff => ⟨pos (avoid u hu diff).1,pos (avoid u hu diff).2⟩)
    (fun u hu => ⟨sq_positive (off _ hu).1,sq_positive (off (C.f u)
      ⟨C.zero ▸ C.mono.monotone hu.1,C.one ▸ C.mono.monotone hu.2⟩).2⟩)
  exact ⟨K,chart,sub,src,dst,period⟩

end
end KnotRemanence.Oriented.PullValue.Drawing.TreeClock.Partial
