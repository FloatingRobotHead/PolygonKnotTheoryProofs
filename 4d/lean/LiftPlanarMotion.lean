import KnotRemanence.DescendingGraphComparison
namespace KnotRemanence.PolygonRounding
open Set Topology
noncomputable section

/-- Lift a planar ambient motion with a prescribed continuous vertical displacement
given as a function of the original planar point and the time. -/
def liftMotion (H : AmbientIsotopy ProjectionPlane) (d : unitInterval → ProjectionPlane → ℝ)
    (hd : Continuous (fun z : unitInterval × ProjectionPlane => d z.1 z.2))
    (hzero : ∀ p, d 0 p = 0) : AmbientIsotopy PullSpace := by
  let M (t : unitInterval) (p : ProjectionPlane × ℝ) :=
    (H.homeomorph t p.1, p.2 + d t p.1)
  let L (t : unitInterval) (p : ProjectionPlane × ℝ) :=
    ((H.homeomorph t).symm p.1, p.2 - d t ((H.homeomorph t).symm p.1))
  have cm : Continuous (fun z : unitInterval × (ProjectionPlane × ℝ) => M z.1 z.2) := by
    exact (H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      (continuous_snd.snd.add (hd.comp (continuous_fst.prodMk continuous_snd.fst)))
  have cl : Continuous (fun z : unitInterval × (ProjectionPlane × ℝ) => L z.1 z.2) := by
    have ci := H.continuous_symm.comp (continuous_fst.prodMk (continuous_snd.fst :
        Continuous (fun x : unitInterval × (ProjectionPlane × ℝ) => x.2.1)))
    exact ci.prodMk (continuous_snd.snd.sub (hd.comp (continuous_fst.prodMk ci)))
  exact AmbientIsotopy.conjugate (X := PullSpace) (Y := ProjectionPlane × ℝ) {
    homeomorph := fun t => {
      toFun := M t, invFun := L t
      left_inv := fun p => by simp [L,M]
      right_inv := fun p => by simp [L,M]
      continuous_toFun := cm.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := cl.comp (continuous_const.prodMk continuous_id) }
    continuous := cm
    continuous_symm := cl
    start := by ext p <;> simp [M,H.start,hzero] } planeHeightCoordinates

end
end KnotRemanence.PolygonRounding
