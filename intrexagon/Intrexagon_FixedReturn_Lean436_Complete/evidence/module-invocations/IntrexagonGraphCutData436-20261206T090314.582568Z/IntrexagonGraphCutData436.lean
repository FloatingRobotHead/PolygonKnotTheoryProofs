import Trefoil.SpectatorCut
import Trefoil.SpectatorTrackClearance

/-!
# Graph coordinates retained with each private cut

The data records the support and fixed points of graph replacement. It does not
refer to a return chord. A later argument may therefore protect any closed set
that misses the interpolation track, including a neighborhood of a return.
-/

namespace Trefoil.Intrexagon
open Set Metric Filter OneHole OneHole.Extraction
open scoped Topology
noncomputable section

structure GraphCutData (K : AnalyticKnot) (a b i : ℝ) (W : Set Space) (c : ℝ × ℝ) where
  height : Space →L[ℝ] ℝ
  radius : ℝ
  positive : 0 < radius
  increasing : StrictMonoOn (height ∘ K.curve) (Icc c.1 c.2)
  near : ∀ s∈Icc c.1 c.2, K.curve s∈closedBall (K.curve i) (radius/4)
  support : ball (K.curve i) (2*radius) ⊆ W
  retained : ∀ s∈Icc a b, s∉Ioo c.1 c.2 →
    2*radius ≤ dist (K.curve s) (K.curve i) ∨
      height (K.curve s) ≤ height (K.curve c.1) ∨
      height (K.curve c.2) ≤ height (K.curve s)

theorem local_graph_cut_data (K : AnalyticKnot) {a u b : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (au : a<u) (ub : u<b) (short : b<a+1)
    {W : Set Space} (openW : IsOpen W) (site : K.curve u∈W) :
    ∃ δ>0, ∀ l∈ball u δ, ∀ r∈ball u δ, l<r →
      Nonempty (GraphCutData K a b u W (l,r)) := by
  have cv : Continuous K.curve := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨j,v⟩ : ∃ j : Fin 3, deriv K.curve u j≠0 := by
    by_contra! all
    exact K.regular u (by ext j; exact all j)
  let P : Space →L[ℝ] ℝ := deriv K.curve u j • EuclideanSpace.proj j
  let x (s : ℝ) := P (K.curve s)
  have A (s : ℝ) : AnalyticAt ℝ x s := (P.analyticAt _).comp (K.analytic s trivial)
  have D : 0<deriv x u := by
    have H : HasDerivAt x (P (deriv K.curve u)) u :=
      P.hasFDerivAt.comp_hasDerivAt u (K.analytic u trivial).differentiableAt.hasDerivAt
    rw [H.deriv]
    exact mul_self_pos.mpr v
  obtain ⟨η,ηp,increasing⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt (A u).deriv.continuousAt D)
  let R := min (η/2) (min ((u-a)/2) ((b-u)/2))
  have Rp : 0<R := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have Rη : R<η := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have Ra : R≤(u-a)/2 := (min_le_right ..).trans (min_le_left ..)
  have Rb : R≤(b-u)/2 := (min_le_right ..).trans (min_le_right ..)
  have mono : StrictMonoOn x (Icc (u-R) (u+R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun s _ => (A s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    apply increasing
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  let far := K.curve '' Icc a (u-R) ∪ K.curve '' Icc (u+R) b
  have compactFar : IsCompact far := (isCompact_Icc.image cv).union (isCompact_Icc.image cv)
  have avoids : K.curve u∉far := by
    rintro (⟨s,hs,eq⟩|⟨s,hs,eq⟩)
    · exact distinct_in_turn K ha hs.1 (by linarith [hs.2]) (ub.trans short) eq.symm
    · exact distinct_in_turn K ha au.le (by linarith [hs.1]) (hs.2.trans_lt short) eq
  obtain ⟨ρ,ρp,away⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (compactFar.isClosed.isOpen_compl.mem_nhds avoids) (openW.mem_nhds site))
  let ε := ρ/3
  have ep : 0<ε := by dsimp [ε]; positivity
  obtain ⟨σ,σp,near⟩ := Metric.mem_nhds_iff.mp
    (cv.continuousAt.eventually (ball_mem_nhds (K.curve u) (show 0<ε/4 by positivity)))
  refine ⟨min σ R,lt_min σp Rp,?_⟩
  intro l hl r hr lr
  have lclose := abs_lt.mp (show |l-u|<min σ R from hl)
  have rclose := abs_lt.mp (show |r-u|<min σ R from hr)
  have δR : min σ R≤R := min_le_right ..
  have δσ : min σ R≤σ := min_le_left ..
  have window {s : ℝ} (hs : s∈Icc l r) : s∈Icc (u-R) (u+R) := by
    constructor <;> linarith [hs.1,hs.2,lclose.1,rclose.2]
  have farEnough (y) (hy : y∈far) : 2*ε≤dist y (K.curve u) := by
    have hρ : ρ≤dist y (K.curve u) := le_of_not_gt (fun h => (away h).1 hy)
    dsimp [ε]; linarith
  refine ⟨⟨P,ε,ep,(fun _ hs _ ht h => mono (window hs) (window ht) h),?_,?_,?_⟩⟩
  · intro s hs
    apply ball_subset_closedBall
    apply near
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2,lclose.1,rclose.2]
  · intro y hy
    apply (away ?_).2
    change dist y (K.curve u)<ρ
    have distBound : dist y (K.curve u)<2*ε := hy
    dsimp [ε] at distBound
    linarith
  · intro s hs notCut
    rcases le_or_gt s l with sl|ls
    · by_cases low : s≤u-R
      · exact Or.inl (farEnough _ (Or.inl ⟨s,⟨hs.1,low⟩,rfl⟩))
      · exact Or.inr (Or.inl (mono.monotoneOn
          ⟨by linarith,by linarith [lclose.2]⟩
          (window (left_mem_Icc.mpr lr.le)) sl))
    · have rs : r≤s := le_of_not_gt (fun sr => notCut ⟨ls,sr⟩)
      by_cases high : u+R≤s
      · exact Or.inl (farEnough _ (Or.inr ⟨s,⟨high,hs.2⟩,rfl⟩))
      · exact Or.inr (Or.inr (mono.monotoneOn
          (window (right_mem_Icc.mpr lr.le))
          ⟨by linarith [rclose.1],by linarith⟩ rs))

end
end Trefoil.Intrexagon
