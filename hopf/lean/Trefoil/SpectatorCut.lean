import TrexagonCompat
import Trefoil.CrossedCuts
import Trefoil.ContactLimits

namespace Trefoil
open Set Filter Metric
open scoped Topology

noncomputable def cutShortcut (K : AnalyticKnot) (a l r b : ℝ) : Set Space :=
  ((K.curve '' Icc a l ∪ K.curve '' Icc r b) ∪
    edge (K.curve b) (K.curve a) '' Icc 0 1) ∪
    edge (K.curve l) (K.curve r) '' Icc 0 1

theorem local_cut_protected (K : AnalyticKnot) {a u b : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (ub : u < b) (bturn : b < a+1)
    (regular : ¬ contact K a b) {W : Set Space} (openW : IsOpen W) (site : K.curve u ∈ W) :
    ∃ δ > 0, ∀ l ∈ ball u δ, ∀ r ∈ ball u δ, l < r →
      (K.curve '' Icc l r ⊆ W) ∧ (edge (K.curve l) (K.curve r) '' Icc 0 1 ⊆ W) ∧
      (∀ S ⊆ (K.curve '' Icc a l ∪ K.curve '' Icc r b) ∪ edge (K.curve b) (K.curve a) '' Icc 0 1,
        ∀ E ⊆ Wᶜ, AmbientIsotopic ((S ∪ E) ∪ K.curve '' Icc l r)
          ((S ∪ E) ∪ edge (K.curve l) (K.curve r) '' Icc 0 1)) ∧
      AmbientIsotopic (shortcut K a b) (cutShortcut K a l r b) ∧
      Disjoint (edge (K.curve l) (K.curve r) '' Ioo 0 1)
        (K.curve '' Icc a l ∪ K.curve '' Icc r b) := by
  have cv : Continuous K.curve :=
    continuous_iff_continuousAt.mpr fun t => (K.analytic t trivial).continuousAt
  obtain ⟨j, v⟩ : ∃ j : Fin 3, deriv K.curve u j ≠ 0 := by
    by_contra! all
    apply K.regular u
    ext j
    exact all j
  let P : Space →L[ℝ] ℝ := (deriv K.curve u j) • EuclideanSpace.proj j
  let x (s : ℝ) := P (K.curve s)
  have A (s : ℝ) : AnalyticAt ℝ x s := (P.analyticAt _).comp (K.analytic s trivial)
  have D : 0 < deriv x u := by
    have H : HasDerivAt x (P (deriv K.curve u)) u :=
      P.hasFDerivAt.comp_hasDerivAt u (K.analytic u trivial).differentiableAt.hasDerivAt
    rw [H.deriv]
    change 0 < deriv K.curve u j * deriv K.curve u j
    exact mul_self_pos.mpr v
  obtain ⟨η, hη, increasing⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt (A u).deriv.continuousAt D)
  let R := min (η/2) (min ((u-a)/2) ((b-u)/2))
  have Rp : 0 < R := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have Rη : R < η := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have Ra : R ≤ (u-a)/2 := (min_le_right ..).trans (min_le_left ..)
  have Rb : R ≤ (b-u)/2 := (min_le_right ..).trans (min_le_right ..)
  have mono : StrictMonoOn x (Icc (u-R) (u+R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun s _ => (A s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    apply increasing
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  let C := edge (K.curve b) (K.curve a) '' Icc 0 1
  let far := (K.curve '' Icc a (u-R) ∪ K.curve '' Icc (u+R) b) ∪ C
  have compactC : IsCompact C := isCompact_Icc.image (by unfold edge; fun_prop)
  have compactFar : IsCompact far :=
    ((isCompact_Icc.image cv).union (isCompact_Icc.image cv)).union compactC
  have avoids : K.curve u ∉ far := by
    rintro ((⟨s, hs, eq⟩|⟨s, hs, eq⟩)|⟨z, hz, eq⟩)
    · exact distinct_in_turn K ha hs.1 (by linarith [hs.2]) (ub.trans bturn) eq.symm
    · exact distinct_in_turn K ha au.le (by linarith [hs.1]) (hs.2.trans_lt bturn) eq
    · by_cases z0 : z = 0
      · subst z
        exact distinct_in_turn K ha au.le ub bturn (by simpa [edge] using! eq)
      by_cases z1 : z = 1
      · subst z
        exact distinct_in_turn K ha le_rfl au (ub.trans bturn) (by simpa [edge] using! eq.symm)
      have flip : edge (K.curve b) (K.curve a) z =
          edge (K.curve a) (K.curve b) (1-z) := by
        unfold edge
        module
      exact regular ⟨u, ⟨au,ub⟩, 1-z, ⟨by linarith [lt_of_le_of_ne hz.2 z1],
        by linarith [lt_of_le_of_ne hz.1 (Ne.symm z0)]⟩, eq.symm.trans flip⟩
  obtain ⟨ρ, ρpos, away⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (compactFar.isClosed.isOpen_compl.mem_nhds (show K.curve u ∈ farᶜ from avoids)) (openW.mem_nhds site))
  let ε := ρ/3
  have ep : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨σ, σpos, near⟩ := Metric.mem_nhds_iff.mp
    (cv.continuousAt.eventually (ball_mem_nhds (K.curve u) (show 0 < ε/4 by positivity)))
  refine ⟨min σ R, lt_min σpos Rp, ?_⟩
  intro l hl r hr lr
  have lclose := abs_lt.mp (show |l-u| < min σ R from hl)
  have rclose := abs_lt.mp (show |r-u| < min σ R from hr)
  have δR : min σ R ≤ R := min_le_right ..
  have δσ : min σ R ≤ σ := min_le_left ..
  have atL : a ≤ l := by linarith [lclose.1]
  have atR : r ≤ b := by linarith [rclose.2]
  have window {s : ℝ} (hs : s ∈ Icc l r) : s ∈ Icc (u-R) (u+R) := by
    constructor <;> linarith [hs.1,hs.2,lclose.1,rclose.2]
  let keep := (K.curve '' Icc a l ∪ K.curve '' Icc r b) ∪ C
  have safe : ∀ y ∈ keep, 2*ε ≤ dist y (K.curve u) ∨
      P y ≤ P (K.curve l) ∨ P (K.curve r) ≤ P y := by
    have farEnough (y) (hy : y ∈ far) : 2*ε ≤ dist y (K.curve u) := by
      have Hd : ρ ≤ dist y (K.curve u) := le_of_not_gt (fun h => (away h).1 hy)
      dsimp [ε]
      linarith
    rintro y ((⟨s, hs, rfl⟩|⟨s, hs, rfl⟩)|hz)
    · by_cases H : s ≤ u-R
      · exact Or.inl (farEnough _ (Or.inl (Or.inl ⟨s,⟨hs.1,H⟩,rfl⟩)))
      · right; left
        exact mono.monotoneOn ⟨by linarith, by linarith [hs.2,lclose.2]⟩
          (window (left_mem_Icc.mpr lr.le)) hs.2
    · by_cases H : u+R ≤ s
      · exact Or.inl (farEnough _ (Or.inl (Or.inr ⟨s,⟨H,hs.2⟩,rfl⟩)))
      · right; right
        exact mono.monotoneOn (window (right_mem_Icc.mpr lr.le))
          ⟨by linarith [hs.1,rclose.1], by linarith⟩ hs.1
    · exact Or.inl (farEnough _ (Or.inr hz))
  have localArc (s : ℝ) (hs : s ∈ Icc l r) : K.curve s ∈ closedBall (K.curve u) (ε/4) := by
    apply ball_subset_closedBall
    apply near
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1,hs.2,lclose.1,rclose.2]
  have iso := Cap.replace_graph K.curve cv lr P
    (fun _ hs _ ht h => mono (window hs) (window ht) h) (K.curve u) ε ep localArc keep safe
  have source : keep ∪ K.curve '' Icc l r = shortcut K a b := by
    rw [shortcut]
    ext y
    constructor
    · rintro (((⟨s, hs, rfl⟩|⟨s, hs, rfl⟩)|h)|⟨s, hs, rfl⟩)
      · exact Or.inl ⟨s, ⟨hs.1, hs.2.trans (lr.le.trans atR)⟩, rfl⟩
      · exact Or.inl ⟨s, ⟨atL.trans (lr.le.trans hs.1), hs.2⟩, rfl⟩
      · exact Or.inr h
      · exact Or.inl ⟨s, ⟨atL.trans hs.1, hs.2.trans atR⟩, rfl⟩
    · rintro (⟨s, hs, rfl⟩|h)
      · rcases le_total s l with h|h
        · exact Or.inl (Or.inl (Or.inl ⟨s, ⟨hs.1,h⟩, rfl⟩))
        · rcases le_total s r with h'|h'
          · exact Or.inr ⟨s, ⟨h,h'⟩, rfl⟩
          · exact Or.inl (Or.inl (Or.inr ⟨s, ⟨h',hs.2⟩, rfl⟩))
      · exact Or.inl (Or.inr h)
  rw [source] at iso
  have contained {x : Space} (h : dist x (K.curve u) ≤ ε/4) : x ∈ W :=
    (away (show x ∈ ball (K.curve u) ρ by change dist x (K.curve u)<ρ; dsimp [ε] at h; linarith)).2
  refine ⟨?_,?_,?_,iso, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨s,hs,rfl⟩; exact contained (localArc s hs)
  · rintro _ ⟨s,hs,rfl⟩
    exact contained ((convex_closedBall (K.curve u) (ε/4))
      (localArc l (left_mem_Icc.mpr lr.le)) (localArc r (right_mem_Icc.mpr lr.le))
      (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
  · intro S hS E hE
    apply Cap.replace_graph K.curve cv lr P
      (fun _ hs _ ht h => mono (window hs) (window ht) h) (K.curve u) ε ep localArc
    rintro x (hx|hx)
    · exact safe x (hS hx)
    · left
      have h : ρ ≤ dist x (K.curve u) := le_of_not_gt (fun near => hE hx (away near).2)
      dsimp [ε]; linarith
  · rintro y ⟨z,hz,rfl⟩ hy
    have hL := left_mem_Icc.mpr lr.le
    have hR := right_mem_Icc.mpr lr.le
    have bounds := (convex_closedBall (K.curve u) (ε/4))
      (localArc l hL) (localArc r hR) (sub_nonneg.mpr hz.2.le) hz.1.le (sub_add_cancel 1 z)
    have nearEdge : dist (edge (K.curve l) (K.curve r) z) (K.curve u) ≤ ε/4 := bounds
    have height : P (edge (K.curve l) (K.curve r) z) =
        (1-z)*P (K.curve l)+z*P (K.curve r) := by simp [edge]
    have inc : P (K.curve l) < P (K.curve r) := mono (window hL) (window hR) lr
    rcases safe _ (Or.inl hy) with far'|low|high
    · linarith
    · rw [height] at low
      nlinarith [mul_pos hz.1 (sub_pos.mpr inc)]
    · rw [height] at high
      nlinarith [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr inc)]

theorem local_cut_with_clearance (K : AnalyticKnot) {a u b : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (ub : u < b) (bturn : b < a+1)
    (regular : ¬ contact K a b) :
    ∃ δ > 0, ∀ l ∈ ball u δ, ∀ r ∈ ball u δ, l < r →
      AmbientIsotopic (shortcut K a b) (cutShortcut K a l r b) ∧
      Disjoint (edge (K.curve l) (K.curve r) '' Ioo 0 1)
        (K.curve '' Icc a l ∪ K.curve '' Icc r b) := by
  obtain ⟨δ,hδ,H⟩ := local_cut_protected K ha au ub bturn regular isOpen_univ (mem_univ _)
  exact ⟨δ,hδ,fun l hl r hr lr => (H l hl r hr lr).2.2.2⟩

theorem local_cut_preserves_shortcut (K : AnalyticKnot) {a u b : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (ub : u < b) (bturn : b < a+1)
    (regular : ¬ contact K a b) :
    ∃ δ > 0, ∀ l ∈ ball u δ, ∀ r ∈ ball u δ, l < r →
      AmbientIsotopic (shortcut K a b) (cutShortcut K a l r b) := by
  obtain ⟨δ,hδ,near⟩ := local_cut_with_clearance K ha au ub bturn regular
  exact ⟨δ,hδ,fun l hl r hr lr => (near l hl r hr lr).1⟩

theorem transverse_cut_bracket_near (K : AnalyticKnot) {a u p t q z : ℝ}
    {δ : ℝ} (δpos : 0 < δ) (ha : a ∈ Ico 0 1) (au : a < u) (up : u < p) (pt : p < t) (tq : t < q)
    (qturn : q < a+1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (transverse : transverseHit K a t u)
    (leftRegular : ¬ contact K a p) (rightRegular : ¬ contact K a q) :
    ∃ l r b w : ℝ, a < l ∧ l < u ∧ u < r ∧ r < p ∧ p < b ∧ b < q ∧
      w ∈ Ioo 0 1 ∧
      edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w ∧
      LinearIndependent ℝ ![deriv K.curve b, K.curve r-K.curve l, K.curve b-K.curve a] ∧
      AmbientIsotopic (shortcut K a p) (cutShortcut K a l r p) ∧
      AmbientIsotopic (shortcut K a q) (cutShortcut K a l r q) ∧
      l ∈ ball u δ ∧ r ∈ ball u δ ∧
      Disjoint (edge (K.curve l) (K.curve r) '' Ioo 0 1)
        (K.curve '' Icc a l ∪ K.curve '' Icc r q) := by
  obtain ⟨left, leftPos, leftIso⟩ := local_cut_preserves_shortcut K ha au up
    (pt.trans (tq.trans qturn)) leftRegular
  obtain ⟨right, rightPos, rightIso⟩ := local_cut_with_clearance K ha au
    (up.trans (pt.trans tq)) qturn rightRegular
  obtain ⟨cuts, lim, meet⟩ := transverse_crossed_cuts K au (up.trans pt)
    (tq.trans qturn) hz hit transverse
  have coord (j : Fin 3) : Tendsto (fun h => cuts h j) (𝓝 0) (𝓝 ((!₂[t,u,z] : Space) j)) :=
    ((EuclideanSpace.proj j).continuous.tendsto _).comp lim
  have center : Tendsto (fun h => cuts h 1) (𝓝 0) (𝓝 u) := coord 1
  have length : Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) := tendsto_id
  have lower : Tendsto (fun h => cuts h 1-h) (𝓝 0) (𝓝 u) := by simpa using! center.sub length
  have upper : Tendsto (fun h => cuts h 1+h) (𝓝 0) (𝓝 u) := by simpa using! center.add length
  have nearL := lower.eventually (ball_mem_nhds _ (lt_min leftPos rightPos))
  have nearR := upper.eventually (ball_mem_nhds _ (lt_min leftPos rightPos))
  have early := upper.eventually_lt_const up
  have time : Tendsto (fun h => cuts h 0) (𝓝 0) (𝓝 t) := coord 0
  have within := time.eventually (isOpen_Ioo.mem_nhds (show t ∈ Ioo p q from ⟨pt,tq⟩))
  have all := meet.and (nhdsWithin_le_nhds (nearL.and (nearR.and (early.and within))))
  have cutNear := nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) ((lower.eventually (ball_mem_nhds _ δpos)).and
    (upper.eventually (ball_mem_nhds _ δpos)))
  obtain ⟨h, ⟨⟨al, lu, ur, _, _, proper, cross, independent⟩, lnear, rnear, rp, pb, bq⟩,hlδ,hrδ⟩ := (all.and cutNear).exists
  have near {s : ℝ} (hs : s∈ball u (min left right)) :
      s∈ball u left ∧ s∈ball u right :=
    ⟨ball_subset_ball (min_le_left ..) hs, ball_subset_ball (min_le_right ..) hs⟩
  exact ⟨_, _, _, _, al, lu, ur, rp, pb, bq, proper, cross, independent,
    leftIso _ (near lnear).1 _ (near rnear).1 (lu.trans ur),
    (rightIso _ (near lnear).2 _ (near rnear).2 (lu.trans ur)).1,hlδ,hrδ,
    (rightIso _ (near lnear).2 _ (near rnear).2 (lu.trans ur)).2⟩

theorem transverse_cut_bracket (K : AnalyticKnot) {a u p t q z : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (up : u < p) (pt : p < t) (tq : t < q)
    (qturn : q < a+1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (transverse : transverseHit K a t u)
    (leftRegular : ¬ contact K a p) (rightRegular : ¬ contact K a q) :
    ∃ l r b w : ℝ, a < l ∧ l < u ∧ u < r ∧ r < p ∧ p < b ∧ b < q ∧
      w ∈ Ioo 0 1 ∧
      edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w ∧
      LinearIndependent ℝ ![deriv K.curve b, K.curve r-K.curve l, K.curve b-K.curve a] ∧
      AmbientIsotopic (shortcut K a p) (cutShortcut K a l r p) ∧
      AmbientIsotopic (shortcut K a q) (cutShortcut K a l r q) := by
  obtain ⟨l,r,b,w,al,lu,ur,rp,pb,bq,hw,hc,hi,hp,hq,_⟩ :=
    transverse_cut_bracket_near K zero_lt_one ha au up pt tq qturn hz hit transverse
      leftRegular rightRegular
  exact ⟨l,r,b,w,al,lu,ur,rp,pb,bq,hw,hc,hi,hp,hq⟩

theorem transverse_cut_loss (K : AnalyticKnot) {a u p t q z : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (ut : u < t) (pt : p < t) (tq : t < q)
    (qturn : q < a+1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (transverse : transverseHit K a t u)
    (left : ∀ s ∈ Ico p t, ¬contact K a s ∧ IsUnknot (shortcut K a s))
    (right : ¬contact K a q ∧ ¬IsUnknot (shortcut K a q)) :
    ∃ l r b w s : ℝ, a < l ∧ l < u ∧ u < r ∧ r < s ∧ s < b ∧ b < q ∧
      w ∈ Ioo 0 1 ∧
      edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w ∧
      LinearIndependent ℝ ![deriv K.curve b, K.curve r-K.curve l, K.curve b-K.curve a] ∧
      IsUnknot (cutShortcut K a l r s) ∧ ¬IsUnknot (cutShortcut K a l r q) := by
  obtain ⟨s, hs⟩ := nonempty_Ioo.mpr (max_lt pt ut)
  have up : u < s := (le_max_right p u).trans_lt hs.1
  have side := left s ⟨(le_max_left p u).trans hs.1.le, hs.2⟩
  obtain ⟨l,r,b,w,al,lu,ur,rs,sb,bq,hw,cross,indep,L,R⟩ :=
    transverse_cut_bracket K ha au up hs.2 tq qturn hz hit transverse side.1 right.1
  exact ⟨l,r,b,w,s,al,lu,ur,rs,sb,bq,hw,cross,indep,
    L.symm.trans side.2, fun trivial => right.2 (R.trans trivial)⟩

end Trefoil
