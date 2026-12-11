import Intrexagon.FixedReturn.OrderedMotion

/-!+# Actual private height geometry for small source windows

Regularity constructs a height with positive derivative on a larger source
chart.  Compactness separates that chart from the far original curve.
Both choices precede the smaller chord endpoints and the nearby return.
Disjoint private rooms then protect the previously inserted chords.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

/-- Geometric data constructed at one original source site.  The larger
height chart, private ball, and smaller source neighborhood are fixed before
choosing any chord endpoints. -/
structure PrivateSourceRoom (K : AnalyticKnot) (a b u : ℝ) (room : Set Space) where
  height : Space →L[ℝ] ℝ
  sourceLeft : ℝ
  sourceRight : ℝ
  source_inside : a<sourceLeft ∧ sourceRight<b
  site_inside : u∈Ioo sourceLeft sourceRight
  increasing : StrictMonoOn (height ∘ K.curve) (Icc sourceLeft sourceRight)
  derivative_positive : ∀s∈Icc sourceLeft sourceRight, 0<height (deriv K.curve s)
  radius : ℝ
  positiveRadius : 0<radius
  ball_in_room : ball (K.curve u) (2*radius) ⊆ room
  far : ∀s∈Icc a b, s≤sourceLeft ∨ sourceRight≤s →
    2*radius≤dist (K.curve s) (K.curve u)
  sourceRadius : ℝ
  positiveSourceRadius : 0<sourceRadius
  source_window : Icc (u-sourceRadius) (u+sourceRadius) ⊆ Ioo sourceLeft sourceRight
  near : ∀s∈Icc (u-sourceRadius) (u+sourceRadius),
    K.curve s∈closedBall (K.curve u) (radius/4)

/-- Construct a private room with its whole height chart below the supplied
terminal lower bound.  The derivative remains positive throughout that
chart, including every sufficiently small future left endpoint. -/
theorem local_private_source_room (K : AnalyticKnot) {a u terminal b : ℝ}
    (au : a<u) (uTerminal : u<terminal) (terminalB : terminal≤b) (short : b<a+1)
    {room : Set Space} (openRoom : IsOpen room) (atSite : K.curve u∈room) :
    ∃ Q : PrivateSourceRoom K a b u room, Q.sourceRight<terminal := by
  have cv : Continuous K.curve := K.analytic.continuous
  obtain ⟨j,v⟩ : ∃j:Fin 3, deriv K.curve u j≠0 := by
    by_contra! all
    exact K.regular u (by ext j; exact all j)
  let P : Space →L[ℝ] ℝ := deriv K.curve u j • EuclideanSpace.proj j
  let x (s : ℝ) := P (K.curve s)
  have analytic (s : ℝ) : AnalyticAt ℝ x s := (P.analyticAt _).comp (K.analytic s trivial)
  have derivative (s : ℝ) : HasDerivAt x (P (deriv K.curve s)) s :=
    P.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt
  have positive : 0<deriv x u := by
    rw [(derivative u).deriv]
    exact mul_self_pos.mpr v
  obtain ⟨η,ηpos,positiveNear⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt (analytic u).deriv.continuousAt positive)
  let R := min (η/2) (min ((u-a)/2) ((terminal-u)/2))
  have Rpos : 0<R := lt_min (half_pos ηpos)
    (lt_min (half_pos (sub_pos.mpr au)) (half_pos (sub_pos.mpr uTerminal)))
  have Rη : R<η := (min_le_left _ _).trans_lt (half_lt_self ηpos)
  have Ra : R≤(u-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have Rt : R≤(terminal-u)/2 := (min_le_right _ _).trans (min_le_right _ _)
  have derivativeOn (s : ℝ) (hs : s∈Icc (u-R) (u+R)) : 0<deriv x s := by
    apply positiveNear
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  have mono : StrictMonoOn x (Icc (u-R) (u+R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun s _ => (analytic s).continuousAt.continuousWithinAt)
    intro s hs
    exact derivativeOn s (interior_subset hs)
  let far := K.curve '' Icc a (u-R) ∪ K.curve '' Icc (u+R) b
  have compactFar : IsCompact far := (isCompact_Icc.image cv).union (isCompact_Icc.image cv)
  have avoids : K.curve u∉far := by
    rintro (⟨s,hs,eq⟩|⟨s,hs,eq⟩)
    · exact (curve_distinct_short K (by linarith [hs.2])
        (by linarith [hs.1])) eq.symm
    · exact (curve_distinct_short K (by linarith [hs.1])
        (by linarith [hs.2])) eq
  obtain ⟨ρ,ρpos,away⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (compactFar.isClosed.isOpen_compl.mem_nhds avoids) (openRoom.mem_nhds atSite))
  let ε := ρ/3
  have εpos : 0<ε := by dsimp [ε]; positivity
  obtain ⟨σ,σpos,near⟩ := Metric.mem_nhds_iff.mp
    (cv.continuousAt.eventually (ball_mem_nhds (K.curve u) (show 0<ε/4 by positivity)))
  let δ := min (σ/2) (R/2)
  have δpos : 0<δ := lt_min (half_pos σpos) (half_pos Rpos)
  have δσ : δ<σ := (min_le_left _ _).trans_lt (half_lt_self σpos)
  have δR : δ<R := (min_le_right _ _).trans_lt (half_lt_self Rpos)
  have farEnough (Y : Space) (hY : Y∈far) : 2*ε≤dist Y (K.curve u) := by
    have hρ : ρ≤dist Y (K.curve u) := le_of_not_gt (fun h => (away h).1 hY)
    dsimp [ε]
    linarith
  refine ⟨{
    height := P
    sourceLeft := u-R
    sourceRight := u+R
    source_inside := ⟨by linarith,by linarith⟩
    site_inside := ⟨by linarith,by linarith⟩
    increasing := mono
    derivative_positive := fun s hs => by simpa only [(derivative s).deriv] using derivativeOn s hs
    radius := ε
    positiveRadius := εpos
    ball_in_room := ?_
    far := ?_
    sourceRadius := δ
    positiveSourceRadius := δpos
    source_window := ?_
    near := ?_ },by dsimp; linarith⟩
  · intro Y hY
    apply (away ?_).2
    change dist Y (K.curve u)<ρ
    have distance : dist Y (K.curve u)<2*ε := hY
    dsimp [ε] at distance
    linarith
  · intro s hs outside
    rcases outside with left|right
    · exact farEnough _ (Or.inl ⟨s,⟨hs.1,left⟩,rfl⟩)
    · exact farEnough _ (Or.inr ⟨s,⟨right,hs.2⟩,rfl⟩)
  · intro s hs
    constructor <;> linarith [hs.1,hs.2]
  · intro s hs
    apply ball_subset_closedBall
    apply near
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]

namespace PrivateSourceRoom
variable {K : AnalyticKnot} {a b u : ℝ} {room : Set Space}
    (Q : PrivateSourceRoom K a b u room)

/-- Every original point between two small endpoint choices lies strictly
inside the same private ball. -/
theorem original_inside {c d : ℝ}
    (hc : c∈Icc (u-Q.sourceRadius) (u+Q.sourceRadius))
    (hd : d∈Icc (u-Q.sourceRadius) (u+Q.sourceRadius)) :
    ∀s∈Icc c d, K.curve s∈ball (K.curve u) Q.radius := by
  intro s hs
  have near := Q.near s ⟨hc.1.trans hs.1,hs.2.trans hd.2⟩
  rw [mem_ball]
  exact (mem_closedBall.mp near).trans_lt (by linarith [Q.positiveRadius])

/-- The entire closed inserted chord lies in its actual open room, even
when the room itself need not be convex. -/
theorem chord_inside_room {c d : ℝ}
    (hc : c∈Icc (u-Q.sourceRadius) (u+Q.sourceRadius))
    (hd : d∈Icc (u-Q.sourceRadius) (u+Q.sourceRadius)) :
    chordTrace K.curve c d ⊆ room := by
  rintro Y ⟨v,hv,rfl⟩
  have near : edge (K.curve c) (K.curve d) v∈closedBall (K.curve u) (Q.radius/4) :=
    convex_closedBall (K.curve u) (Q.radius/4) (Q.near c hc) (Q.near d hd)
      (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
  apply Q.ball_in_room
  rw [mem_ball]
  exact (mem_closedBall.mp near).trans_lt (by linarith [Q.positiveRadius])

/-- Original points retained outside any small chosen source cut satisfy
the exact three geometric alternatives used by private graph motion. -/
theorem original_safe {c d : ℝ}
    (hc : c∈Icc (u-Q.sourceRadius) (u+Q.sourceRadius))
    (hd : d∈Icc (u-Q.sourceRadius) (u+Q.sourceRadius)) :
    ∀s∈Icc a b, s∉Ioo c d →
      2*Q.radius≤dist (K.curve s) (K.curve u) ∨
        Q.height (K.curve s)≤Q.height (K.curve c) ∨
        Q.height (K.curve d)≤Q.height (K.curve s) := by
  have cchart := Q.source_window hc
  have dchart := Q.source_window hd
  intro s hs notCut
  rcases le_or_gt s c with sc|cs
  · by_cases low : s≤Q.sourceLeft
    · exact Or.inl (Q.far s hs (Or.inl low))
    · exact Or.inr (Or.inl (Q.increasing.monotoneOn
        ⟨(lt_of_not_ge low).le,sc.trans cchart.2.le⟩ (Ioo_subset_Icc_self cchart) sc))
  · have ds : d≤s := le_of_not_gt (fun sd => notCut ⟨cs,sd⟩)
    by_cases high : Q.sourceRight≤s
    · exact Or.inl (Q.far s hs (Or.inr high))
    · exact Or.inr (Or.inr (Q.increasing.monotoneOn
        (Ioo_subset_Icc_self dchart) ⟨dchart.1.le.trans ds,(lt_of_not_ge high).le⟩ ds))

end PrivateSourceRoom

/-- Assemble the actual stage geometry from previously constructed source
rooms.  The retained-safety proof includes every literal previous chord. -/
theorem stage_geometries_of_source_rooms
    {K : AnalyticKnot} {a b f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (site : Fin n → ℝ) (rooms : Fin n → Set Space)
    (Q : ∀i,PrivateSourceRoom K a b (site i) (rooms i))
    (fB : f≤b) (below : ∀i,(Q i).sourceRight≤f)
    (endpoints : ∀i,
      W.left i∈Icc (site i-(Q i).sourceRadius) (site i+(Q i).sourceRadius) ∧
      W.right i∈Icc (site i-(Q i).sourceRadius) (site i+(Q i).sourceRadius))
    (disjointRooms : Pairwise (fun i j => Disjoint (rooms i) (rooms j))) :
    Nonempty (∀i:Fin n,PrivateStageGeometry K W i) := by
  refine ⟨fun i => ?_⟩
  have af : a<f := (W.order i).1.trans ((W.order i).2.1.trans (W.order i).2.2)
  have ab : a<b := af.trans_le fB
  have cchart := (Q i).source_window (endpoints i).1
  have dchart := (Q i).source_window (endpoints i).2
  refine {
    height := (Q i).height
    sourceLeft := (Q i).sourceLeft
    sourceRight := (Q i).sourceRight
    source_order := (Q i).site_inside.1.trans (Q i).site_inside.2
    height_increasing := (Q i).increasing
    cut_interior := cchart
    window_end := Ioo_subset_Icc_self dchart
    derivative_nonzero := ((Q i).derivative_positive _ (Ioo_subset_Icc_self cchart)).ne'
    center := K.curve (site i)
    radius := (Q i).radius
    original_inside := (Q i).original_inside (endpoints i).1 (endpoints i).2
    return_left_outside := ?_
    return_right_outside := ?_
    retained_safe := ?_ }
  · have far := (Q i).far a ⟨le_rfl,ab.le⟩ (Or.inl (Q i).source_inside.1.le)
    linarith [(Q i).positiveRadius]
  · have far := (Q i).far f ⟨af.le,fB⟩ (Or.inr (below i))
    linarith [(Q i).positiveRadius]
  · rintro Y ((⟨s,hs,rfl⟩|earlier)|onReturn)
    · have source : s∈Icc a b := ⟨hs.1.1,hs.1.2.trans fB⟩
      have notCut : s∉Ioo (W.left i) (W.right i) := hs.2 i (Nat.lt_succ_self i.val)
      rcases (Q i).original_safe (endpoints i).1 (endpoints i).2 s source notCut with far|low|high
      · exact Or.inr (Or.inl (by linarith [(Q i).positiveRadius]))
      · exact Or.inr (Or.inr (Or.inl low))
      · exact Or.inr (Or.inr (Or.inr high))
    · right
      left
      apply le_of_not_gt
      intro inside
      obtain ⟨j,hj,onChord⟩ := mem_iUnion₂.mp earlier
      have inEarlier : Y∈rooms j :=
        (Q j).chord_inside_room (endpoints j).1 (endpoints j).2 onChord
      have inCurrent : Y∈rooms i :=
        (Q i).ball_in_room (show dist Y (K.curve (site i))<2*(Q i).radius by
          linarith [(Q i).positiveRadius])
      have ji : j≠i := by
        intro same
        subst j
        exact lt_irrefl _ hj
      exact disjoint_left.mp (disjointRooms ji) inEarlier inCurrent
    · exact Or.inl onReturn

/-- Construct every actual private stage from sufficiently small ordered
source windows in finite disjoint open rooms.  The same endpoint budget
works for every return between `terminal` and `b`.  Earlier chords are
protected by room disjointness; their clearance is not an input field. -/
theorem private_stage_geometries_in_rooms
    (K : AnalyticKnot) {a terminal b : ℝ} {n : ℕ}
    (short : b<a+1) (terminalB : terminal≤b)
    (site : Fin n → ℝ) (sites : ∀i,a<site i ∧ site i<terminal)
    (rooms : Fin n → Set Space) (openRooms : ∀i,IsOpen (rooms i))
    (atSite : ∀i,K.curve (site i)∈rooms i)
    (disjointRooms : Pairwise (fun i j => Disjoint (rooms i) (rooms j))) :
    ∃ η>0, ∀ f:ℝ, terminal≤f → f≤b →
      ∀ W : OrderedWindows a f n,
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) →
        Nonempty (∀i:Fin n,PrivateStageGeometry K W i) := by
  classical
  choose Q below using fun i => local_private_source_room K (sites i).1 (sites i).2
    terminalB short (openRooms i) (atSite i)
  have allSmall : ∀ᶠ η:ℝ in 𝓝[>] 0, ∀i:Fin n, η<(Q i).sourceRadius :=
    Filter.eventually_all.mpr fun i =>
      (eventually_lt_nhds (Q i).positiveSourceRadius).filter_mono nhdsWithin_le_nhds
  have positive : ∀ᶠ η:ℝ in 𝓝[>] 0, 0<η := self_mem_nhdsWithin
  obtain ⟨η,ηpos,small⟩ := (positive.and allSmall).exists
  refine ⟨η,ηpos,?_⟩
  intro f terminalF fB W close
  have endpoints (i : Fin n) :
      W.left i∈Icc (site i-(Q i).sourceRadius) (site i+(Q i).sourceRadius) ∧
      W.right i∈Icc (site i-(Q i).sourceRadius) (site i+(Q i).sourceRadius) := by
    have left := abs_lt.mp ((close i).1.trans (small i))
    have right := abs_lt.mp ((close i).2.trans (small i))
    constructor <;> constructor <;> linarith
  exact stage_geometries_of_source_rooms W site rooms Q fB
    (fun i => (below i).le.trans terminalF) endpoints disjointRooms

/-- Every finite family of distinct original sites before the terminal
interval admits a common source budget producing all private stage
geometries.  The disjoint rooms are constructed as metric balls; no private
geometry, room, or retained-safety data is supplied to this theorem. -/
theorem private_stage_geometries_near_sites
    (K : AnalyticKnot) {a terminal b : ℝ} {n : ℕ}
    (short : b<a+1) (terminalB : terminal≤b)
    (site : Fin n → ℝ) (injective : Function.Injective site)
    (sites : ∀i,a<site i ∧ site i<terminal) :
    ∃ η>0, ∀ f:ℝ, terminal≤f → f≤b →
      ∀ W : OrderedWindows a f n,
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) →
        Nonempty (∀i:Fin n,PrivateStageGeometry K W i) := by
  have curveInjective : Function.Injective (fun i => K.curve (site i)) := by
    intro i j equal
    by_contra different
    have distinct : site i≠site j := fun eq => different (injective eq)
    rcases lt_or_gt_of_ne distinct with before|after
    · exact (curve_distinct_short K before (by linarith [(sites i).1,(sites j).2])) equal.symm
    · exact (curve_distinct_short K after (by linarith [(sites j).1,(sites i).2])) equal
  have each (i j : Fin n) :
      ∀ᶠ ε:ℝ in 𝓝[>] 0, i≠j → 2*ε<dist (K.curve (site i)) (K.curve (site j)) := by
    by_cases equal : i=j
    · exact Eventually.of_forall (fun _ different => (different equal).elim)
    · have positive : 0<dist (K.curve (site i)) (K.curve (site j)) :=
        dist_pos.mpr (fun same => equal (curveInjective same))
      filter_upwards [(eventually_lt_nhds (half_pos positive)).filter_mono nhdsWithin_le_nhds]
        with ε small
      intro _
      linarith
  have all : ∀ᶠ ε:ℝ in 𝓝[>] 0, ∀i j:Fin n,
      i≠j → 2*ε<dist (K.curve (site i)) (K.curve (site j)) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => each i j
  have positive : ∀ᶠ ε:ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,εpos,apart⟩ := (positive.and all).exists
  let rooms (i : Fin n) := ball (K.curve (site i)) ε
  have disjointRooms : Pairwise (fun i j => Disjoint (rooms i) (rooms j)) := by
    intro i j different
    exact ball_disjoint_ball (by linarith [apart i j different])
  exact private_stage_geometries_in_rooms K short terminalB site sites rooms
    (fun _ => isOpen_ball) (fun _ => mem_ball_self εpos) disjointRooms

/-- One source budget works for every subsequently selected injective
subfamily of a fixed finite set of original sites.  Thus both the nearby
return and the unsupported subset may be chosen after the private-room
construction. -/
theorem private_stage_geometries_near_finite_sites
    (K : AnalyticKnot) {a terminal b : ℝ}
    (short : b<a+1) (terminalB : terminal≤b)
    (S : Set ℝ) (finite : S.Finite) (sites : ∀s∈S,a<s ∧ s<terminal) :
    ∃ η>0, ∀ f:ℝ, terminal≤f → f≤b →
      ∀ (n:ℕ) (W : OrderedWindows a f n) (site : Fin n → ℝ),
        (∀i,site i∈S) → Function.Injective site →
        (∀i,|W.left i-site i|<η ∧ |W.right i-site i|<η) →
        Nonempty (∀i:Fin n,PrivateStageGeometry K W i) := by
  classical
  letI : Fintype S := finite.fintype
  have curveInjective : Function.Injective (fun s:S => K.curve s) := by
    intro s t equal
    by_contra different
    have distinct : (s:ℝ)≠(t:ℝ) := fun eq => different (Subtype.ext eq)
    rcases lt_or_gt_of_ne distinct with before|after
    · exact (curve_distinct_short K before
        (by linarith [(sites s s.property).1,(sites t t.property).2])) equal.symm
    · exact (curve_distinct_short K after
        (by linarith [(sites t t.property).1,(sites s s.property).2])) equal
  have each (s t : S) :
      ∀ᶠ ε:ℝ in 𝓝[>] 0, s≠t → 2*ε<dist (K.curve s) (K.curve t) := by
    by_cases equal : s=t
    · exact Eventually.of_forall (fun _ different => (different equal).elim)
    · have positive : 0<dist (K.curve s) (K.curve t) :=
        dist_pos.mpr (fun same => equal (curveInjective same))
      filter_upwards [(eventually_lt_nhds (half_pos positive)).filter_mono nhdsWithin_le_nhds]
        with ε small
      intro _
      linarith
  have all : ∀ᶠ ε:ℝ in 𝓝[>] 0, ∀s t:S, s≠t → 2*ε<dist (K.curve s) (K.curve t) :=
    Filter.eventually_all.mpr fun s => Filter.eventually_all.mpr fun t => each s t
  have positive : ∀ᶠ ε:ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  obtain ⟨ε,εpos,apart⟩ := (positive.and all).exists
  let rooms (s : S) := ball (K.curve s) ε
  have disjointRooms : Pairwise (fun s t => Disjoint (rooms s) (rooms t)) := by
    intro s t different
    exact ball_disjoint_ball (by linarith [apart s t different])
  choose Q below using fun s:S => local_private_source_room K (sites s s.property).1
    (sites s s.property).2 terminalB short isOpen_ball (mem_ball_self εpos)
  have allSmall : ∀ᶠ η:ℝ in 𝓝[>] 0, ∀s:S, η<(Q s).sourceRadius :=
    Filter.eventually_all.mpr fun s =>
      (eventually_lt_nhds (Q s).positiveSourceRadius).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,ηpos,small⟩ := (positive.and allSmall).exists
  refine ⟨η,ηpos,?_⟩
  intro f terminalF fB n W site physical injective close
  let selected (i : Fin n) : S := ⟨site i,physical i⟩
  have selectedInjective : Function.Injective selected := by
    intro i j equal
    exact injective (congrArg Subtype.val equal)
  have endpoints (i : Fin n) :
      W.left i∈Icc (site i-(Q (selected i)).sourceRadius) (site i+(Q (selected i)).sourceRadius) ∧
      W.right i∈Icc (site i-(Q (selected i)).sourceRadius) (site i+(Q (selected i)).sourceRadius) := by
    have left := abs_lt.mp ((close i).1.trans (small (selected i)))
    have right := abs_lt.mp ((close i).2.trans (small (selected i)))
    constructor <;> constructor <;> linarith
  have disjointSelected : Pairwise (fun i j => Disjoint (rooms (selected i)) (rooms (selected j))) := by
    intro i j different
    exact disjointRooms (fun equal => different (selectedInjective equal))
  exact stage_geometries_of_source_rooms W site (fun i => rooms (selected i))
    (fun i => Q (selected i)) fB (fun i => (below (selected i)).le.trans terminalF)
    endpoints disjointSelected

end
end Trefoil.FixedReturn
