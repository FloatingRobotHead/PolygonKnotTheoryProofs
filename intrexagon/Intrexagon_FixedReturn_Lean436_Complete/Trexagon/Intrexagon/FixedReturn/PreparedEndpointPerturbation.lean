import Intrexagon.FixedReturn.EndpointPerturbation
import Intrexagon.FixedReturn.PreparationPlanes
import Intrexagon.FixedReturn.PreparationOrdered
import Intrexagon.FixedReturn.FinitePrivateMotion
import IntrexagonGraphCutData436

/-!
# Simultaneous rightward perturbation of prepared left endpoints

Each new left endpoint restores the corresponding original prefix and
shortens the existing chord.  The private height, radius, room and right
endpoint remain fixed.  Actual local graph motions supply the finite
ambient comparison before dense good-plane points are selected.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section

/-- Narrowing only the left endpoint retains the original graph height,
private radius, and room, including safety of all newly retained originals. -/
def graphCutData_narrow_left
    {K : AnalyticKnot} {a b f site c d c' : ℝ} {room : Set Space}
    (g : Intrexagon.GraphCutData K a b site room (c,d))
    (fB : f≤b) (left : c≤c') (right : c'<d) :
    Intrexagon.GraphCutData K a f site room (c',d) where
  height := g.height
  radius := g.radius
  positive := g.positive
  increasing := fun _ hs _ ht lt =>
    g.increasing ⟨left.trans hs.1,hs.2⟩ ⟨left.trans ht.1,ht.2⟩ lt
  near := fun s hs => g.near s ⟨left.trans hs.1,hs.2⟩
  support := g.support
  retained := by
    intro s hs notNew
    have newMem : c'∈Icc c d := ⟨left,right.le⟩
    by_cases old : s∈Ioo c d
    · have before : s≤c' := le_of_not_gt (fun after => notNew ⟨after,old.2⟩)
      exact Or.inr (Or.inl (g.increasing.monotoneOn (Ioo_subset_Icc_self old) newMem before))
    · rcases g.retained s ⟨hs.1,hs.2.trans fB⟩ old with far|low|high
      · exact Or.inl far
      · exact Or.inr (Or.inl (low.trans
          (g.increasing.monotoneOn (left_mem_Icc.mpr (left.trans right.le)) newMem left)))
      · exact Or.inr (Or.inr high)

theorem graphCutData_arc_in_room
    {K : AnalyticKnot} {a b site c d : ℝ} {room : Set Space}
    (g : Intrexagon.GraphCutData K a b site room (c,d)) :
    K.curve '' Icc c d ⊆ room := by
  rintro Y ⟨s,hs,rfl⟩
  apply g.support
  rw [mem_ball]
  exact (mem_closedBall.mp (g.near s hs)).trans_lt (by linarith [g.positive])

theorem graphCutData_chord_in_ball
    {K : AnalyticKnot} {a b site c d : ℝ} {room : Set Space}
    (g : Intrexagon.GraphCutData K a b site room (c,d)) (cd : c≤d) :
    chordTrace K.curve c d ⊆ ball (K.curve site) (2*g.radius) := by
  rintro Y ⟨v,hv,rfl⟩
  have near : edge (K.curve c) (K.curve d) v∈closedBall (K.curve site) (g.radius/4) :=
    convex_closedBall (K.curve site) (g.radius/4)
      (g.near c (left_mem_Icc.mpr cd)) (g.near d (right_mem_Icc.mpr cd))
      (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel 1 v)
  rw [mem_ball]
  exact (mem_closedBall.mp near).trans_lt (by linarith [g.positive])

/-- Every original point outside the old source cut, the unchanged return,
and every point outside the private room is protected. -/
def endpointFixed (K : AnalyticKnot) (a f c d : ℝ) (room : Set Space) : Set Space :=
  (K.curve '' (Icc a f \ Ioo c d) ∪ chordTrace K.curve a f) ∪ roomᶜ

/-- The actual prepared graph supplies an interval of left-endpoint moves
whose ambient motions preserve all original exterior points and the room
complement.  Only the old closed chord's return clearance is needed. -/
theorem graphCutData_endpoint_interval
    {K : AnalyticKnot} {a f site c d : ℝ} {room : Set Space}
    (g : Intrexagon.GraphCutData K a f site room (c,d)) (cd : c<d)
    (clear : Disjoint (chordTrace K.curve c d) (chordTrace K.curve a f)) :
    ∃e∈Ioo c d, ∀s∈Icc c e,
      AmbientIsotopicFixing (endpointFixed K a f c d room)
        (chordTrace K.curve c d) (K.curve '' Icc c s ∪ chordTrace K.curve s d) := by
  let H := heightCoordinates K g.height cd g.increasing
  let R : Set Space := (ball (K.curve site) (2*g.radius))ᶜ ∪ chordTrace K.curve a f
  have closed : IsClosed R := isOpen_ball.isClosed_compl.union (compact_chordTrace K.curve a f).isClosed
  have apart : Disjoint (chordTrace K.curve c d) R := disjoint_union_right.mpr
    ⟨Set.disjoint_left.mpr (fun Y onChord outside => outside (graphCutData_chord_in_ball g cd.le onChord)),clear⟩
  obtain ⟨e,inside,motion⟩ := H.left_endpoint_interval_ambient
    (left_mem_Icc.mpr cd.le) (right_mem_Icc.mpr cd.le) cd R closed apart
  have fixed : endpointFixed K a f c d room ⊆
      R ∪ {Y:Space | g.height Y≤g.height (K.curve c) ∨ g.height (K.curve d)≤g.height Y} := by
    rintro Y ((⟨s,hs,rfl⟩|onReturn)|outside)
    · rcases g.retained s hs.1 hs.2 with far|low|high
      · exact Or.inl (Or.inl (not_lt_of_ge far))
      · exact Or.inr (Or.inl low)
      · exact Or.inr (Or.inr high)
    · exact Or.inl (Or.inr onReturn)
    · exact Or.inl (Or.inl (fun near => outside (g.support near)))
  refine ⟨e,inside,?_⟩
  intro s hs
  obtain ⟨J,forward,inverse,start,fixes,finish⟩ := motion s hs
  exact ⟨J,forward,inverse,start,fun t Y hY => fixes t Y (fixed hY),finish⟩

namespace OrderedWindows

/-- The same right endpoints with independently shortened left endpoints. -/
def narrowLeft {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (c : Fin n → ℝ)
    (inside : ∀i,c i∈Ico (W.left i) (W.right i)) : OrderedWindows a f n where
  left := c
  right := W.right
  order i := ⟨(W.order i).1.trans_le (inside i).1,(inside i).2,(W.order i).2.2⟩
  separated i j ij := (W.separated i j ij).trans (inside j).1

/-- Shrinking the source cuts restores exactly their original prefixes. -/
theorem narrowLeft_retainedParams
    {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (c : Fin n → ℝ)
    (inside : ∀i,c i∈Ico (W.left i) (W.right i)) :
    (W.narrowLeft c inside).retainedParams n =
      W.retainedParams n ∪ ⋃i:Fin n,Icc (W.left i) (c i) := by
  classical
  ext s
  constructor
  · intro hs
    by_cases old : s∈W.retainedParams n
    · exact Or.inl old
    · have removed : ∃i:Fin n, s∈Ioo (W.left i) (W.right i) := by
        by_contra none
        exact old ⟨hs.1,fun i _ hit => none ⟨i,hit⟩⟩
      obtain ⟨i,hit⟩ := removed
      have before : s≤c i := le_of_not_gt (fun after => hs.2 i i.isLt ⟨after,hit.2⟩)
      exact Or.inr (mem_iUnion.mpr ⟨i,⟨hit.1.le,before⟩⟩)
  · rintro (old|new)
    · exact ⟨old.1,fun i hi hit => old.2 i hi ⟨(inside i).1.trans_lt hit.1,hit.2⟩⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp new
      refine ⟨⟨(W.order i).1.le.trans hi.1,hi.2.trans ((inside i).2.le.trans (W.order i).2.2.le)⟩,?_⟩
      intro j _ hit
      rcases lt_trichotomy j i with earlier|same|later
      · exact not_lt_of_ge ((W.separated j i earlier).trans hi.1) hit.2
      · subst j
        exact not_lt_of_ge hi.2 hit.1
      · have before : s≤c j := hi.2.trans
          ((inside i).2.le.trans ((W.separated i j later).trans (inside j).1))
        exact not_lt_of_ge before hit.1

/-- The fully shortened trace retains the old common exterior and replaces
each old chord by its restored original prefix and its shortened chord. -/
theorem narrowLeft_prefix_all
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n) (c : Fin n → ℝ)
    (inside : ∀i,c i∈Ico (W.left i) (W.right i)) :
    (W.narrowLeft c inside).prefixTrace K.curve n =
      (K.curve '' W.retainedParams n ∪ chordTrace K.curve a f) ∪
        ⋃i:Fin n,(K.curve '' Icc (W.left i) (c i) ∪ chordTrace K.curve (c i) (W.right i)) := by
  rw [prefixTrace,W.narrowLeft_retainedParams c inside,image_union,image_iUnion]
  ext Y
  simp only [mem_union,mem_iUnion,previousChords,narrowLeft]
  constructor
  · rintro (((old|⟨i,restored⟩)|⟨i,_,chord⟩)|onReturn)
    · exact Or.inl (Or.inl old)
    · exact Or.inr ⟨i,Or.inl restored⟩
    · exact Or.inr ⟨i,Or.inr chord⟩
    · exact Or.inl (Or.inr onReturn)
  · rintro ((old|onReturn)|⟨i,restored|chord⟩)
    · exact Or.inl (Or.inl (Or.inl old))
    · exact Or.inr onReturn
    · exact Or.inl (Or.inl (Or.inr ⟨i,restored⟩))
    · exact Or.inl (Or.inr ⟨i,i.isLt,chord⟩)

private theorem motion_preserves_clearance {P S T R : Set Space}
    (motion : AmbientIsotopicFixing P S T) (retained : R⊆P) (clear : Disjoint S R) :
    Disjoint T R := by
  obtain ⟨H,_,_,_,fixed,finish⟩ := motion
  rw [←finish]
  apply Set.disjoint_left.mpr
  rintro Y ⟨X,hX,rfl⟩ hY
  have same : H 1 X=X := (H 1).injective (fixed 1 (H 1 X) (retained hY))
  exact disjoint_left.mp clear hX (same ▸ hY)

/-- Perturb all left endpoints in their actual private rooms, choosing
anchored good planes for the same fixed return.  The complete edited trace
keeps its knot type, each finished chord stays clear of the return, and
each narrowed cut retains the original height and private radius. -/
theorem exists_anchored_narrowing
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (site : Fin n → ℝ) (rooms : Fin n → Set Space)
    (apart : Pairwise (fun i j => Disjoint (rooms i) (rooms j)))
    (graphs : ∀i,Intrexagon.GraphCutData K a f (site i) (rooms i) (W.left i,W.right i))
    (clear : ∀i,Disjoint (chordTrace K.curve (W.left i) (W.right i)) (chordTrace K.curve a f))
    (F : ReturnCenter K a f) (nonplanar : ¬LiesInPlane K)
    (anchor_partners : (Intrexagon.obstructedSecants K a).Countable) :
    ∃ (W' : OrderedWindows a f n) (planes : Fin n → AnchoredGoodCut K a f)
      (newGraphs : ∀i,Intrexagon.GraphCutData K a f (site i) (rooms i) (W'.left i,W'.right i)),
      (∀i,W.left i<W'.left i ∧ W'.left i<W.right i ∧ W'.right i=W.right i) ∧
      (∀i,(planes i).normal (K.curve (W'.left i))=(planes i).level) ∧
      (∀i,(graphs i).height (deriv K.curve (W'.left i))≠0) ∧
      (∀i,(newGraphs i).height=(graphs i).height ∧ (newGraphs i).radius=(graphs i).radius) ∧
      AmbientIsotopic (W.prefixTrace K.curve n) (W'.prefixTrace K.curve n) ∧
      (∀i,Disjoint (chordTrace K.curve (W'.left i) (W'.right i)) (chordTrace K.curve a f)) ∧
      ∀i,K.curve '' Icc (W'.left i) (W'.right i) ⊆ rooms i ∧
        chordTrace K.curve (W'.left i) (W'.right i) ⊆ rooms i := by
  classical
  choose e eInside move using fun i => graphCutData_endpoint_interval (graphs i)
    (W.order i).2.1 (clear i)
  have heightNonzero (i : Fin n) : (graphs i).height≠0 := by
    intro zero
    have strict := (graphs i).increasing (left_mem_Icc.mpr (W.order i).2.1.le)
      (right_mem_Icc.mpr (W.order i).2.1.le) (W.order i).2.1
    simp [zero] at strict
  obtain ⟨c,planes,cInside,onPlane,derivative⟩ := F.choose_cutting_points_with_heights
    nonplanar anchor_partners W.left e (fun i => (eInside i).1)
      (fun i => (graphs i).height) heightNonzero
  have inside (i : Fin n) : c i∈Ico (W.left i) (W.right i) :=
    ⟨(cInside i).1.le,(cInside i).2.trans (eInside i).2⟩
  let W' := W.narrowLeft c inside
  let newGraphs (i : Fin n) :
      Intrexagon.GraphCutData K a f (site i) (rooms i) (W'.left i,W'.right i) :=
    graphCutData_narrow_left (graphs i) le_rfl (inside i).1 (inside i).2
  let base := K.curve '' W.retainedParams n ∪ chordTrace K.curve a f
  let oldPiece (i : Fin n) := chordTrace K.curve (W.left i) (W.right i)
  let newPiece (i : Fin n) := K.curve '' Icc (W.left i) (c i) ∪ chordTrace K.curve (c i) (W.right i)
  have oldRoom (i : Fin n) : oldPiece i⊆rooms i :=
    (graphCutData_chord_in_ball (graphs i) (W.order i).2.1.le).trans (graphs i).support
  have newRoom (i : Fin n) : newPiece i⊆rooms i := by
    rintro Y (⟨s,hs,rfl⟩|onChord)
    · exact graphCutData_arc_in_room (graphs i)
        ⟨s,⟨hs.1,hs.2.trans (inside i).2.le⟩,rfl⟩
    · exact (newGraphs i).support
        (graphCutData_chord_in_ball (newGraphs i) (inside i).2.le onChord)
  have motions (i : Fin n) (_hi : i∈(Finset.univ:Finset (Fin n))) :
      AmbientIsotopicFixing
        (base ∪ ⋃j∈(Finset.univ:Finset (Fin n)),⋃(_ : j≠i),(newPiece j ∪ oldPiece j))
        (oldPiece i) (newPiece i) := by
    have fixed :
        (base ∪ ⋃j∈(Finset.univ:Finset (Fin n)),⋃(_ : j≠i),(newPiece j ∪ oldPiece j)) ⊆
          endpointFixed K a f (W.left i) (W.right i) (rooms i) := by
      rintro Y ((⟨s,hs,rfl⟩|onReturn)|other)
      · exact Or.inl (Or.inl ⟨s,⟨hs.1,hs.2 i i.isLt⟩,rfl⟩)
      · exact Or.inl (Or.inr onReturn)
      · obtain ⟨j,_,other⟩ := mem_iUnion₂.mp other
        obtain ⟨different,onPiece⟩ := mem_iUnion.mp other
        have inRoom : Y∈rooms j := onPiece.elim (fun h => newRoom j h) (fun h => oldRoom j h)
        exact Or.inr (fun here => disjoint_left.mp (apart different) inRoom here)
    obtain ⟨J,forward,inverse,start,fixes,finish⟩ := move i (c i) (Ioo_subset_Icc_self (cInside i))
    exact ⟨J,forward,inverse,start,fun t Y hY => fixes t Y (fixed hY),finish⟩
  have combined := finite_private_isotopy Finset.univ newPiece oldPiece base motions
  have oldTrace : (base ∪ ⋃i∈(Finset.univ:Finset (Fin n)),oldPiece i) = W.prefixTrace K.curve n := by
    simp [base,oldPiece,prefixTrace,previousChords,union_assoc,union_left_comm,union_comm]
  have newTrace : (base ∪ ⋃i∈(Finset.univ:Finset (Fin n)),newPiece i) = W'.prefixTrace K.curve n := by
    simpa [base,newPiece,W'] using (W.narrowLeft_prefix_all (K:=K) c inside).symm
  rw [oldTrace,newTrace] at combined
  have newClear (i : Fin n) :
      Disjoint (chordTrace K.curve (W'.left i) (W'.right i)) (chordTrace K.curve a f) := by
    have whole := motion_preserves_clearance (move i (c i) (Ioo_subset_Icc_self (cInside i)))
      (fun Y hY => Or.inl (Or.inr hY)) (clear i)
    exact whole.mono_left (fun Y hY => Or.inr hY)
  refine ⟨W',planes,newGraphs,fun i => ⟨(cInside i).1,(inside i).2,rfl⟩,
    onPlane,derivative,fun _ => ⟨rfl,rfl⟩,combined.forget,newClear,?_⟩
  intro i
  exact ⟨graphCutData_arc_in_room (newGraphs i),
    (graphCutData_chord_in_ball (newGraphs i) (inside i).2.le).trans (newGraphs i).support⟩

end OrderedWindows
end
end Trefoil.FixedReturn
