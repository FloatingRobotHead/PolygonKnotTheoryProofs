module

public import KnotRemanence.DescendingLayeredForms

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Parameter intervals containing the moving parts of the outside arcs.
The complementary pieces belong to the common core and its collars. -/
structure DescendingOutsideIntervals (A : Type*) where
  left : A → ℝ
  right : A → ℝ
  nondegenerate : ∀ a, left a < right a
  separated : Pairwise (fun a b => Disjoint (Icc (left a) (right a)) (Icc (left b) (right b)))

variable {A : Type*}

def DescendingOutsideIntervals.outside (L : DescendingOutsideIntervals A) : Set ℝ :=
  ⋃ a, Icc (L.left a) (L.right a)

theorem DescendingOutsideIntervals.outside_closed [Finite A] (L : DescendingOutsideIntervals A) :
    IsClosed L.outside :=
  (isCompact_iUnion fun a => isCompact_Icc (a := L.left a) (b := L.right a)).isClosed

/-- A continuous common height assignment is decreasing at unit speed
through every outside interval and is zero at the singular parameters. -/
theorem exists_descending_common_height (M V : Set ℝ)
    (hM : IsClosed M) (hV : IsClosed V) (hdis : Disjoint M V) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ t ∈ M, h t = -t) ∧ ∀ t ∈ V, h t = 0 := by
  classical
  let h₀ : ℝ → ℝ := M.piecewise (fun t => -t) (fun _ => 0)
  have h₁ (t : ℝ) (ht : t ∈ M) : h₀ t = -t := Set.piecewise_eq_of_mem _ _ _ ht
  have h₂ (t : ℝ) (ht : t ∈ V) : h₀ t = 0 :=
    Set.piecewise_eq_of_notMem _ _ _ (fun hm => Set.disjoint_left.mp hdis hm ht)
  have hcont : ContinuousOn h₀ (M ∪ V) :=
    (continuous_neg.continuousOn.congr h₁).union_of_isClosed
      (continuous_const.continuousOn.congr h₂) hM hV
  let U := M ∪ V
  let hOn : C(U,ℝ) := ⟨h₀ ∘ Subtype.val,continuousOn_iff_continuous_restrict.mp hcont⟩
  obtain ⟨h,he⟩ := hOn.exists_restrict_eq (hM.union hV)
  have hAt (x : ℝ) (hx : x ∈ M ∪ V) : h x = h₀ x := congrArg (fun f : C(U,ℝ) => f ⟨x,hx⟩) he
  exact ⟨h,h.continuous,fun x hx => (hAt x (Or.inl hx)).trans (h₁ x hx),
    fun x hx => (hAt x (Or.inr hx)).trans (h₂ x hx)⟩

/-- Reflection of the parameter interval into its height interval,
extended constantly over its complementary half-lines. -/
def DescendingOutsideIntervals.paramAt (L : DescendingOutsideIntervals A) (j : A)
    (z : ℝ) : ℝ := min (L.right j) (max (L.left j) (-z))

theorem DescendingOutsideIntervals.paramAt_mem (L : DescendingOutsideIntervals A) (j : A)
    (z : ℝ) : L.paramAt j z ∈ Icc (L.left j) (L.right j) := by
  exact ⟨le_min (L.nondegenerate j).le (le_max_left _ _),min_le_left _ _⟩

theorem DescendingOutsideIntervals.paramAt_neg (L : DescendingOutsideIntervals A) (j : A)
    {t : ℝ} (ht : t ∈ Icc (L.left j) (L.right j)) : L.paramAt j (-t) = t := by
  simp [DescendingOutsideIntervals.paramAt, max_eq_right ht.1,min_eq_right ht.2]

theorem DescendingOutsideIntervals.paramAt_continuous (L : DescendingOutsideIntervals A) (j : A) :
    Continuous (L.paramAt j) :=
  continuous_const.min (continuous_const.max continuous_neg)

theorem DescendingOutsideIntervals.paramAt_interior (L : DescendingOutsideIntervals A) (j : A)
    {z : ℝ} (hz : z ∈ Ioo (-L.right j) (-L.left j)) :
    L.paramAt j z ∈ Ioo (L.left j) (L.right j) := by
  have h₁ : L.left j < -z := by linarith [hz.2]
  have h₂ : -z < L.right j := by linarith [hz.1]
  simpa [DescendingOutsideIntervals.paramAt,max_eq_right h₁.le,min_eq_right h₂.le] using
    (show -z ∈ Ioo (L.left j) (L.right j) from ⟨h₁,h₂⟩)

theorem DescendingOutsideIntervals.paramAt_boundary (L : DescendingOutsideIntervals A) (j : A)
    {z : ℝ} (hz : z ∉ Ioo (-L.right j) (-L.left j)) :
    L.paramAt j z = L.left j ∨ L.paramAt j z = L.right j := by
  rcases le_or_gt z (-L.right j) with h | h
  · have h' : L.right j ≤ -z := by linarith
    exact Or.inr (min_eq_left (h'.trans (le_max_right _ _)))
  · have h' : -z ≤ L.left j := by
      by_contra! hc
      exact hz ⟨h,by linarith⟩
    exact Or.inl (by simp [DescendingOutsideIntervals.paramAt,max_eq_left h',
      min_eq_right (L.nondegenerate j).le])

/-- A comparison chart for two planar shadows. The only variable parts
are the outside arcs to the right of the common core and collars. -/
structure AlignedDescendingShadows (L : DescendingOutsideIntervals A)
    (p q : ℝ → ProjectionPlane) : Prop where
  core_eq : ∀ t, (∀ j, t ∉ Ioo (L.left j) (L.right j)) → p t = q t ∧ (p t).1 ≤ 0
  nonneg : ∀ j t, t ∈ Icc (L.left j) (L.right j) → 0 ≤ (p t).1
  positive : ∀ j t, t ∈ Ioo (L.left j) (L.right j) → 0 < (p t).1 ∧ 0 < (q t).1

theorem DescendingOutsideIntervals.boundary_clear (L : DescendingOutsideIntervals A)
    (j : A) {t : ℝ} (ht : t = L.left j ∨ t = L.right j) :
    ∀ k, t ∉ Ioo (L.left k) (L.right k) := by
  intro k hk
  by_cases he : j = k
  · subst k
    rcases ht with rfl | rfl
    · exact (lt_irrefl _) hk.1
    · exact (lt_irrefl _) hk.2
  · have hmem : t ∈ Icc (L.left j) (L.right j) := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl,(L.nondegenerate j).le⟩
      · exact ⟨(L.nondegenerate j).le,le_rfl⟩
    exact Set.disjoint_left.mp (L.separated he) hmem (Ioo_subset_Icc_self hk)

def AlignedDescendingShadows.tracks {L : DescendingOutsideIntervals A}
    {p q : ℝ → ProjectionPlane} (H : AlignedDescendingShadows L p q)
    (hp : Continuous p) (hq : Continuous q) (j : A) :
    DescendingTrackPair where
  heights := Icc (-L.right j) (-L.left j)
  active := Ioo (-L.right j) (-L.left j)
  x₀ z := (p (L.paramAt j z)).1
  x₁ z := (q (L.paramAt j z)).1
  y₀ z := (p (L.paramAt j z)).2
  y₁ z := (q (L.paramAt j z)).2
  continuous_x₀ := hp.fst.comp (L.paramAt_continuous j)
  continuous_x₁ := hq.fst.comp (L.paramAt_continuous j)
  continuous_y₀ := hp.snd.comp (L.paramAt_continuous j)
  continuous_y₁ := hq.snd.comp (L.paramAt_continuous j)
  nonneg_x₀ z := H.nonneg j _ (L.paramAt_mem j z)
  positive_active z hz := H.positive j _ (L.paramAt_interior j hz)
  same_outside z hz := by
    have he := (H.core_eq _ (L.boundary_clear j (L.paramAt_boundary j hz))).1
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- The comparison of aligned shadows works with any common height
function having the required clock on the outside arcs. -/
theorem AlignedDescendingShadows.ambientRelated [Fintype A] {L : DescendingOutsideIntervals A}
    {p q : ℝ → ProjectionPlane} (H : AlignedDescendingShadows L p q)
    (hp : Continuous p) (hq : Continuous q) (h : ℝ → ℝ) (hh : ∀ t ∈ L.outside, h t = -t) :
    AmbientRelated (fun t => pullPoint (p t).1 (p t).2 (h t))
      (fun t => pullPoint (q t).1 (q t).2 (h t)) := by
  let T := H.tracks hp hq
  have hdis : Pairwise (fun i j => Disjoint (T i).active (T j).heights) := by
    intro i j hne
    rw [Set.disjoint_left]
    intro z hi hj
    change z ∈ Ioo (-L.right i) (-L.left i) at hi
    change z ∈ Icc (-L.right j) (-L.left j) at hj
    have hi' : -z ∈ Icc (L.left i) (L.right i) := ⟨by linarith [hi.2],by linarith [hi.1]⟩
    have hj' : -z ∈ Icc (L.left j) (L.right j) := ⟨by linarith [hj.2],by linarith [hj.1]⟩
    exact Set.disjoint_left.mp (L.separated hne) hi' hj'
  obtain ⟨F,hfixed,htrack⟩ := descendingTracks_joint_isotopy T hdis
  refine ⟨F,fun t => ?_⟩
  by_cases ht : t ∈ L.outside
  · obtain ⟨j,hj⟩ := mem_iUnion.mp ht
    have hz : -t ∈ (T j).heights := by
      change -t ∈ Icc (-L.right j) (-L.left j)
      exact ⟨by linarith [hj.2],by linarith [hj.1]⟩
    have he := htrack j (-t) hz
    simpa only [hh t ht, T, AlignedDescendingShadows.tracks, DescendingTrackPair.source,
      DescendingTrackPair.target,L.paramAt_neg j hj] using he
  · have ha : ∀ j, t ∉ Ioo (L.left j) (L.right j) :=
      fun j hj => ht (mem_iUnion.mpr ⟨j,Ioo_subset_Icc_self hj⟩)
    obtain ⟨he,hleft⟩ := H.core_eq t ha
    simpa only [← he] using hfixed 1 (pullPoint (p t).1 (p t).2 (h t)) hleft

def PlanarPairedCurve.singularParameters {J : Type*} (C : PlanarPairedCurve J)
    (singular : J → Bool) : Set ℝ :=
  range (fun i : {k : J // singular k = true} × Bool => C.endpoints (i.1.1,i.2))

theorem PlanarPairedCurve.singularParameters_finite {J : Type*} [Finite J]
    (C : PlanarPairedCurve J) (singular : J → Bool) : (C.singularParameters singular).Finite :=
  finite_range _

theorem PlanarPairedCurve.mem_singularParameters {J : Type*} (C : PlanarPairedCurve J)
    {singular : J → Bool} {j : J} (hj : singular j = true) (e : Bool) :
    C.endpoints (j,e) ∈ C.singularParameters singular :=
  ⟨(⟨j,hj⟩,e),rfl⟩

theorem PlanarPairedCurve.compatible_of_clock {J : Type*} (C : PlanarPairedCurve J)
    (singular : J → Bool) (M V : Set ℝ) (h : ℝ → ℝ)
    (hm : ∀ t ∈ M, h t = -t) (hv : ∀ t ∈ V, h t = 0)
    (hS : C.singularParameters singular ⊆ V)
    (hO : ∀ j, singular j = false → ∀ e : Bool, C.endpoints (j,e) ∈ M) :
    C.CompatibleHeights singular h := by
  intro j
  cases hj : singular j
  · simp only [hj,Bool.false_eq_true,ite_false,hm _ (hO j hj false),hm _ (hO j hj true)]
    exact neg_lt_neg (C.ordered_endpoints j)
  · simp only [hj,ite_true]
    rw [hv _ (hS (C.mem_singularParameters hj false)),hv _ (hS (C.mem_singularParameters hj true))]

/-- Descending singular diagrams in a common core chart are ambient
isotopic. The input heights need only encode the descending inequalities.
The proof constructs a common clock and straightens all outside arcs. -/
theorem aligned_descending_lifts_ambientRelated
    {A B : Type*} [Finite A] [Finite B] {I : Type*} [Fintype I]
    (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B)
    (sP : A → Bool) (sQ : B → Bool)
    (hP : IsClosedMap P.curve) (hQ : IsClosedMap Q.curve)
    (L : DescendingOutsideIntervals I) (H : AlignedDescendingShadows L P.curve Q.curve)
    (hsep : Disjoint L.outside (P.singularParameters sP ∪ Q.singularParameters sQ))
    (hOP : ∀ j, sP j = false → ∀ e : Bool, P.endpoints (j,e) ∈ L.outside)
    (hOQ : ∀ j, sQ j = false → ∀ e : Bool, Q.endpoints (j,e) ∈ L.outside)
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hPu : P.CompatibleHeights sP u) (hQv : Q.CompatibleHeights sQ v) :
    AmbientRelated (fun t => pullPoint (P.curve t).1 (P.curve t).2 (u t))
      (fun t => pullPoint (Q.curve t).1 (Q.curve t).2 (v t)) := by
  let V := P.singularParameters sP ∪ Q.singularParameters sQ
  have hV : IsClosed V :=
    ((P.singularParameters_finite sP).union (Q.singularParameters_finite sQ)).isClosed
  obtain ⟨h,hc,hm,hs⟩ := exists_descending_common_height L.outside V L.outside_closed hV hsep
  have hPh : P.CompatibleHeights sP h :=
    P.compatible_of_clock sP _ _ h hm hs subset_union_left hOP
  have hQh : Q.CompatibleHeights sQ h :=
    Q.compatible_of_clock sQ _ _ h hm hs subset_union_right hOQ
  exact ambientRelated_trans (P.ambientRelated_heights hP sP u h hu hc hPu hPh)
    (ambientRelated_trans (H.ambientRelated P.continuous Q.continuous h hm)
      (ambientRelated_symm (Q.ambientRelated_heights hQ sQ v h hv hc hQv hQh)))

end
end KnotRemanence
