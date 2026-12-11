module

public import KnotRemanence.AxialStability
public import KnotRemanence.CandidateSegments

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

structure AxialCandidateMotion (T E A : Type*) [TopologicalSpace T] where
  axis : Point3
  chart : Fin 3
  chart_ne : axis chart ≠ 0
  start : E → T → Point3
  finish : E → T → Point3
  continuous_start : ∀ e, Continuous (start e)
  continuous_finish : ∀ e, Continuous (finish e)
  left : A → E
  right : A → E
  rank : E ↪ ℕ

variable {T E A : Type*} [TopologicalSpace T] (S : AxialCandidateMotion T E A)

def AxialCandidateMotion.det (a : A) (t : T) : ℝ :=
  AxialCross.determinant S.axis (S.start (S.left a) t) (S.finish (S.left a) t)
    (S.start (S.right a) t) (S.finish (S.right a) t)

def AxialCandidateMotion.height (a : A) (t : T) : ℝ :=
  AxialCross.height S.axis (S.start (S.left a) t) (S.finish (S.left a) t)
    (S.start (S.right a) t) (S.finish (S.right a) t)

def AxialCandidateMotion.edge (a : A × Bool) : E := if a.2 then S.right a.1 else S.left a.1

def AxialCandidateMotion.position (a : A × Bool) (t : T) : ℝ :=
  (if a.2 then AxialCross.second else AxialCross.first) S.axis
    (S.start (S.left a.1) t) (S.finish (S.left a.1) t)
    (S.start (S.right a.1) t) (S.finish (S.right a.1) t)

def AxialCandidateMotion.Interior (a : A) (t : T) : Prop :=
  S.position (a,false) t ∈ Ioo 0 1 ∧ S.position (a,true) t ∈ Ioo 0 1

def AxialCandidateMotion.GeometricCrossing (a : A) (t : T) : Prop :=
  ∃ s ∈ Ioo (0 : ℝ) 1, ∃ u ∈ Ioo (0 : ℝ) 1,
    axialProject S.axis S.chart (edgePoint (S.start (S.left a) t) (S.finish (S.left a) t) s) =
      axialProject S.axis S.chart (edgePoint (S.start (S.right a) t) (S.finish (S.right a) t) u)

def AxialCandidateMotion.DisjointAt (a : A) (t : T) : Prop :=
  SegmentsProjectDisjoint (axialProject S.axis S.chart)
    (S.start (S.left a) t) (S.finish (S.left a) t)
    (S.start (S.right a) t) (S.finish (S.right a) t)

def AxialCandidateMotion.Before (a b : A × Bool) (t : T) : Prop :=
  S.rank (S.edge a) < S.rank (S.edge b) ∨
    (S.edge a = S.edge b ∧ S.position a t < S.position b t)

theorem AxialCandidateMotion.continuous_det (a : A) : Continuous (S.det a) :=
  AxialCross.continuous_determinant S.axis (S.continuous_start _) (S.continuous_finish _)
    (S.continuous_start _) (S.continuous_finish _)

theorem AxialCandidateMotion.continuousAt_height (a : A) {τ : T} (h : S.det a τ ≠ 0) :
    ContinuousAt (S.height a) τ :=
  AxialCross.continuousAt_height S.axis (S.continuous_start _) (S.continuous_finish _)
    (S.continuous_start _) (S.continuous_finish _) h

theorem AxialCandidateMotion.continuousAt_position (a : A × Bool) {τ : T} (h : S.det a.1 τ ≠ 0) :
    ContinuousAt (S.position a) τ := by
  obtain ⟨a,b⟩ := a
  cases b
  · exact AxialCross.continuousAt_first S.axis (S.continuous_start _) (S.continuous_finish _)
      (S.continuous_start _) (S.continuous_finish _) h
  · exact AxialCross.continuousAt_second S.axis (S.continuous_start _) (S.continuous_finish _)
      (S.continuous_start _) (S.continuous_finish _) h

theorem AxialCandidateMotion.geometricCrossing_iff (a : A) (t : T) (hδ : S.det a t ≠ 0) :
    S.GeometricCrossing a t ↔ S.Interior a t := by
  have h := AxialCross.projected_intersection_iff S.axis _ _ _ _ S.chart S.chart_ne hδ
  constructor
  · rintro ⟨s,hs,u,hu,he⟩
    obtain ⟨rfl,rfl⟩ := (h s u).mp he
    exact ⟨hs,hu⟩
  · rintro ⟨hs,hu⟩
    exact ⟨_,hs,_,hu,(h _ _).mpr ⟨rfl,rfl⟩⟩

theorem AxialCandidateMotion.not_geometricCrossing_of_disjoint {a : A} {t : T} (h : S.DisjointAt a t) :
    ¬ S.GeometricCrossing a t := by
  rintro ⟨s,hs,u,hu,he⟩
  exact h s ⟨hs.1.le,hs.2.le⟩ u ⟨hu.1.le,hu.2.le⟩ he

/-- At a regular center each potential crossing persists or stays absent
throughout one neighborhood, even for parallel disjoint candidates. -/
theorem AxialCandidateMotion.eventually_crossing_eq {τ : T} (a : A)
    (h : S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ)) :
    ∀ᶠ t in 𝓝 τ, S.GeometricCrossing a t ↔ S.GeometricCrossing a τ := by
  rcases h with h | ⟨hδ,hI⟩
  · have hv := eventually_segmentsProjectDisjoint (axialProject_continuous S.axis S.chart)
      (S.continuous_start (S.left a)) (S.continuous_finish (S.left a))
      (S.continuous_start (S.right a)) (S.continuous_finish (S.right a)) h
    filter_upwards [hv] with t ht
    exact iff_of_false (S.not_geometricCrossing_of_disjoint ht) (S.not_geometricCrossing_of_disjoint h)
  · have hs := (S.continuousAt_position (a,false) hδ) (isOpen_Ioo.mem_nhds hI.1)
    have ht := (S.continuousAt_position (a,true) hδ) (isOpen_Ioo.mem_nhds hI.2)
    have hne := (S.continuous_det a).continuousAt.eventually_ne hδ
    filter_upwards [hs,ht,hne] with t hs ht hne
    exact iff_of_true ((S.geometricCrossing_iff a t hne).mpr ⟨hs,ht⟩)
      ((S.geometricCrossing_iff a τ hδ).mpr hI)

theorem AxialCandidateMotion.eventually_before_eq {τ : T} (a b : A × Bool)
    (ha : S.det a.1 τ ≠ 0) (hb : S.det b.1 τ ≠ 0)
    (h : S.edge a = S.edge b → a ≠ b → S.position a τ ≠ S.position b τ) :
    ∀ᶠ t in 𝓝 τ, S.Before a b t ↔ S.Before a b τ := by
  by_cases hab : a = b
  · subst b
    exact Eventually.of_forall (by simp [Before])
  by_cases he : S.edge a = S.edge b
  · have hn : S.position b τ - S.position a τ ≠ 0 := sub_ne_zero.mpr (h he hab).symm
    have hlt := eventually_positive_bit
      ((S.continuousAt_position b hb).sub (S.continuousAt_position a ha)) hn
    filter_upwards [hlt] with t h
    unfold Before
    simpa only [he,lt_irrefl,false_or,true_and,Pi.sub_apply,sub_pos,decide_eq_decide] using h
  · exact Eventually.of_forall (fun t => by simp [Before,he])

/-- Every crossing present in a nearby slice remains transverse and has
both ends in the open edge intervals. -/
theorem AxialCandidateMotion.eventually_interiors [Finite A] {τ : T}
    (hpair : ∀ a, S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ)) :
    ∀ᶠ t in 𝓝 τ, ∀ a, S.GeometricCrossing a t → S.det a t ≠ 0 ∧ S.Interior a t := by
  apply eventually_all.mpr
  intro a
  obtain hd | ⟨hδ,hI⟩ := hpair a
  · exact (S.eventually_crossing_eq a (Or.inl hd)).mono (fun _ h hc =>
      (S.not_geometricCrossing_of_disjoint hd (h.mp hc)).elim)
  · filter_upwards [(S.continuous_det a).continuousAt.eventually_ne hδ] with t hn hc
    exact ⟨hn,(S.geometricCrossing_iff a t hn).mp hc⟩

/-- The order comparison on a single branch stays strict at distinct
crossings in all nearby slices. -/
theorem AxialCandidateMotion.eventually_endpoints_separate [Finite A] {τ : T}
    (hpair : ∀ a, S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ))
    (horder : ∀ a b : A × Bool, S.GeometricCrossing a.1 τ → S.GeometricCrossing b.1 τ →
      S.edge a = S.edge b → a ≠ b → S.position a τ ≠ S.position b τ) :
    ∀ᶠ t in 𝓝 τ, ∀ a b : A × Bool, S.GeometricCrossing a.1 t → S.GeometricCrossing b.1 t →
      S.edge a = S.edge b → a ≠ b → S.position a t ≠ S.position b t := by
  have hp := eventually_all.mpr (fun a => S.eventually_crossing_eq a (hpair a))
  have Hd (a : A) (ha : S.GeometricCrossing a τ) : S.det a τ ≠ 0 :=
    (hpair a).resolve_left (fun h => S.not_geometricCrossing_of_disjoint h ha) |>.1
  have he : ∀ᶠ t in 𝓝 τ, ∀ ab : (A × Bool) × (A × Bool),
      S.GeometricCrossing ab.1.1 τ → S.GeometricCrossing ab.2.1 τ →
      S.edge ab.1 = S.edge ab.2 → ab.1 ≠ ab.2 → S.position ab.1 t ≠ S.position ab.2 t := by
    apply eventually_all.mpr
    rintro ⟨a,b⟩
    by_cases h : S.GeometricCrossing a.1 τ ∧ S.GeometricCrossing b.1 τ ∧
        S.edge a = S.edge b ∧ a ≠ b
    · have hd := sub_ne_zero.mpr (horder a b h.1 h.2.1 h.2.2.1 h.2.2.2)
      have hc := (S.continuousAt_position a (Hd _ h.1)).sub (S.continuousAt_position b (Hd _ h.2.1))
      exact (hc.eventually_ne hd).mono (fun _ h _ _ _ _ => sub_ne_zero.mp h)
    · exact Eventually.of_forall (fun _ h₁ h₂ h₃ h₄ => (h ⟨h₁,h₂,h₃,h₄⟩).elim)
  filter_upwards [hp,he] with t ht he
  exact fun a b ha hb => he (a,b) ((ht a.1).mp ha) ((ht b.1).mp hb)

/-- Uniformly in all nearby slices there is an initial subarc of each
candidate edge before every crossing endpoint. This permits a cut inside
a protected first edge while keeping the endpoint order from rank zero. -/
theorem AxialCandidateMotion.exists_common_crossing_free_initial_arcs [Fintype A] {τ : T}
    (hpair : ∀ a, S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ t in 𝓝 τ,
      ∀ a, S.GeometricCrossing a.1 t → ε < S.position a t := by
  classical
  let v (a : A × Bool) := if S.GeometricCrossing a.1 τ then S.position a τ else 1
  let H := insert 1 (Finset.univ.image v)
  have hH : H.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let m := H.min' hH
  have hI (a : A) (ha : S.GeometricCrossing a τ) :
      S.det a τ ≠ 0 ∧ S.Interior a τ :=
    (hpair a).resolve_left (fun h => S.not_geometricCrossing_of_disjoint h ha)
  have hv (a : A × Bool) (ha : S.GeometricCrossing a.1 τ) :
      S.position a τ ∈ Ioo 0 1 := by
    obtain ⟨a,b⟩ := a
    cases b
    · exact (hI a ha).2.1
    · exact (hI a ha).2.2
  have hm : 0 < m := by
    have hm' := Finset.min'_mem H hH
    rcases Finset.mem_insert.mp hm' with h | h
    · change m = 1 at h
      rw [h]
      norm_num
    · obtain ⟨a,_,he⟩ := Finset.mem_image.mp h
      change v a = m at he
      rw [← he]
      by_cases ha : S.GeometricCrossing a.1 τ
      · simpa [v,ha] using (hv a ha).1
      · simp [v,ha]
  have hm1 : m ≤ 1 := Finset.min'_le H 1 (Finset.mem_insert_self _ _)
  refine ⟨m/2,by linarith,by linarith,?_⟩
  apply eventually_all.mpr
  intro a
  by_cases ha : S.GeometricCrossing a.1 τ
  · have hmem : S.position a τ ∈ H := by
      have he := Finset.mem_image_of_mem v (Finset.mem_univ a)
      have he' : v a ∈ H := Finset.mem_insert_of_mem he
      simpa [v,ha] using he'
    have hmin : m ≤ S.position a τ := Finset.min'_le H _ hmem
    have hlt : m/2 < S.position a τ := by linarith
    have hh : ∀ᶠ t in 𝓝 τ, m/2 < S.position a t :=
      (S.continuousAt_position a (hI _ ha).1) (Ioi_mem_nhds hlt)
    exact hh.mono (fun _ h _ => h)
  · exact (S.eventually_crossing_eq a.1 (hpair a.1)).mono
      (fun _ h hc => (ha (h.mp hc)).elim)

/-- A fixed template uses crossing presence and endpoint order at the
wall. Signs and overpasses are measured on the specified resolution side. -/
def AxialCandidateMotion.template (τ t : T) : DiagramData A := by
  classical
  exact {
    present := fun a => decide (S.GeometricCrossing a τ)
    sign := fun a => decide (S.GeometricCrossing a τ ∧ 0 < S.height a t * S.det a t)
    direction := fun a => decide (S.GeometricCrossing a τ ∧ 0 < S.height a t)
    before := fun a b => decide (S.Before a b τ) }

def AxialCandidateMotion.Represents {r : ℕ} (pool : CandidatePool r E A) (t : T) (x : Cube r)
    (D : DiagramData A) : Prop :=
  (∀ a, D.present a = true ↔ S.GeometricCrossing a t ∧ pool.active a x = true) ∧
  (∀ a b, D.present a = true → D.present b = true → ∀ e f,
    D.before (a,e) (b,f) = true ↔ S.Before (a,e) (b,f) t) ∧
  (∀ a, D.present a = true → D.sign a = decide (0 < S.height a t * S.det a t)) ∧
  (∀ a, D.present a = true → D.direction a = decide (0 < S.height a t))

theorem AxialCandidateMotion.eventually_template_represents [Finite A] {r : ℕ}
    (pool : CandidatePool r E A) {τ : T}
    (hpair : ∀ a, S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ))
    (horder : ∀ a b : A × Bool, S.GeometricCrossing a.1 τ → S.GeometricCrossing b.1 τ →
      S.edge a = S.edge b → a ≠ b → S.position a τ ≠ S.position b τ) :
    ∀ᶠ t in 𝓝 τ, ∀ x, S.Represents pool t x ((candidateFamily pool (S.template τ t)).diagram x) := by
  have hp := eventually_all.mpr (fun a => S.eventually_crossing_eq a (hpair a))
  have hd (a : A) (h : S.GeometricCrossing a τ) : S.det a τ ≠ 0 :=
    (hpair a).resolve_left (fun h' => S.not_geometricCrossing_of_disjoint h' h) |>.1
  have ho : ∀ᶠ t in 𝓝 τ, ∀ p : (A × Bool) × (A × Bool),
      S.GeometricCrossing p.1.1 τ → S.GeometricCrossing p.2.1 τ →
      (S.Before p.1 p.2 t ↔ S.Before p.1 p.2 τ) := by
    apply eventually_all.mpr
    intro ⟨a,b⟩
    by_cases ha : S.GeometricCrossing a.1 τ
    · by_cases hb : S.GeometricCrossing b.1 τ
      · exact (S.eventually_before_eq a b (hd _ ha) (hd _ hb) (horder a b ha hb)).mono
          (fun _ h _ _ => h)
      · exact Eventually.of_forall (fun _ _ h => (hb h).elim)
    · exact Eventually.of_forall (fun _ h => (ha h).elim)
  filter_upwards [hp,ho] with t hp ho
  intro x
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    simp only [candidateFamily,template,Bool.and_eq_true,decide_eq_true_eq,hp a]
  · intro a b ha hb e f
    simp only [candidateFamily,template,Bool.and_eq_true,decide_eq_true_eq] at ha hb ⊢
    exact (ho ((a,e),(b,f)) ha.1 hb.1).symm
  · intro a ha
    simp only [candidateFamily,template,Bool.and_eq_true,decide_eq_true_eq] at ha
    simp [candidateFamily,template,ha.1]
  · intro a ha
    simp only [candidateFamily,template,Bool.and_eq_true,decide_eq_true_eq] at ha
    simp [candidateFamily,template,ha.1]

/-- Every nearby resolution uses the same present crossings and endpoint
order. For an unmarked crossing, the height and determinant both retain
their signs. Absent candidates have identically false signs and directions. -/
theorem AxialCandidateMotion.eventually_compatible_templates [Finite A] {τ : T} (marked : A)
    (hpair : ∀ a, S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ))
    (hheight : ∀ a, a ≠ marked → S.GeometricCrossing a τ → S.height a τ ≠ 0) :
    ∀ᶠ t in 𝓝 τ, ∀ a, a ≠ marked →
      (S.template τ t).sign a = (S.template τ τ).sign a ∧
      (S.template τ t).direction a = (S.template τ τ).direction a := by
  apply eventually_all.mpr
  intro a
  by_cases h : a = marked
  · exact Eventually.of_forall (fun _ h' => (h' h).elim)
  by_cases hp : S.GeometricCrossing a τ
  · have hd := (hpair a).resolve_left (fun ha => S.not_geometricCrossing_of_disjoint ha hp) |>.1
    have hh := hheight a h hp
    have hdir := eventually_positive_bit (S.continuousAt_height a hd) hh
    have hs := eventually_positive_bit ((S.continuousAt_height a hd).mul
      (S.continuous_det a).continuousAt) (mul_ne_zero hh hd)
    filter_upwards [hs,hdir] with t hs hdir _
    exact ⟨by simpa [template,hp,decide_eq_decide] using hs,
      by simpa [template,hp,decide_eq_decide] using hdir⟩
  · exact Eventually.of_forall (fun t _ => by simp [template,hp])

/-- The common data of the two templates give the entire diagram-crossing
structure. The representation statement holds for every deletion choice
simultaneously. -/
theorem AxialCandidateMotion.exists_compatible_deletion_diagrams [DecidableEq A] [Finite A] {r : ℕ}
    (pool : CandidatePool r E A) {τ : T} (marked : A)
    (hl : pool.control (pool.left marked) = none)
    (hr : pool.control (pool.right marked) = none)
    (hpair : ∀ a, S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ))
    (horder : ∀ a b : A × Bool, S.GeometricCrossing a.1 τ → S.GeometricCrossing b.1 τ →
      S.edge a = S.edge b → a ≠ b → S.position a τ ≠ S.position b τ)
    (hheight : ∀ a, a ≠ marked → S.GeometricCrossing a τ → S.height a τ ≠ 0) :
    ∃ U ∈ 𝓝 τ, ∀ t ∈ U, ∀ u ∈ U, ∃ C : DiagramCrossing r A, C.marked = marked ∧
      (∀ x, S.Represents pool t x (C.plus.diagram x)) ∧
      (∀ x, S.Represents pool u x (C.minus.diagram x)) := by
  let U := {t | (∀ x, S.Represents pool t x ((candidateFamily pool (S.template τ t)).diagram x)) ∧
    ∀ a, a ≠ marked → (S.template τ t).sign a = (S.template τ τ).sign a ∧
      (S.template τ t).direction a = (S.template τ τ).direction a}
  refine ⟨U,(S.eventually_template_represents pool hpair horder).and
    (S.eventually_compatible_templates marked hpair hheight),?_⟩
  intro t ht u hu
  refine ⟨candidateCrossing pool marked hl hr (S.template τ t) (S.template τ u)
    (fun _ => rfl) (fun a h => (ht.2 a h).1.trans (hu.2 a h).1.symm)
    (fun a h => (ht.2 a h).2.trans (hu.2 a h).2.symm) (fun _ _ _ _ => rfl),
    rfl,ht.1,hu.1⟩

end
end KnotRemanence
