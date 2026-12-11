module

public import KnotRemanence.DeletionLinearOrder
public import KnotRemanence.GaussAxisTripleGeometry
public import KnotRemanence.DeletionCrossing

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

variable {n r : ℕ}

def IndependentDeletion.candidateRank (D : IndependentDeletion (Fin n) r)
    (e : DeletionEdge (Fin n) r) : ℕ :=
  2*(D.edgeStart e).val + (deletionEdgeStep e-1)

theorem IndependentDeletion.candidateRank_injective (D : IndependentDeletion (Fin n) r) :
    Function.Injective D.candidateRank := by
  intro e f he
  change 2*(D.edgeStart e).val + (deletionEdgeStep e-1) =
    2*(D.edgeStart f).val + (deletionEdgeStep f-1) at he
  have h₁ := deletionEdgeStep_bounds e
  have h₂ := deletionEdgeStep_bounds f
  have h : D.edgeStart e = D.edgeStart f := Fin.ext (by omega)
  have hs : deletionEdgeStep e = deletionEdgeStep f := by omega
  cases e with
  | inl i =>
    cases f with
    | inl k => exact congrArg Sum.inl h
    | inr k => simp [deletionEdgeStep] at hs
  | inr i =>
    cases f with
    | inl k => simp [deletionEdgeStep] at hs
    | inr k => exact congrArg Sum.inr (D.chosen_injective (D.next.symm.injective h))

theorem IndependentDeletion.candidateRank_lt_of_start_lt (D : IndependentDeletion (Fin n) r)
    {e f : DeletionEdge (Fin n) r} (h : (D.edgeStart e).val < (D.edgeStart f).val) :
    D.candidateRank e < D.candidateRank f := by
  have he := deletionEdgeStep_bounds e
  have hf := deletionEdgeStep_bounds f
  unfold IndependentDeletion.candidateRank
  omega

def IndependentDeletion.pairVertices (D : IndependentDeletion (Fin n) r)
    (e f : DeletionEdge (Fin n) r) : Fin 4 → Fin n :=
  ![D.edgeStart e,D.edgeEnd e,D.edgeStart f,D.edgeEnd f]

/-- Candidate arrow labels represent unordered, nonincident pairs that
can actually occur in a deletion state. The smaller starting rank names
the first branch. -/
abbrev DeletionGaussLabel (D : IndependentDeletion (Fin n) r) :=
  {a : DeletionEdge (Fin n) r × DeletionEdge (Fin n) r //
    D.candidateRank a.1 < D.candidateRank a.2 ∧
      Function.Injective (D.pairVertices a.1 a.2) ∧
      ∃ x, D.edgeActive a.1 x = true ∧ D.edgeActive a.2 x = true}

def IndependentDeletion.gaussPool (D : IndependentDeletion (Fin n) r) :
    CandidatePool r (DeletionEdge (Fin n) r) (DeletionGaussLabel D) where
  control := D.edgeControl
  required := deletionEdgeRequired
  left a := a.val.1
  right a := a.val.2

def IndependentDeletion.gaussMotion (D : IndependentDeletion (Fin n) r)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) :
    AxialCandidateMotion ℝ (DeletionEdge (Fin n) r) (DeletionGaussLabel D) where
  axis := N
  chart := j
  chart_ne := hj
  start e t := p t (D.edgeStart e)
  finish e t := p t (D.edgeEnd e)
  continuous_start e := hp _
  continuous_finish e := hp _
  left a := a.val.1
  right a := a.val.2
  rank := ⟨D.candidateRank,D.candidateRank_injective⟩

theorem IndependentDeletion.gaussPair_regular (D : IndependentDeletion (Fin n) r)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (τ : ℝ) (hinj : Function.Injective (p τ))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (g : GaussAxis (p τ) N)
    (a : DeletionGaussLabel D) :
    let S := D.gaussMotion p hp N j hj
    S.DisjointAt a τ ∨ (S.det a τ ≠ 0 ∧ S.Interior a τ) :=
  g.pair_regular hinj j hj a.property.2.1

theorem IndependentDeletion.edge_sets_ne (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n) {e f : DeletionEdge (Fin n) r}
    (he : e ≠ f) :
    ({D.edgeStart e,D.edgeEnd e} : Set (Fin n)) ≠ {D.edgeStart f,D.edgeEnd f} := by
  intro h
  have ha : D.edgeStart e = D.edgeStart f ∨ D.edgeStart e = D.edgeEnd f := by
    change D.edgeStart e ∈ ({D.edgeStart f,D.edgeEnd f} : Set (Fin n))
    rw [← h]
    simp
  have hb : D.edgeEnd e = D.edgeStart f ∨ D.edgeEnd e = D.edgeEnd f := by
    change D.edgeEnd e ∈ ({D.edgeStart f,D.edgeEnd f} : Set (Fin n))
    rw [← h]
    simp
  obtain ha | ha := ha <;> obtain hb | hb := hb
  · exact D.edgeStart_ne_edgeEnd hn hnext e (ha.trans hb.symm)
  · exact he (D.edge_of_start_end_eq hn hnext ha hb)
  · exact D.edge_no_reverse hn hnext ha hb
  · exact D.edgeStart_ne_edgeEnd hn hnext e (ha.trans hb.symm)

theorem IndependentDeletion.ordered_crossing_label_injective (D : IndependentDeletion (Fin n) r)
    {a b : DeletionGaussLabel D} {e f : Bool}
    (h₁ : (if e then a.val.2 else a.val.1) = (if f then b.val.2 else b.val.1))
    (h₂ : (if e then a.val.1 else a.val.2) = (if f then b.val.1 else b.val.2)) :
    (a,e) = (b,f) := by
  have ha := a.property.1
  have hb := b.property.1
  cases e <;> cases f <;> simp only [Bool.false_eq_true,if_false,if_true] at h₁ h₂
  · exact congrArg (fun x : DeletionGaussLabel D => (x,false))
      (Subtype.ext (Prod.ext h₁ h₂))
  · rw [h₁,h₂] at ha
    exact (lt_asymm ha hb).elim
  · rw [h₁,h₂] at ha
    exact (lt_asymm ha hb).elim
  · exact congrArg (fun x : DeletionGaussLabel D => (x,true))
      (Subtype.ext (Prod.ext h₂ h₁))

theorem IndependentDeletion.gaussEndpoint_at_intersection (D : IndependentDeletion (Fin n) r)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) {τ : ℝ} {a : DeletionGaussLabel D}
    (h : (D.gaussMotion p hp N j hj).det a τ ≠ 0) (b : Bool) :
    let S := D.gaussMotion p hp N j hj
    let point := fun e => edgePoint (S.start (S.edge (a,e)) τ)
      (S.finish (S.edge (a,e)) τ) (S.position (a,e) τ)
    axialProject N j (point b) = axialProject N j (point (!b)) := by
  have hh := AxialCross.projected_intersection_iff N _ _ _ _ j hj h
  have h₀ := (hh _ _).mpr ⟨rfl,rfl⟩
  cases b
  · exact h₀
  · exact h₀.symm

theorem IndependentDeletion.gaussEndpoint_order_separates (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hnext : D.next = finRotate n)
    (p : ℝ → Fin n → Point3) (hp : ∀ i, Continuous (fun t => p t i))
    (τ : ℝ) (hinj : Function.Injective (p τ))
    (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (g : GaussAxis (p τ) N)
    (hwall : ∀ q r : Fin 4 → Fin n, Function.Injective q → Function.Injective r →
      edgePairVolume (p τ) q = 0 → edgePairVolume (p τ) r = 0 → range q = range r) :
    let S := D.gaussMotion p hp N j hj
    ∀ a b, S.GeometricCrossing a.1 τ → S.GeometricCrossing b.1 τ →
      S.edge a = S.edge b → a ≠ b → S.position a τ ≠ S.position b τ := by
  let S := D.gaussMotion p hp N j hj
  change ∀ a b : DeletionGaussLabel D × Bool, S.GeometricCrossing a.1 τ →
    S.GeometricCrossing b.1 τ → S.edge a = S.edge b → a ≠ b → S.position a τ ≠ S.position b τ
  rintro ⟨a,e⟩ ⟨b,f⟩ ha hb he hn' ht
  have hA := (D.gaussPair_regular p hp τ hinj N j hj g a).resolve_left
    (fun hd => S.not_geometricCrossing_of_disjoint hd ha)
  have hB := (D.gaussPair_regular p hp τ hinj N j hj g b).resolve_left
    (fun hd => S.not_geometricCrossing_of_disjoint hd hb)
  have hside (a : DeletionGaussLabel D) (e : Bool) : S.edge (a,e) ≠ S.edge (a,!e) := by
    have hne := (ne_of_lt a.property.1)
    cases e
    · exact fun h => hne (congrArg D.candidateRank h)
    · exact fun h => hne (congrArg D.candidateRank h.symm)
  have hlong : S.edge (a,!e) ≠ S.edge (b,!f) := by
    intro hc
    exact hn' (D.ordered_crossing_label_injective he (by
      cases e <;> cases f <;> exact hc))
  have hI (a : DeletionGaussLabel D) (H : S.Interior a τ) (b : Bool) :
      S.position (a,b) τ ∈ Ioo 0 1 := by cases b; exact H.1; exact H.2
  apply g.no_three_interior_edges j hj hwall
    (D.edgeStart_ne_edgeEnd hn hnext (S.edge (a,e)))
    (D.edgeStart_ne_edgeEnd hn hnext (S.edge (a,!e)))
    (D.edgeStart_ne_edgeEnd hn hnext (S.edge (b,!f)))
    (D.edge_sets_ne hn hnext (hside a e))
    (D.edge_sets_ne hn hnext (he.trans_ne (hside b f)))
    (D.edge_sets_ne hn hnext hlong)
    (hI a hA.2 e) (hI a hA.2 (!e)) (hI b hB.2 (!f))
    (D.gaussEndpoint_at_intersection p hp N j hj hA.1 e)
  change axialProject N j (edgePoint (S.start (S.edge (a,e)) τ)
    (S.finish (S.edge (a,e)) τ) (S.position (a,e) τ)) = _
  rw [he,ht]
  exact D.gaussEndpoint_at_intersection p hp N j hj hB.1 f

end
end KnotRemanence
