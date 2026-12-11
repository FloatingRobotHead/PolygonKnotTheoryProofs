module

public import KnotRemanence.AxialLongFrameGeometry
public import KnotRemanence.PolygonProjectionVisits

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]

def CyclicPolygon.axialParam (P : CyclicPolygon I Point3) (a : I) (N : Point3) (j : Fin 3) :
    ℝ → PullSpace := fun t => axialLongLinear N j (P.periodicParam a t)

def CyclicPolygon.axialVelocity (P : CyclicPolygon I Point3) (a : I) (N : Point3) (j : Fin 3) :
    PullSpace := axialLongLinear N j ((Fintype.card I : ℝ) • (P.point (P.next a)-P.point a))

theorem CyclicPolygon.axialVelocity_projected_ne (P : CyclicPolygon I Point3) (a : I)
    {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) :
    pullComplex (P.axialVelocity a N j) ≠ 0 := by
  intro h
  have h₀ := congrArg Complex.re h
  have h₁ := congrArg Complex.im h
  simp only [pullComplex,axialVelocity,map_smul,map_sub,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Complex.zero_re,Complex.zero_im] at h₀ h₁
  have he : pullProjection (axialLongLinear N j (P.point (P.next a))) =
      pullProjection (axialLongLinear N j (P.point a)) :=
    Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left P.card_pos_real.ne'))
      (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left P.card_pos_real.ne'))
  have he' := (axialLongLinear_same_fibers hj _ _).mp he
  have h10 : (1:ℝ) = 0 := P.projected_edge_injective j g a
    (by simpa only [edgePoint_one,edgePoint_zero] using he')
  exact one_ne_zero h10

theorem CyclicPolygon.axialParam_initial (P : CyclicPolygon I Point3) (a : I)
    (N : Point3) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) (Fintype.card I : ℝ)⁻¹) :
    P.axialParam a N j t = P.axialParam a N j 0 + t • P.axialVelocity a N j := by
  unfold axialParam axialVelocity
  rw [P.periodicParam_initial a ht,P.periodicParam_zero,map_add,map_smul]

/-- A generic projected embedded polygon supplies every geometric input
of the long-cut theorem, including a complete finite crossing-visit list.
The closure isotopy starts at the actual polygon trace in the original coordinates. -/
theorem CyclicPolygon.axial_long_cut (P : CyclicPolygon I Point3) (a : I)
    (hp : P.HasSimpleEdges) {N : Point3} (j : Fin 3) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0) :
    ∃ (hv : pullComplex (P.axialVelocity a N j) ≠ 0)
      (c C : ℝ) (A : FlatCutCurve) (H : AmbientIsotopy (OnePoint PullSpace)),
      c ∈ Ioo 0 (Fintype.card I : ℝ)⁻¹ ∧
      (∀ t, A.curve t =
        (cutFrame (P.axialParam a N j 0) (P.axialVelocity a N j) hv).homeomorph 1
          (P.axialParam a N j (c+t)) -
        (cutFrame (P.axialParam a N j 0) (P.axialVelocity a N j) hv).homeomorph 1
          (P.axialParam a N j c)) ∧
      (∀ t ∈ P.projectedVisitSet a N, t-c ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2 * cutPlaneSquare (A.curve t)) ∧
      IsEmbedding (A.long C) ∧ (∀ t ≤ -A.radius, A.long C t = pullPoint t 0 0) ∧
      (∀ t ≥ A.radius, A.long C t = pullPoint t 0 0) ∧
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' P.trace =
        insert OnePoint.infty (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  let F := axialLongFrame N j
  let p := P.axialParam a N j
  let v := P.axialVelocity a N j
  have he (t : ℝ) : p t = F.homeomorph 1 (P.periodicParam a t) :=
    (axialLongFrame_linear hj _).symm
  have hcont : Continuous p := ((F.homeomorph 1).continuous.comp
    (P.periodicParam_continuous a)).congr (fun t => (he t).symm)
  have hper : Function.Periodic p 1 := fun t =>
    congrArg (axialLongLinear N j) (P.periodicParam_periodic a t)
  have hi : InjOn p (Ico (0:ℝ) 1) := by
    intro s hs t ht h
    rw [he,he] at h
    exact P.periodicParam_injOn a hp hs ht ((F.homeomorph 1).injective h)
  have hv := P.axialVelocity_projected_ne a j g hj
  have hn : (Fintype.card I : ℝ)⁻¹ ≤ 1 := by
    apply (inv_le_one₀ P.card_pos_real).mpr
    exact_mod_cast (show 1 ≤ Fintype.card I by have := P.at_least_three; omega)
  have hexact (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) (u : ℝ) (hu : u ∈ Ico (0:ℝ) 1)
      (hne : t ≠ u) (h : pullProjection (p t) = pullProjection (p u)) :
      t ∈ P.projectedVisitSet a N :=
    P.projectedVisitSet_complete a j g hj ht hu hne
      ((axialLongLinear_same_fibers hj _ _).mp h)
  obtain ⟨c,C,A,H,hc,hA,hm,hcone,hemb,hl,hr,hH⟩ := periodic_affine_diagram_long_cut
    p hcont hper hi (Fintype.card I : ℝ)⁻¹ (inv_pos.mpr P.card_pos_real) hn v hv
    (fun t ht => P.axialParam_initial a N j ht)
    (P.projectedVisitSet a N) (P.projectedVisitSet_interior a N) hexact
  refine ⟨hv,c,C,A,F.onePoint.trans H,hc,hA,hm,hcone,hemb,hl,hr,?_⟩
  change (fun x => H.homeomorph 1 (F.onePoint.homeomorph 1 x)) '' _ = _
  rw [← image_image (H.homeomorph 1) (F.onePoint.homeomorph 1)]
  have htrace : F.onePoint.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' P.trace =
      ((↑) : PullSpace → OnePoint PullSpace) '' (p '' Icc 0 1) := by
    rw [← P.periodicParam_trace a]
    simp only [image_image]
    apply image_congr
    intro t ht
    change (F.homeomorph 1 (P.periodicParam a t) : OnePoint PullSpace) = (p t : OnePoint PullSpace)
    rw [he]
  rw [htrace,hH]

/-- Every embedded deletion state inherits the same projection direction
and admits the concrete cut above. No crossing list or periodic curve is assumed. -/
theorem CyclicPolygon.delete_axial_long_cut {r : ℕ}
    (P : CyclicPolygon I Point3) (D : IndependentDeletion I r)
    (hnext : D.next = P.next) (hn : 5 ≤ Fintype.card I) (x : Cube r)
    (a : D.Retained x) (hp : (P.delete D hnext hn x).HasSimpleEdges)
    {N : Point3} (g : GaussAxis P.point N) (j : Fin 3) (hj : N j ≠ 0) :
    ∃ (A : FlatCutCurve) (C : ℝ) (H : AmbientIsotopy (OnePoint PullSpace)),
      IsEmbedding (A.long C) ∧ (∀ t ≤ -A.radius, A.long C t = pullPoint t 0 0) ∧
      (∀ t ≥ A.radius, A.long C t = pullPoint t 0 0) ∧
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (P.delete D hnext hn x).trace =
        insert OnePoint.infty (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  have g' : GaussAxis (P.delete D hnext hn x).point N :=
    g.restrict Subtype.val Subtype.val_injective
  obtain ⟨hv,c,C,A,H,hc,hA,hm,hcone,hemb,hl,hr,hH⟩ :=
    (P.delete D hnext hn x).axial_long_cut a hp j
      ((P.delete D hnext hn x).regularProjection_of_gaussAxis hp.1 g' j hj) hj
  exact ⟨A,C,H,hemb,hl,hr,hH⟩

end
end KnotRemanence
