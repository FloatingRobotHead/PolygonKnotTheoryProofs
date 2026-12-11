import SmoothLongOpening
namespace KnotRemanence.PolygonRounding
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable {P : CyclicPolygon I Point3} {N : Point3} {j : Fin 3} {a : I}

private theorem det_smul (m n : ℝ) (u v : Plane) :
    pullPlaneDet (m • u) (n • v) = (m*n)*pullPlaneDet u v := by
  unfold pullPlaneDet; change (m*u.1)*(n*v.2)-(m*u.2)*(n*v.1) = _; ring

/-- All the original signed and directed crossing information survives on the actual
smooth, straight-tailed long knot. The one-point ambient isotopy takes the cut point
to infinity and identifies every other point at the specified increasing clock. -/
structure SmoothOpening {J : Type*} (B : DiagramData J) (a : I) (c : ℝ) where
  f : ℝ → PullSpace
  smooth : ContDiff ℝ ∞ f
  regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0
  diagram : RealizesLongDiagram f B
  orientedClosure : ∃ H : AmbientIsotopy (OnePoint PullSpace),
    H.homeomorph 1 (P.periodicParam a c : OnePoint PullSpace) = OnePoint.infty ∧
    ∀ t : ℝ, H.homeomorph 1 (P.periodicParam a (c+smoothClock t) : OnePoint PullSpace) = (f t : OnePoint PullSpace)

theorem smooth_opening_of_cut {J : Type*} {B : DiagramData J}
    (D : PolygonLongCut P a N j) (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (simple : P.HasSimpleEdges) (rep : RealizesLongDiagram (D.arc.long D.coneBound) B) :
    Nonempty (SmoothOpening (P:=P) B a D.cut) := by
  classical
  obtain ⟨M⟩ := round_at_cut P N j g hj simple a D.cut D.cut_mem
  obtain ⟨A,form,sm,reg,fib,germ⟩ := rounded_flat_cut D M hj
  obtain ⟨C,cone⟩ := A.exists_cone
  let f := opened A C
  let old := D.arc.long D.coneBound
  let e : ℝ ≃ ℝ := Equiv.ofBijective _ (toOld_bijective D.arc.radius_gt)
  have clock (t : ℝ) : longCutClock D.arc.radius (e t) = smoothClock t := clock_toOld D.arc.radius_gt t
  have lookup (s t : ℝ) : pullProjection (f s) = pullProjection (f t) ↔
      pullProjection (old (e s)) = pullProjection (old (e t)) := by
    dsimp only [old,FlatCutCurve.long,f,opened]
    rw [clock,clock,cutInversion_same_projected_pairs C (cone _ (clock_mem s)) (cone _ (clock_mem t)),
      cutInversion_same_projected_pairs D.coneBound (D.cone _ (clock_mem s)) (D.cone _ (clock_mem t))]
    exact fib _ _
  obtain ⟨smoothF,regF,emb⟩ := opened_regular A cone sm reg
  obtain ⟨_,_,τ,τinj,before,pair,sign,complete⟩ := rep
  let σ := e.symm ∘ τ
  have eval (b) : e (σ b) = τ b := e.apply_symm_apply _
  have matchVisit (b : {x : J // B.present x = true}) (o : Bool) :
      ∃ t ∈ P.projectedVisitSet a N, smoothClock (σ (b,o)) = t-D.cut := by
    have ne := τinj.ne (show (b,false) ≠ (b,true) by simp)
    obtain ⟨s,t,hs,ht,es,et⟩ := D.long_collision_visits hj g ne (pair b)
    cases o
    · refine ⟨s,hs,?_⟩
      rw [← clock,eval,← es]; exact longCutParameters_clock _ _
    · refine ⟨t,ht,?_⟩
      rw [← clock,eval,← et]; exact longCutParameters_clock _ _
  have localMatch (b : {x : J // B.present x = true}) (o : Bool) :
      f =ᶠ[𝓝 (σ (b,o))] old ∘ e ∧ ∃ v > 0, HasDerivAt e v (σ (b,o)) := by
    obtain ⟨t,ht,atVisit⟩ := matchVisit b o
    constructor
    · have near := germ t ht
      rw [← atVisit] at near
      filter_upwards [smoothClock_smooth.continuous.continuousAt.eventually near] with x hx
      change cutInversion C _ = cutInversion D.coneBound (D.arc.curve (longCutClock _ (e x)))
      rw [clock,cutInversion,cutInversion,cutDenominator_eq_plane C (cone _ (clock_mem x)),
        cutDenominator_eq_plane D.coneBound (D.cone _ (clock_mem x)),hx]
    · exact toOld_positive_germ D.arc.radius_gt (atVisit ▸ D.visits t ht)
  have diagram : RealizesLongDiagram f B := by
    refine ⟨emb,⟨_,opened_tail A C⟩,σ,e.symm.injective.comp τinj,?_,?_,?_,?_⟩
    · intro u v
      exact (before u v).trans (by
        rw [← eval u,← eval v]; exact (toOld_strict D.arc.radius_gt).lt_iff_lt)
    · intro b; apply (lookup _ _).mpr
      simpa only [eval] using pair b
    · intro b
      obtain ⟨u,v,du,dv,tr,dir,sg⟩ := sign b
      obtain ⟨lf,α,hα,dα⟩ := localMatch b false
      obtain ⟨lt,β,hβ,dβ⟩ := localMatch b true
      have ef : f (σ (b,false)) = old (τ (b,false)) := by simpa [Function.comp_def,eval] using lf.self_of_nhds
      have et : f (σ (b,true)) = old (τ (b,true)) := by simpa [Function.comp_def,eval] using lt.self_of_nhds
      have hd : 0 < α*β := mul_pos hα hβ
      rw [← eval (b,false)] at du
      rw [← eval (b,true)] at dv
      refine ⟨α • u,β • v,(du.scomp _ dα).congr_of_eventuallyEq (lf.fun_comp pullProjection),
        (dv.scomp _ dβ).congr_of_eventuallyEq (lt.fun_comp pullProjection),?_,?_,?_⟩
      · rw [det_smul]; exact mul_ne_zero hd.ne' tr
      · rwa [ef,et]
      · rw [ef,et,det_smul,mul_left_comm _ (α*β)]
        simpa only [mul_pos_iff_of_pos_left hd] using sg
    · intro s t ne eq
      obtain ⟨b,o,bs,bt⟩ := complete _ _ (e.injective.ne ne) ((lookup _ _).mp eq)
      exact ⟨b,o,e.injective (bs.trans (eval _).symm),e.injective (bt.trans (eval _).symm)⟩
  let F := (M.motion.trans D.frame).trans (cutTranslation (-(D.frame.homeomorph 1 (M.f D.cut))))
  have moved (s : ℝ) : F.homeomorph 1 (P.periodicParam a (D.cut+s)) = A.curve s := by
    rw [form]
    change D.frame.homeomorph 1 (M.motion.homeomorph 1 _) + ((1:unitInterval):ℝ) • (-_) = _
    rw [M.endpoint]
    change D.frame.homeomorph 1 (M.f (D.cut+s)) + ((1:unitInterval):ℝ) • (-(D.frame.homeomorph 1 (M.f D.cut))) = _
    rw [show ((1:unitInterval):ℝ) = 1 from rfl,one_smul]; rfl
  refine ⟨⟨f,smoothF,regF,diagram,F.onePoint.trans (cutAmbientIsotopy C),?_,?_⟩⟩
  · change (cutAmbientIsotopy C).homeomorph 1 ((F.homeomorph 1 (P.periodicParam a D.cut) : PullSpace) : OnePoint PullSpace) = _
    have zero : F.homeomorph 1 (P.periodicParam a D.cut) = 0 := by simpa using (moved 0).trans A.at_zero
    rw [zero]; exact cutAmbient_origin _
  · intro t
    change (cutAmbientIsotopy C).homeomorph 1 ((F.homeomorph 1 _ : PullSpace) : OnePoint PullSpace) = _
    rw [moved]
    exact cutAmbient_finite _ (A.nonzero (clock_mem t))

theorem smooth_deletion_diagram {n r : ℕ} (D : IndependentDeletion (Fin n) r)
    (hn : 5 ≤ n) (hrot : D.next = finRotate n) (p : ℝ → Fin n → Point3)
    (hp : ∀ i, Continuous (fun t => p t i)) (N : Point3) (j : Fin 3) (hj : N j ≠ 0) (t : ℝ)
    (hgp : VertexGeneralPosition (p t)) (hreg : D.RegularGaussSlice p hp N j hj t)
    (x : Cube r) (B : DiagramData (DeletionGaussLabel D))
    (hrep : (D.gaussMotion p hp N j hj).Represents D.gaussPool t x B) :
    let Q := (numberedPolygon (show 3 ≤ n by omega) (p t)).delete D hrot (by simpa using hn) x
    ∃ (a : D.Retained x) (cut : PolygonLongCut Q a N j), Nonempty (SmoothOpening (P:=Q) B a cut.cut) := by
  intro Q
  obtain ⟨a,Dc,rep⟩ := hreg.realizes_long_diagram D hn hrot p hp N j hj t hgp x B hrep
  exact ⟨a,Dc,smooth_opening_of_cut Dc (hreg.deletion_projection D hn hrot p hp N j hj t x) hj
    ((numberedPolygon (show 3 ≤ n by omega) (p t)).delete_simple_edges hgp D hrot (by simpa using hn) x) rep⟩

#print axioms smooth_deletion_diagram
#print axioms smooth_opening_of_cut
#print axioms smoothClock_speed
#print axioms smoothClock_range
end
end KnotRemanence.PolygonRounding
