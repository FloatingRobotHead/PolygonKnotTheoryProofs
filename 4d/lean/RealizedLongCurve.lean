import LocalCrossingFamily
namespace KnotRemanence.Oriented.Annular
open Set Topology Filter
open scoped ContDiff
noncomputable section

/-- Extract an unmarked geometric cube, including the order, heights, and
crossing signs in the original labelled diagram, from a smooth representative. -/
theorem unmarked_of_realization {A : Type*} [Fintype A] [DecidableEq A]
    (f : ℝ → PullSpace) (B : DiagramData A) (rep : RealizesLongDiagram f B)
    (smooth : ContDiff ℝ ∞ f) (regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0) :
    ∃ (C : LongCube 0) (e : Fin C.count ≃ {a : A // B.present a = true}),
      C.spatial (zeroCube 0) = f ∧ C.p = pullProjection ∘ f ∧
      (∀ i j u v, B.before ((e i).val,u) ((e j).val,v) = true ↔ C.visit (i,u) < C.visit (j,v)) ∧
      (∀ i, C.bg i = B.direction (e i).val) ∧
      ∀ i, B.sign (e i).val = decide (0 <
        (f (C.visit (i,false)) 2-f (C.visit (i,true)) 2) *
        pullPlaneDet (deriv C.p (C.visit (i,false))) (deriv C.p (C.visit (i,true)))) := by
  classical
  obtain ⟨embed,⟨r,tail⟩,τ,distinct,before,paired,signs,complete⟩ := rep
  let L := {a : A // B.present a = true}
  let e := (Fintype.equivFin L).symm
  let E := Equiv.prodCongr e (Equiv.refl Bool)
  let p := pullProjection ∘ f
  have det (a : L) :
      pullPlaneDet (deriv p (τ (a,false))) (deriv p (τ (a,true))) ≠ 0 ∧
      B.direction a.val = decide (0 < f (τ (a,false)) 2 - f (τ (a,true)) 2) ∧
      B.sign a.val = decide (0 < (f (τ (a,false)) 2 - f (τ (a,true)) 2) *
        pullPlaneDet (deriv p (τ (a,false))) (deriv p (τ (a,true)))) := by
    obtain ⟨u,v,hu,hv,tr,over,sgn⟩ := signs a
    have h1 : deriv p (τ (a,false)) = u := hu.deriv
    have h2 : deriv p (τ (a,true)) = v := hv.deriv
    rw [h1,h2]
    exact ⟨tr,over,sgn⟩
  let C : LongCube 0 := {
    count := Fintype.card L, p := p
    smooth := ((contDiff_pi.mp smooth) 0).prodMk ((contDiff_pi.mp smooth) 1)
    regular := regular, visit := τ ∘ E, distinct := distinct.comp E.injective
    paired := fun j => paired (e j)
    transverse := fun j => (det (e j)).1
    complete := by
      intro s t ne eq
      obtain ⟨a,b,ha,hb⟩ := complete s t ne eq
      exact ⟨e.symm a,b,by simpa [E] using ha,by simpa [E] using hb⟩
    mark := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
    height := fun _ t => f t 2, hsmooth := fun _ => (contDiff_pi.mp smooth) 2
    switched := fun _ i => Fin.elim0 i
    bg := fun j => B.direction (e j).val
    fixed := by
      intro _ j _
      let a := e j
      have pne := distinct.ne (show (a,false) ≠ (a,true) by simp)
      have fne := embed.injective.ne pne
      have heights : f (τ (a,false)) 2 ≠ f (τ (a,true)) 2 := by
        intro he
        apply fne
        have hp := paired a
        rw [← pullPoint_of_pullProjection (f (τ (a,false))), ← pullPoint_of_pullProjection (f (τ (a,true)))]
        rw [hp,he]
      change if B.direction a.val then f (τ (a,true)) 2 < f (τ (a,false)) 2
        else f (τ (a,false)) 2 < f (τ (a,true)) 2
      rw [(det a).2.1]
      split <;> rename_i h
      · exact sub_pos.mp (of_decide_eq_true h)
      · have hz := not_lt.mp (fun pos => h (decide_eq_true pos))
        exact lt_of_le_of_ne (sub_nonpos.mp hz) heights
    tails := ⟨r,fun t h => by simp [p,Function.comp_def,tail t h,pullProjection,pullPoint]⟩
  }
  exact ⟨C,e,funext (fun t => pullPoint_of_pullProjection (f t)),rfl,
    fun i j u v => before (e i,u) (e j,v),fun _ => rfl,fun i => (det (e i)).2.2⟩

/-- Starting with the actual curve and any marked crossing labels, make every
resolution in arbitrarily small parameter neighborhoods. One corner is the
original spatial curve. At each admissible common radius the closed invariant
kills the family in every order above its specified degree. -/
theorem finite_type_on_realized_switches {A G : Type*} [Fintype A] [DecidableEq A] [AddCommGroup G]
    {d : ℕ} (v : Curve → G) (hv : HasOrder (system d) v) (k : ℕ)
    (f : ℝ → PullSpace) (B : DiagramData A) (rep : RealizesLongDiagram f B)
    (smooth : ContDiff ℝ ∞ f) (regular : ∀ t, deriv (pullProjection ∘ f) t ≠ 0)
    (marks : Fin ((d+1)+k) ↪ {a : A // B.present a = true})
    (ε : Fin ((d+1)+k) → ℝ) (pos : ∀ i, 0 < ε i) :
    ∃ (D : LongCube ((d+1)+k)) (labels : Fin D.count ≃ {a : A // B.present a = true}),
      D.p = pullProjection ∘ f ∧ (∀ i, labels (D.mark i) = marks i) ∧
      (∀ i j u w, B.before ((labels i).val,u) ((labels j).val,w) = true ↔
        D.visit (i,u) < D.visit (j,w)) ∧
      D.spatial (fun i => B.direction (marks i).val) = f ∧
      (∀ b b' t, (∀ i, dist t (D.visit (D.mark i,false)) < ε i → b i = b' i) →
        D.height b t = D.height b' t) ∧ (∃ R, D.Fits R) ∧
      ∀ R, D.Fits R → altSum _ (fun b => v (LongCube.closeCurve R (D.spatial b))) = 0 := by
  obtain ⟨C,e,original,plane,order,background,_⟩ := unmarked_of_realization f B rep smooth regular
  let M := marks.trans e.symm.toEmbedding
  let U := fun i => Metric.ball (C.visit (M i,false)) (ε i)
  obtain ⟨D,g,shadow,vis,marked,corner,locality⟩ :=
    C.local_resolutions M U (fun i => Metric.ball_mem_nhds _ (pos i))
  let labels := g.symm.trans e
  have aligned (i) : labels (D.mark i) = marks i := by
    rw [← marked i]
    simp [labels,M]
  refine ⟨D,labels,shadow.trans plane,aligned,?_,?_,?_,D.exists_fits,fun _ h => long_cutoff v hv k D h⟩
  · intro i j u w
    obtain ⟨i,rfl⟩ := g.surjective i
    obtain ⟨j,rfl⟩ := g.surjective j
    simpa [labels,vis] using order i j u w
  · have agree : (fun i => B.direction (marks i).val) = (fun i => C.bg (M i)) := by
      funext i; rw [background]; simp [M]
    rw [agree,corner,original]
  · intro b b' t agree
    apply locality b b' t
    intro i hi
    apply agree
    rw [← marked i,vis]
    exact hi

#print axioms finite_type_on_realized_switches
#print axioms unmarked_of_realization
end
end KnotRemanence.Oriented.Annular
