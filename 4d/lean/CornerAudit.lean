import IntrinsicEndpoint

namespace KnotRemanence.Oriented.CornerAudit
open Set Filter Topology
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Retain the constructed vertex general position, including affine independence of
every triple, along the single nested sequence. -/
def GeneralPositionPadding {G : Type*} (d : ℕ) (v : Curve → G) (γ : ℝ → Point3) : Prop :=
  ∃ (n : ℕ) (hn : 3≤n), n≤4*d ∧ ∃ seq : (k : ℕ) → Placed γ (n+k),
    (∀ k, range (seq k).times ⊆ range (seq (k+1)).times) ∧
    (∀ k, SameOrientedType (polygon hn (γ ∘ (seq 0).times))
      (polygon (by omega) (γ ∘ (seq k).times))) ∧
    v (polygon hn (γ ∘ (seq 0).times)) ≠ v unknot

private theorem strong_nonplanar_of_formula {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G)
    (formula : FiniteTypeFormula d v) (hd : 1 ≤ d) (hv : Invariant v) (ft : HasOrder (system d) v)
    (γ : ℝ → Point3) (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1))
    (ha : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (reg : ∀ t, sourceVelocity γ t ≠ 0)
    (hp : ¬ Coplanar ℝ (range γ)) (distinguishes : v (closedSource 1 0 γ) ≠ v unknot) :
    GeneralPositionPadding d v γ := by
  classical
  let K := closedSource 1 0 γ
  let centered := fun J : Curve => v J - v unknot
  let f := extended centered
  have ci : Invariant centered := fun A B he h => congrArg (fun z => z-v unknot) (hv A B he h)
  have inv {A B : Curve} (h : SameOrientedType A B) : f A = f B := extended_same centered ci h
  have der (t : ℝ) : HasDerivAt γ (sourceVelocity γ t) t :=
    hasDerivAt_pi.mpr fun i => (ha i t).differentiableAt.hasDerivAt
  have cont := continuous_iff_continuousAt.mpr (fun t => (der t).continuousAt)
  have emb : IsEmbedding K := (closedSource_isClosedEmbedding 1 0 γ cont.continuousOn
    (by simpa using (per 0).symm) (by simpa using inj)).isEmbedding
  obtain ⟨weight,fw⟩ := formula hd hv ft
  obtain ⟨m,hm,u,hu,hwall,hrel⟩ := generic_oriented_approximation γ (sourceVelocity γ) ha hp per inj der
    (continuous_pi (fun i => continuous_iff_continuousAt.mpr (fun t => (ha i t).deriv.continuousAt))) reg
  have initial : f K ≠ 0 := by simpa [f,K,extended,centered,emb,K] using sub_ne_zero.mpr distinguishes
  have detected : f (polygon (by omega) (γ ∘ u)) ≠ 0 := fun h => initial ((inv (same_of_ambient hrel)).trans h)
  obtain ⟨a,ao,aw,ag,_⟩ := exists_inscribed_triangle γ ha hp (show (0:ℝ)<1 by norm_num)
  let tri : Placed γ 3 := ⟨a,ao,aw,ag⟩
  have small : ∃ (n : ℕ) (hn : 3 ≤ n) (p : Placed γ n),
      n ≤ 4*d ∧ f (polygon hn (γ ∘ p.times)) ≠ 0 := by
    by_cases hz : f (polygon le_rfl (γ ∘ a)) = 0
    · obtain ⟨seq,_,_,rel⟩ := nested_padding midpoint_subdivision ha hp le_rfl tri
      have ends (n : ℕ) (hn : 5 ≤ n) : ∃ (h3 : 3 ≤ n) (w : Fin n → ℝ),
          w ∈ orderedParameterChamber n 0 1 ∧ w ∉ coplanarityWalls γ n ∧
          f (polygon h3 (γ ∘ w)) = 0 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ n)
        exact ⟨by omega,(seq j).times,(seq j).ordered,(seq j).offWall, (inv (rel j)).symm.trans hz⟩
      obtain ⟨n,hn,w,hb,ho,hw,gp,nonzero⟩ := ordered_4d_compression hd γ ha hp 0 1
        (inj.mono Ioo_subset_Ico_self) (fun t _ => reg t) f
        (fun _ _ h => inv (same_of_ambient h)) weight fw ends
        ⟨m,by omega,u,hu,hwall,vertexGeneralPosition_of_off_walls γ u hm hwall,detected⟩
      exact ⟨n,hn,⟨w,ho,hw,gp⟩,hb,nonzero⟩
    · exact ⟨3,le_rfl,tri,by omega,hz⟩
  obtain ⟨n,hn,p,hb,nonzero⟩ := small
  obtain ⟨seq,base,keep,rel⟩ := nested_padding midpoint_subdivision ha hp hn p
  refine ⟨n,hn,hb,seq,keep,?_,?_⟩
  · intro j
    simp only [base]
    exact rel j
  · simp only [base]
    intro eq
    apply nonzero
    by_cases he : IsEmbedding (polygon hn (γ ∘ p.times)) <;> simp [f,extended,centered,he,eq]

/-- Under the same intrinsic singular-knot hypotheses as the manuscript audit,
the witnesses can all be chosen with genuine non-collinear corners. -/
theorem genuine_corner_sequence {G : Type*} [AddCommGroup G] {d : ℕ} (degree : 1 ≤ d)
    (v : Curve → G) (inv : Invariant v) (finiteType : SpatialOrderAudit.PositiveImmersionOrder d v)
    (γ : ℝ → Point3) (per : Function.Periodic γ 1) (inj : InjOn γ (Ico 0 1))
    (ha : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (reg : ∀ t, sourceVelocity γ t ≠ 0)
    (distinguishes : v (closedSource 1 0 γ) ≠ v unknot) : GeneralPositionPadding d v γ := by
  have cont : Continuous γ := continuous_pi (fun i => continuous_iff_continuousAt.mpr
    (fun t => (ha i t).continuousAt))
  have emb := (closedSource_isClosedEmbedding 1 0 γ cont.continuousOn
    (by simpa using (per 0).symm) (by simpa using inj)).isEmbedding
  have hp : ¬ Coplanar ℝ (range γ) :=
    fun h => distinguishes (inv _ _ emb (Flat.planar_unknot γ per inj ha reg h))
  have order := SpatialOrderAudit.order_from_immersions inv (SpatialOrderAudit.independent_sign_conventions finiteType)
  exact strong_nonplanar_of_formula d v (fun hd hv ord => finiteType_to_oriented_polygon_weights hd v hv ord)
    degree inv order γ per inj ha reg hp distinguishes

#print axioms genuine_corner_sequence
end
end KnotRemanence.Oriented.CornerAudit
