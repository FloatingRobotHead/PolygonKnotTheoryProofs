import SpatialOrderAudit
import DetectionEndpoints

namespace KnotRemanence.Oriented.SpatialOrderAudit
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- Scalar triple product in Euclidean three-space. -/
def triple (a b n : Point3) : ℝ :=
  (a 0*b 1-a 1*b 0)*n 2 + (a 1*b 2-a 2*b 1)*n 0 + (a 2*b 0-a 0*b 2)*n 1

/-- Resolve the first branch at each labeled double point by a small
positive or negative displacement in a chosen transverse direction. -/
def resolveAt {m : ℕ} (K : ℝ → Point3) (q : Fin m × Bool → ℝ)
    (N : Fin m → Point3) (b : Cube m) (δ ε : ℝ) : Curve :=
  closedSource 1 0 (fun t k => K t k +
    ∑ i, ((if b i then ε else -ε) * bump (q (i,false)) δ t) * N i k)

/-- The singular-knot order test with actual space curves. It quantifies over
smooth immersions with exactly d+1 ordinary double points. Neither a planar
diagram nor a Gauss formula appears. The directions on the two sides may
be named independently: reversing an axis only changes the sign of the
alternating sum (EndpointAudit.altSum_flip_zero_iff). -/
def ImmersionOrderWith (allowed : ℝ → Prop) {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) : Prop :=
  ∀ (K : ℝ → Point3) (q : Fin (d+1) × Bool → ℝ) (N : Fin (d+1) → Point3),
    Function.Periodic K 1 → ContDiff ℝ ∞ K → (∀ t, sourceVelocity K t ≠ 0) →
    (∀ a, q a ∈ Ico 0 1) → Function.Injective q →
    (∀ i, K (q (i,false)) = K (q (i,true))) →
    (∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≠ t → K s = K t →
      ∃ i e, s=q (i,e) ∧ t=q (i,!e)) →
    (∀ i, allowed (triple (sourceVelocity K (q (i,false))) (sourceVelocity K (q (i,true))) (N i))) →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (∀ b, IsEmbedding (resolveAt K q N b δ ε)) →
      altSum (d+1) (fun b => v (resolveAt K q N b δ ε)) = 0

/-- Positive and negative resolutions use the oriented choices of signs. -/
abbrev PositiveImmersionOrder {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) := ImmersionOrderWith (fun x => 0 < x) d v
abbrev ImmersionOrder {G : Type*} [AddCommGroup G] (d : ℕ) (v : Curve → G) := ImmersionOrderWith (fun x => x ≠ 0) d v

theorem independent_sign_conventions {G : Type*} [AddCommGroup G] {d : ℕ} {v : Curve → G}
    (ord : ImmersionOrderWith (fun x => 0 < x) d v) : ImmersionOrderWith (fun x => x ≠ 0) d v := by
  classical
  intro K q N per sm reg vis inj pair only trans
  let D (i : Fin (d+1)) := triple (sourceVelocity K (q (i,false))) (sourceVelocity K (q (i,true))) (N i)
  let flip (i : Fin (d+1)) := decide (D i < 0)
  let pos (i : Fin (d+1)) := if flip i then -(N i) else N i
  have orientation (i) : 0<triple (sourceVelocity K (q (i,false))) (sourceVelocity K (q (i,true))) (pos i) := by
    by_cases hi : D i < 0
    · have fact : triple (sourceVelocity K (q (i,false))) (sourceVelocity K (q (i,true))) (-N i) = -D i := by
        simp only [D,triple,Pi.neg_apply]; ring
      simp [pos,flip,hi,fact]
    · have h := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (trans i))
      simpa [pos,flip,hi,D] using h
  have reindex (b : Cube (d+1)) (δ ε : ℝ) :
      resolveAt K q pos b δ ε = resolveAt K q N (fun i => Bool.xor (b i) (flip i)) δ ε := by
    unfold resolveAt
    congr 1
    funext t k
    apply congrArg (K t k + ·)
    apply Finset.sum_congr rfl
    intro i _
    cases hi : flip i <;> cases hb : b i <;> simp [pos,hi,hb]
  filter_upwards [ord K q pos per sm reg vis inj pair only orientation] with δ hδ
  filter_upwards [hδ] with ε hε
  intro embeds
  have z := hε (fun b => (reindex b δ ε).symm ▸ embeds _)
  simp only [reindex] at z
  exact (EndpointAudit.altSum_flip_zero_iff (d+1) flip (fun b => v (resolveAt K q N b δ ε))).mp z

theorem order_from_immersions {G : Type*} [AddCommGroup G] {v : Curve → G} {d : ℕ}
    (inv : Invariant v) (ord : ImmersionOrder d v) : HasOrder (system d) v := by
  apply order_of_spatial inv
  intro K q per smooth reg visits distinct same complete transverse
  let N := fun (_ : Fin (d+1)) => pullPoint 0 0 1
  have xy (t : ℝ) : deriv (pullProjection ∘ K) t = (sourceVelocity K t 0, sourceVelocity K t 1) := by
    have dx := ((contDiff_pi.mp smooth 0).differentiable (by simp)).differentiableAt (x:=t)
    have dy := ((contDiff_pi.mp smooth 1).differentiable (by simp)).differentiableAt (x:=t)
    exact (dx.hasDerivAt.prodMk dy.hasDerivAt).deriv
  have regular (t) : sourceVelocity K t ≠ 0 := by
    intro h
    exact reg t (by rw [xy,h]; rfl)
  have trans (i) : triple (sourceVelocity K (q (i,false))) (sourceVelocity K (q (i,true))) (N i) ≠ 0 := by
    have h := transverse i
    rw [xy,xy] at h
    simpa [N,triple,pullPoint,pullPlaneDet] using h
  have corners (b : Cube (d+1)) (δ ε : ℝ) : resolveAt K q N b δ ε =
      closedSource 1 0 (fun t => pullPoint (K t 0) (K t 1) (K t 2 + displacement q b δ ε t)) := by
    unfold resolveAt
    congr 1
    funext t k
    fin_cases k <;> simp [N,pullPoint,displacement]
  simpa only [corners] using ord K q N per smooth regular visits distinct same complete trans

/-- A literal insertion of one previously absent spatial vertex. -/
def OneVertex (old new : Set Point3) : Prop :=
  ∃ p : Point3, p ∉ old ∧ new = insert p old

private theorem insertion {n : ℕ} (old : Fin n → Point3) (new : Fin (n+1) → Point3)
    (hi : Function.Injective old) (hj : Function.Injective new) (inc : range old ⊆ range new) :
    OneVertex (range old) (range new) := by
  classical
  let A := Finset.univ.image old
  let B := Finset.univ.image new
  have memA (x : Point3) : x∈A ↔ x∈range old := by simp [A,Set.mem_range]
  have memB (x : Point3) : x∈B ↔ x∈range new := by simp [B,Set.mem_range]
  have sub : A ⊆ B := fun x hx => (memB _).mpr (inc ((memA _).mp hx))
  have ca : A.card=n := by simp [A,Finset.card_image_of_injective _ hi]
  have cb : B.card=n+1 := by simp [B,Finset.card_image_of_injective _ hj]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show (B \ A).card=1 by rw [Finset.card_sdiff_of_subset sub,ca,cb]; omega)
  have item : z∈B \ A := hz ▸ Finset.mem_singleton_self _
  refine ⟨z,fun h => (Finset.mem_sdiff.mp item).2 ((memA _).mpr h),?_⟩
  ext x
  constructor
  · intro h
    by_cases hx : x∈A
    · exact Or.inr ((memA _).mp hx)
    · have out := Finset.mem_sdiff.mpr ⟨(memB _).mpr h,hx⟩
      rw [hz,Finset.mem_singleton] at out
      exact Or.inl out
  · rintro (h|h)
    · subst x;exact (memB _).mp (Finset.mem_sdiff.mp item).1
    · exact inc h


/-- The manuscript implication under the spatial singular-knot definition of
finite type, with exact spatial insertions and all polygon counts exposed. -/
theorem manuscript_from_immersions {G : Type*} [AddCommGroup G] {d : ℕ} (degree : 1≤d)
    (v : Curve → G) (inv : Invariant v) (finiteType : PositiveImmersionOrder d v)
    (γ : ℝ → Point3) (periodic : Function.Periodic γ 1) (embedded : InjOn γ (Ico 0 1))
    (analytic : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (regular : ∀ t, (fun i => deriv (fun s => γ s i) t) ≠ 0)
    (detects : v (closedSource 1 0 γ) ≠ v unknot) :
    ∃ (n : ℕ) (hn : 3≤n), n≤4*d ∧ ∃ u : (k : ℕ) → Fin (n+k) → ℝ,
      (∀ k, StrictMono (u k) ∧ ∀ i, u k i ∈ Ioo 0 1) ∧
      (∀ k, ∃ p : Point3, p ∉ range (γ ∘ u k) ∧ range (γ ∘ u (k+1)) = insert p (range (γ ∘ u k))) ∧
      (∀ k, IsEmbedding (polygon (by omega) (γ ∘ u k))) ∧
      (∀ k, SameOrientedType (polygon hn (γ ∘ u 0)) (polygon (by omega) (γ ∘ u k))) ∧
      (∀ k, v (polygon (by omega) (γ ∘ u k)) ≠ v unknot ∧
        ¬SameOrientedType (polygon (by omega) (γ ∘ u k)) unknot) ∧
      (∀ N : ℕ, n≤N → ∃ k, n+k=N) := by
  obtain ⟨n,hn,bound,u,ord,keep,simple,type,detect⟩ :=
    finite_type_knot_remanence degree v inv (order_from_immersions inv (independent_sign_conventions finiteType)) γ periodic embedded analytic regular detects
  have emb (k : ℕ) := EndpointAudit.polygon_embedding _ _ (simple k)
  have distinct (k : ℕ) : Function.Injective (γ ∘ u k) := by
    intro i j eq
    exact (ord k).1.injective (embedded ⟨((ord k).2 i).1.le,((ord k).2 i).2⟩ ⟨((ord k).2 j).1.le,((ord k).2 j).2⟩ eq)
  refine ⟨n,hn,bound,u,ord,fun k => insertion _ _ (distinct k) (distinct (k+1)) ?_,emb,type,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := keep k (mem_range_self i)
    exact ⟨j,congrArg γ hj⟩
  · intro k
    have nz : v (polygon (by omega) (γ ∘ u k)) ≠ v unknot :=
      fun h => detect ((inv _ _ (emb 0) (type k)).trans h)
    exact ⟨nz,fun same => nz (inv _ _ (emb k) same)⟩
  · intro N big
    exact ⟨N-n,Nat.add_sub_of_le big⟩


#print axioms order_from_immersions
#print axioms manuscript_from_immersions
end
end KnotRemanence.Oriented.SpatialOrderAudit
