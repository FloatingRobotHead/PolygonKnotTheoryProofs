import IntrinsicEndpoint
import BridgeClock

namespace KnotRemanence.Oriented.ClassicalTame
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- An oriented knot type is tame when it has an embedded finite polygonal representative. -/
def IsTame (K : Curve) : Prop :=
  ∃ (n : ℕ) (hn : 3 ≤ n) (p : Fin n → Point3),
    IsEmbedding (polygon hn p) ∧ SameOrientedType K (polygon hn p)

theorem polygon_tame {n : ℕ} (hn : 3 ≤ n) (p : Fin n → Point3)
    (emb : IsEmbedding (polygon hn p)) : IsTame (polygon hn p) :=
  ⟨n,hn,p,emb,same_of_ambient (ambientRelated_refl _)⟩

theorem same_symmetric {K J : Curve} (h : SameOrientedType K J) : SameOrientedType J K := by
  obtain ⟨e,hp,H,a⟩ := h
  exact ⟨e.symm,DegreeOne.positive_inverse hp,ambientRelated_symm
    ⟨H,fun t => by simpa [Function.comp_def] using a (e.symm t)⟩⟩

theorem IsTame.embedding {K : Curve} (h : IsTame K) : IsEmbedding K := by
  obtain ⟨_,_,_,emb,e⟩ := h
  exact (embedding_iff_of_same e).mpr emb

theorem IsTame.of_same {K J : Curve} (h : IsTame K) (e : SameOrientedType K J) : IsTame J := by
  obtain ⟨n,hn,p,emb,s⟩ := h
  exact ⟨n,hn,p,emb,same_trans (same_symmetric e) s⟩

def tameRelation : Setoid {K : Curve // IsTame K} where
  r A B := SameOrientedType A.val B.val
  iseqv := ⟨fun _ => same_of_ambient (ambientRelated_refl _),
    fun h => same_symmetric h, fun h k => same_trans h k⟩

abbrev TameKnotType := Quotient tameRelation

def typeOf (K : Curve) (h : IsTame K) : TameKnotType :=
  Quotient.mk tameRelation ⟨K,h⟩

theorem typeOf_eq_iff {K J : Curve} (hK : IsTame K) (hJ : IsTame J) :
    typeOf K hK = typeOf J hJ ↔ SameOrientedType K J := Quotient.eq

def value {G : Type*} [Zero G] (g : TameKnotType → G) (K : Curve) : G := by
  classical
  exact if h : IsTame K then g (typeOf K h) else 0

@[simp] theorem value_on_tame {G : Type*} [Zero G] (g : TameKnotType → G)
    (K : Curve) (h : IsTame K) : value g K = g (typeOf K h) := by simp [value,h]

theorem value_invariant {G : Type*} [Zero G] (g : TameKnotType → G) : Invariant (value g) := by
  classical
  intro K J _ e
  by_cases k : IsTame K
  · have j := k.of_same e
    rw [value_on_tame _ _ k,value_on_tame _ _ j,(typeOf_eq_iff k j).mpr e]
  · have j : ¬ IsTame J := fun h => k (h.of_same (same_symmetric e))
    simp [value,k,j]

/-- Finite type tested on local positive and negative resolutions of immersed
spatial circles, evaluating the invariant only on the resulting tame knot types. -/
def TameImmersionOrder {G : Type*} [AddCommGroup G] (d : ℕ) (g : TameKnotType → G) : Prop :=
  ∀ (K : ℝ → Point3) (q : Fin (d+1) × Bool → ℝ) (N : Fin (d+1) → Point3),
    Function.Periodic K 1 → ContDiff ℝ ∞ K → (∀ t, sourceVelocity K t ≠ 0) →
    (∀ a, q a ∈ Ico 0 1) → Function.Injective q →
    (∀ i, K (q (i,false)) = K (q (i,true))) →
    (∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, s ≠ t → K s = K t →
      ∃ i e, s=q (i,e) ∧ t=q (i,!e)) →
    (∀ i, 0 < SpatialOrderAudit.triple (sourceVelocity K (q (i,false)))
      (sourceVelocity K (q (i,true))) (N i)) →
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ ht : ∀ b, IsTame (SpatialOrderAudit.resolveAt K q N b δ ε),
        altSum (d+1) (fun b => g (typeOf _ (ht b))) = 0

#print axioms value_invariant
end
end KnotRemanence.Oriented.ClassicalTame
