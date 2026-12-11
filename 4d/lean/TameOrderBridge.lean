import TameDiagramCorners
import ResolveRegular

namespace KnotRemanence.Oriented.ClassicalTame
open Set Filter Topology SpatialOrderAudit
open scoped ContDiff
noncomputable section

/-- For small displacement, each embedded corner of a smooth spatial crossing
test is an ordinary tame knot. Thus a finite-type invariant defined only on
tame knot types meets the spatial finite-type hypothesis. -/
theorem positive_from_tame {G : Type*} [AddCommGroup G] {d : ℕ} {g : TameKnotType → G}
    (ord : TameImmersionOrder d g) : PositiveImmersionOrder d (value g) := by
  intro K q N per sm reg vis inj pair only trans
  filter_upwards [ord K q N per sm reg vis inj pair only trans] with δ hδ
  filter_upwards [hδ,resolve_regular_eventually K q N per sm reg δ] with ε hε regular
  intro emb
  have tame (b : Cube (d+1)) : IsTame (resolveAt K q N b δ ε) :=
    regular_curve_tame (resolveLift_periodic K q N b δ ε per)
      (injective_period_of_embedding (emb b))
      ((resolveLift_smooth K q N b δ ε sm).of_le (by simp)) (regular b)
  simpa only [value_on_tame g _ (tame _)] using hε tame

/-- The finite-type tests of the common-weight theorem follow from the
ordinary spatial cube tests of an invariant on classical tame knot types. -/
theorem order_from_tame {G : Type*} [AddCommGroup G] {d : ℕ} {g : TameKnotType → G}
    (ord : TameImmersionOrder d g) : HasOrder (system d) (value g) :=
  order_from_immersions (value_invariant g) (independent_sign_conventions (positive_from_tame ord))

#print axioms positive_from_tame
#print axioms order_from_tame
end
end KnotRemanence.Oriented.ClassicalTame
