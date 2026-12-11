module

public import KnotRemanence.ClosedSourceEmbedding
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

/-- Choose one common cut missing both finite configurations on the circle. -/
theorem exists_common_circle_cut (L : ℝ) [Fact (0 < L)] {m n : ℕ}
    (x : Fin m → AddCircle L) (y : Fin n → AddCircle L) :
    ∃ a : ℝ, (∀ i, x i ≠ (a : AddCircle L)) ∧ (∀ j, y j ≠ (a : AddCircle L)) := by
  obtain ⟨z,hz⟩ := ((finite_range x).union (finite_range y)).exists_notMem
  refine ⟨(AddCircle.equivIco L 0 z : ℝ), ?_, ?_⟩
  · intro i hi
    rw [AddCircle.coe_equivIco] at hi
    exact hz (Or.inl ⟨i,hi⟩)
  · intro j hj
    rw [AddCircle.coe_equivIco] at hj
    exact hz (Or.inr ⟨j,hj⟩)

/-- After a cut, sort distinct circle points into their actual cyclic traversal
order by sorting their unique real representatives. -/
theorem ordered_circle_representatives (L a : ℝ) [Fact (0 < L)] {n : ℕ}
    (x : Fin n → AddCircle L) (hx : Function.Injective x)
    (ha : ∀ i, x i ≠ (a : AddCircle L)) :
    ∃ u : Fin n → ℝ, u ∈ orderedParameterChamber n a (a+L) ∧
      range (fun i => (u i : AddCircle L)) = range x := by
  classical
  let r (i : Fin n) : ℝ := (AddCircle.equivIco L a (x i) : ℝ)
  have hr (i : Fin n) : (r i : AddCircle L) = x i := AddCircle.coe_equivIco
  have hi : Function.Injective r := by
    intro i j h
    apply hx
    rw [← hr i,← hr j,h]
  let S := Finset.univ.image r
  have hS : S.card = n := by simp [S, Finset.card_image_of_injective _ hi]
  let e := S.orderEmbOfFin hS
  have hR : range e = range r := by
    rw [Finset.range_orderEmbOfFin]
    ext z
    simp [S]
  refine ⟨e, ?_, ?_⟩
  · change StrictMono e ∧ (∀ i, e i ∈ Ioo a (a+L))
    refine ⟨e.strictMono, fun i => ?_⟩
    have he : e i ∈ range r := hR ▸ mem_range_self i
    obtain ⟨j,hj⟩ := he
    rw [← hj]
    exact circle_representative_mem_open L a (x j) (ha j)
  · have h₁ : range (fun i => (e i : AddCircle L)) =
        (fun t : ℝ => (t : AddCircle L)) '' range e := by
      exact range_comp _ _
    rw [h₁,hR,← range_comp]
    change range (fun i => (r i : AddCircle L)) = range x
    simp only [hr]

/-- Any two finite injective configurations can use one cut and the associated
increasing lifts. The original cyclic order is the increasing order after that cut. -/
theorem exists_common_ordered_circle_representatives (L : ℝ) [Fact (0 < L)] {m n : ℕ}
    (x : Fin m → AddCircle L) (y : Fin n → AddCircle L)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ (a : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ),
      u ∈ orderedParameterChamber m a (a+L) ∧ v ∈ orderedParameterChamber n a (a+L) ∧
      range (fun i => (u i : AddCircle L)) = range x ∧
      range (fun j => (v j : AddCircle L)) = range y := by
  obtain ⟨a,ha,hb⟩ := exists_common_circle_cut L x y
  obtain ⟨u,hu,hru⟩ := ordered_circle_representatives L a x hx ha
  obtain ⟨v,hv,hrv⟩ := ordered_circle_representatives L a y hy hb
  exact ⟨a,u,v,hu,hv,hru,hrv⟩

/-- The periodic lift of a circle source is continuous and one-to-one on each
half-open fundamental interval when the source is an embedding. -/
theorem circle_source_lift {E : Type*} [TopologicalSpace E] (L : ℝ) [hL : Fact (0 < L)]
    (K : Circle → E) (hK : Topology.IsEmbedding K) :
    let γ := fun t : ℝ => K (AddCircle.homeomorphCircle hL.out.ne' (t : AddCircle L))
    Continuous γ ∧ Function.Periodic γ L ∧ range γ = range K ∧
      ∀ a : ℝ, InjOn γ (Ico a (a+L)) := by
  dsimp
  let e := AddCircle.homeomorphCircle (T := L) hL.out.ne'
  refine ⟨hK.continuous.comp (e.continuous.comp (AddCircle.continuous_mk' L)),
    fun x => ?_, ?_, fun a x hx y hy hxy => ?_⟩
  · exact congrArg (K ∘ e) (AddCircle.coe_add_period L x)
  · ext z
    constructor
    · rintro ⟨t,rfl⟩
      exact mem_range_self _
    · rintro ⟨c,rfl⟩
      refine ⟨(AddCircle.equivIco L 0 (e.symm c) : ℝ),?_⟩
      change K (e (↑((AddCircle.equivIco L 0 (e.symm c) : ℝ)) : AddCircle L)) = K c
      rw [AddCircle.coe_equivIco]
      exact congrArg K (e.apply_symm_apply c)
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp (e.injective (hK.injective hxy))

/-- Positive-period angular lift of a function defined on the standard circle. -/
def angularLift {E : Type*} (L : ℝ) [hL : Fact (0 < L)]
    (K : Circle → E) (t : ℝ) : E :=
  K (AddCircle.homeomorphCircle hL.out.ne' (t : AddCircle L))

/-- Spatial genericity is a property of the configuration as a set of source
points. Any enumeration obtained by taking a cut satisfies the same wall test. -/
theorem lifts_avoid_walls_of_generic_circle_points (L : ℝ) [hL : Fact (0 < L)]
    (K : Circle → (Fin 3 → ℝ)) {n : ℕ} (x : Fin n → AddCircle L)
    (u : Fin n → ℝ) (hr : range (fun i => (u i : AddCircle L)) = range x)
    (hu : Function.Injective (fun i => (u i : AddCircle L)))
    (hx : ∀ q : Fin 4 → Fin n, Function.Injective q →
      let p := fun i => K (AddCircle.homeomorphCircle hL.out.ne' (x (q i)))
      scalarTriple (p 1-p 0) (p 2-p 0) (p 3-p 0) ≠ 0) :
    u ∉ coplanarityWalls (angularLift L K) n := by
  rintro ⟨q,hq,hzero⟩
  have hex (i : Fin n) : ∃ j, x j = (u i : AddCircle L) := by
    have h : (u i : AddCircle L) ∈ range x := hr ▸ mem_range_self i
    exact h
  choose r he using hex
  have hrinj : Function.Injective r := by
    intro a b hab
    apply hu
    change (u a : AddCircle L) = (u b : AddCircle L)
    rw [← he a,← he b,hab]
  exact hx (r ∘ q) (hrinj.comp hq)
    (by simpa only [configurationVolume,angularLift,Function.comp_apply,he] using hzero)

theorem increasing_lifts_injective_on_circle (L a : ℝ) [Fact (0 < L)] {n : ℕ}
    (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a (a+L)) :
    Function.Injective (fun i => (u i : AddCircle L)) := by
  intro i j hij
  exact hu.1.injective ((AddCircle.coe_eq_coe_iff_of_mem_Ico
    (Ioo_subset_Ico_self (hu.2 i)) (Ioo_subset_Ico_self (hu.2 j))).mp hij)

/-- Apply the certified generic-motion theorem directly to two configurations
on a circle source. Analyticity and regularity are expressed in its angular
coordinate. No cut, lift, or sorting hypotheses are supplied by the caller. -/
theorem fixed_source_motion_from_circle {n : ℕ} (hn : 4 ≤ n)
    (L : ℝ) [hL : Fact (0 < L)] (K : Circle → (Fin 3 → ℝ))
    (hK : Topology.IsEmbedding K) (hplane : ¬ Coplanar ℝ (range K))
    (ha : ∀ i t, AnalyticAt ℝ (fun s => angularLift L K s i) t)
    (hreg : ∀ t, sourceVelocity (angularLift L K) t ≠ 0)
    (x y : Fin n → AddCircle L) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxg : ∀ q : Fin 4 → Fin n, Function.Injective q →
      let p := fun i => K (AddCircle.homeomorphCircle hL.out.ne' (x (q i)))
      scalarTriple (p 1-p 0) (p 2-p 0) (p 3-p 0) ≠ 0)
    (hyg : ∀ q : Fin 4 → Fin n, Function.Injective q →
      let p := fun i => K (AddCircle.homeomorphCircle hL.out.ne' (y (q i)))
      scalarTriple (p 1-p 0) (p 2-p 0) (p 3-p 0) ≠ 0) :
    ∃ (a : ℝ) (u v : Fin n → ℝ),
      range (fun i => (u i : AddCircle L)) = range x ∧
      range (fun i => (v i : AddCircle L)) = range y ∧
      Nonempty (SourceMotion (angularLift L K) (orderedParameterChamber n a (a+L)) u v) := by
  obtain ⟨a,u,v,hu,hv,hur,hvr⟩ := exists_common_ordered_circle_representatives L x y hx hy
  have hlift := circle_source_lift L K hK
  have hrange : range (angularLift L K) = range K := hlift.2.2.1
  have hinj : InjOn (angularLift L K) (Ico a (a+L)) := hlift.2.2.2 a
  refine ⟨a,u,v,hur,hvr,?_⟩
  apply ordered_fixed_source_motion hn _ ha (hrange ▸ hplane) a (a+L) (hinj.mono Ioo_subset_Ico_self)
    (fun t _ => hreg t) u v hu hv
  · exact lifts_avoid_walls_of_generic_circle_points L K x u hur
      (increasing_lifts_injective_on_circle L a u hu) hxg
  · exact lifts_avoid_walls_of_generic_circle_points L K y v hvr
      (increasing_lifts_injective_on_circle L a v hv) hyg

end
end KnotRemanence
