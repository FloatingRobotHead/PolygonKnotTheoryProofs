module

public import KnotRemanence.AnalyticPathGeometry
public import KnotRemanence.CoordinatePaths

/-! Density of configurations avoiding all coplanarity walls.
The analytic source needs one noncoplanar quadruple. No dimension or density
assumption on the coplanarity walls is used. Projected higher degeneracies
remain separate hypotheses in the path corollary. -/

@[expose] public section
namespace KnotRemanence
open Set Filter
open scoped Topology
noncomputable section

/-- A globally analytic scalar function on a real normed space which is nonzero
somewhere has a dense nonzero locus. This is the multivariable identity principle,
not an assertion that multivariable zeros are isolated. -/
theorem analytic_nonzero_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : AnalyticOnNhd ℝ f univ) (z : E) (hz : f z ≠ 0) :
    Dense {x | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  by_contra h
  have he : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    by_contra hyf
    exact h ⟨y, hy, hyf⟩
  exact hz (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ x) he (mem_univ z))

def configurationVolume {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (q : Fin 4 → Fin n) (u : Fin n → ℝ) : ℝ :=
  scalarTriple (γ (u (q 1)) - γ (u (q 0)))
    (γ (u (q 2)) - γ (u (q 0))) (γ (u (q 3)) - γ (u (q 0)))

/-- The source contains four points with nonzero affine volume. -/
def HasSpatialWitness (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∃ a : Fin 4 → ℝ, configurationVolume γ id a ≠ 0

theorem analytic_configurationVolume {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (q : Fin 4 → Fin n) :
    AnalyticOnNhd ℝ (configurationVolume γ q) univ := by
  intro u _
  have hc (k : Fin 4) (i : Fin 3) :
      AnalyticAt ℝ (fun x : Fin n → ℝ => γ (x (q k)) i) u :=
    (hγ i _).comp ((ContinuousLinearMap.proj (q k) : (Fin n → ℝ) →L[ℝ] ℝ).analyticAt u)
  have he (k : Fin 4) (i : Fin 3) := (hc k i).sub (hc 0 i)
  exact (((he 1 0).mul (((he 2 1).mul (he 3 2)).sub ((he 2 2).mul (he 3 1)))).sub
    ((he 1 1).mul (((he 2 0).mul (he 3 2)).sub ((he 2 2).mul (he 3 0))))).add
    ((he 1 2).mul (((he 2 0).mul (he 3 1)).sub ((he 2 1).mul (he 3 0))))

theorem configurationVolume_has_nonzero {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : HasSpatialWitness γ) (q : Fin 4 → Fin n) (hq : Function.Injective q) :
    ∃ u, configurationVolume γ q u ≠ 0 := by
  obtain ⟨a, ha⟩ := hγ
  refine ⟨Function.extend q a (fun _ => 0), ?_⟩
  simpa only [configurationVolume, hq.extend_apply, id_eq] using ha

theorem configurationVolume_nonzero_open_dense {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hs : HasSpatialWitness γ)
    (q : Fin 4 → Fin n) (hq : Function.Injective q) :
    IsOpen {u | configurationVolume γ q u ≠ 0} ∧
      Dense {u | configurationVolume γ q u ≠ 0} := by
  have ha := analytic_configurationVolume γ hγ q
  have hc : Continuous (configurationVolume γ q) := continuous_iff_continuousAt.mpr
    (fun u => (ha u (mem_univ u)).continuousAt)
  obtain ⟨z, hz⟩ := configurationVolume_has_nonzero γ hs q hq
  exact ⟨isOpen_ne.preimage hc, analytic_nonzero_dense _ ha z hz⟩

def coplanarityWalls (γ : ℝ → Fin 3 → ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {u | ∃ q : Fin 4 → Fin n, Function.Injective q ∧ configurationVolume γ q u = 0}

/-- The actual union of all quadruple coplanarity walls is closed and has dense
complement, for every number of vertices. -/
theorem coplanarityWalls_closed_dense_compl (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hs : HasSpatialWitness γ) (n : ℕ) :
    IsClosed (coplanarityWalls γ n) ∧ Dense (coplanarityWalls γ n)ᶜ := by
  classical
  let Q := {q : Fin 4 → Fin n // Function.Injective q}
  let good : Q → Set (Fin n → ℝ) := fun q => {u | configurationVolume γ q.val u ≠ 0}
  have h := finite_open_dense_intersection Finset.univ good
    (fun q => (configurationVolume_nonzero_open_dense γ hγ hs q.val q.property).1)
    (fun q => (configurationVolume_nonzero_open_dense γ hγ hs q.val q.property).2)
  have he : {u | ∀ q ∈ (Finset.univ : Finset Q), u ∈ good q} =
      (coplanarityWalls γ n)ᶜ := by
    ext u
    simp only [mem_ofPred_eq, Finset.mem_univ, forall_true_left, good,
      mem_compl_iff, coplanarityWalls, not_exists, not_and]
    exact ⟨fun h q hq => h ⟨q, hq⟩, fun h q => h q.val q.property⟩
  rw [he] at h
  exact ⟨isOpen_compl_iff.mp h.1, h.2⟩

/-- Arbitrarily small open parameter neighborhoods contain configurations with
every quadruple affinely independent. The points remain on the same source. -/
theorem exists_generic_configuration {n : ℕ} (γ : ℝ → Fin 3 → ℝ)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hs : HasSpatialWitness γ)
    (U : Set (Fin n → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, ∀ q : Fin 4 → Fin n, Function.Injective q →
      AffineIndependent ℝ (fun k => γ (u (q k))) := by
  obtain ⟨u, hu, hg⟩ := (coplanarityWalls_closed_dense_compl γ hγ hs n).2.inter_open_nonempty
    U hU hne
  refine ⟨u, hu, fun q hq => nonzero_volume_affineIndependent _ ?_⟩
  exact fun hz => hg ⟨q, hq, hz⟩

/-- Instantiation of the anchor/path theorem: closedness and density of the
corner walls are now proved from the analytic source. The projected bad-locus
density hypothesis is still explicit. -/
theorem exists_analytic_staircase_paths {E : Type*} [Fintype E] {m n : ℕ}
    (γ : ℝ → Fin 3 → ℝ) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hs : HasSpatialWitness γ) (left right : E → Fin m) (B : Set (Fin n → ℝ))
    (hB : B ⊆ coplanarityWalls γ n) (hdB : ∀ j, Dense (badStationary B j)ᶜ)
    (U : Set ((Fin m × Fin n) → ℝ)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ anchors ∈ U,
      (∀ e (k : Fin (n + 1)), corner (left e) (right e) k.val anchors ∉ coplanarityWalls γ n) ∧
      (∀ e t, staircasePath (left e) (right e) anchors t ∉ B) :=
  exists_avoiding_staircase_paths left right (coplanarityWalls γ n) B hB
    (coplanarityWalls_closed_dense_compl γ hγ hs n).1
    (coplanarityWalls_closed_dense_compl γ hγ hs n).2 hdB U hU hne

end
end KnotRemanence
