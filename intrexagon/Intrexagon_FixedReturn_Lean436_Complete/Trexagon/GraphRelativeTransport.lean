import TrexagonCompat
import GraphFaceMetric
import BoundedGraphMotion

namespace Trefoil.Handcuff
open Set
noncomputable section

theorem bounded_graph_displacement_fixing {α : Type*} (f : α → Space)
    (fixed : Set Space) {η : ℝ} (hp : 0<η) :
    ∃ ε>0, ∃ δ>0, ∀ g : α → Space,
      (∀ p q, dist (g p-f p) (g q-f q)≤ε*dist (f p) (f q)) →
      (∀ p x, x∈fixed → ‖g p-f p‖≤ε*dist (f p) x) →
      (∀ p, ‖g p-f p‖≤δ) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
        (∀ t x, x∈fixed → H t x=x) ∧
        ∀ t p, H t (f p)=f p+(t:ℝ) • (g p-f p) := by
  let F : α ⊕ fixed → Space := Sum.elim f Subtype.val
  obtain ⟨ε,ep,δ,dp,extend⟩ := bounded_graph_displacement_linear_motion F hp
  refine ⟨ε,ep,δ,dp,?_⟩
  intro g graph away uniform
  let G : α ⊕ fixed → Space := Sum.elim g Subtype.val
  have metric (p q : α ⊕ fixed) :
      dist (G p-F p) (G q-F q)≤ε*dist (F p) (F q) := by
    rcases p with p|p <;> rcases q with q|q
    · exact graph p q
    · simpa [F,G] using! away p q q.property
    · simpa [F,G,dist_comm] using! away q p p.property
    · simpa [F,G] using! mul_nonneg ep.le
        (dist_nonneg (x:=(p:Space)) (y:=(q:Space)))
  have bounded (p : α ⊕ fixed) : ‖G p-F p‖≤δ := by
    rcases p with p|p
    · exact uniform p
    · simpa [F,G] using! dp.le
  obtain ⟨H,forward,backward,start,small,move⟩ := extend G metric bounded
  refine ⟨H,forward,backward,start,small,?_,?_⟩
  · intro t x hx
    simpa [F,G] using! move t (Sum.inr ⟨x,hx⟩)
  · intro t p
    simpa [F,G] using! move t (Sum.inl p)

end
end Trefoil.Handcuff

namespace Trefoil.GraphMetric
open Set Handcuff
noncomputable section

theorem bounded_graph_perturbation_fixing {ι κ : Type*}
    (f : ι → Time → Space) (A : κ → Set Space)
    (graphMetric : EdgeMetric f) (faceMetric : FaceMetric f A)
    {η : ℝ} (hp : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ g : ι → Time → Space,
      (∀ i s, ‖g i s-f i s‖≤δ) →
      (∀ i (s t : Time), dist (g i s-f i s) (g i t-f i t)≤δ*|(s:ℝ)-t|) →
      (∀ i j s t, f i s=f j t → g i s=g j t) →
      (∀ i (e : Time), e=0 ∨ e=1 → ∀ k, f i e∈A k → g i e=f i e) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧ (∀ t x, dist (H t x) x<η) ∧
        (∀ t x, x∈⋃ k, A k → H t x=x) ∧
        ∀ t i s, H t (f i s)=f i s+(t:ℝ) • (g i s-f i s) := by
  obtain ⟨ε,ep,δ₀,dp₀,extend⟩ := bounded_graph_displacement_fixing
    (fun p : ι × Time => f p.1 p.2) (⋃ k, A k) hp
  obtain ⟨δ₁,dp₁,graph⟩ := graph_displacement_bound f graphMetric ep
  obtain ⟨δ₂,dp₂,face⟩ := faceMetric_displacement_bound f A faceMetric ep
  let δ := min δ₀ (min δ₁ δ₂)
  have dp : 0<δ := lt_min dp₀ (lt_min dp₁ dp₂)
  have d₀ : δ≤δ₀ := min_le_left ..
  have d₁ : δ≤δ₁ := (min_le_right ..).trans (min_le_left ..)
  have d₂ : δ≤δ₂ := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,dp,?_⟩
  intro g uniform variation glue endpoints
  have unif₁ (i s) : ‖g i s-f i s‖≤δ₁ := (uniform i s).trans d₁
  have unif₂ (i s) : ‖g i s-f i s‖≤δ₂ := (uniform i s).trans d₂
  have lip₁ (i) (s t : Time) : dist (g i s-f i s) (g i t-f i t)≤δ₁*|(s:ℝ)-t| :=
    (variation i s t).trans (mul_le_mul_of_nonneg_right d₁ (abs_nonneg _))
  have lip₂ (i) (s t : Time) : dist (g i s-f i s) (g i t-f i t)≤δ₂*|(s:ℝ)-t| :=
    (variation i s t).trans (mul_le_mul_of_nonneg_right d₂ (abs_nonneg _))
  have pair := graph g unif₁ lip₁ glue
  have away := face g unif₂ lip₂ endpoints
  obtain ⟨H,forward,backward,start,small,fixed,move⟩ := extend
    (fun p : ι × Time => g p.1 p.2)
    (fun p q => pair p.1 q.1 p.2 q.2)
    (fun p x hx => by
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      exact away p.1 p.2 k x hk)
    (fun p => (uniform p.1 p.2).trans d₀)
  exact ⟨H,forward,backward,start,small,fixed,fun t i s => move t (i,s)⟩

theorem extend_prescribed_region_motion {ι κ : Type*}
    (f : ι → Time → Space) (A : κ → Set Space)
    (graphMetric : EdgeMetric f) (faceMetric : FaceMetric f A)
    {η : ℝ} (hp : 0<η) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (C : Time → Space ≃ₜ Space),
      Continuous (fun z : Time × Space => C z.1 z.2) →
      Continuous (fun z : Time × Space => (C z.1).symm z.2) →
      (∀ x, C 0 x=x) → ∀ (g : ι → Time → Space),
      let residual := fun i s => (C 1).symm (g i s)
      (∀ i s, ‖residual i s-f i s‖≤δ) →
      (∀ i (s t : Time), dist (residual i s-f i s) (residual i t-f i t)≤δ*|(s:ℝ)-t|) →
      (∀ i j s t, f i s=f j t → residual i s=residual j t) →
      (∀ i (e : Time), e=0 ∨ e=1 → ∀ k, f i e∈A k → residual i e=f i e) →
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ t x, x∈⋃ k, A k → H t x=C t x) ∧
        (∀ i s, H 1 (f i s)=g i s) ∧
        ∀ (ρ : ℝ), (∀ t x, dist (C t x) x≤ρ) →
          ∀ t x, dist (H t x) x<η+ρ := by
  obtain ⟨δ,dp,extend⟩ := bounded_graph_perturbation_fixing f A graphMetric faceMetric hp
  refine ⟨δ,dp,?_⟩
  intro C cc ci start g residual uniform variation glue endpoints
  obtain ⟨R,rc,ri,rstart,small,fixed,move⟩ := extend residual uniform variation glue endpoints
  let H (t : Time) := (R t).trans (C t)
  have val (t : Time) (x : Space) : H t x=C t (R t x) := rfl
  refine ⟨H,cc.comp (continuous_fst.prodMk rc),ri.comp (continuous_fst.prodMk ci),?_,?_,?_,?_⟩
  · intro x; rw [val,rstart,start]
  · intro t x hx; rw [val,fixed t x hx]
  · intro i s
    rw [val,move]
    simp [residual]
  · intro ρ bound t x
    rw [val]
    have triangle := dist_triangle (H t x) (R t x) x
    change dist (C t (R t x)) x ≤ dist (C t (R t x)) (R t x)+dist (R t x) x at triangle
    linarith [bound t (R t x),small t x]

end
end Trefoil.GraphMetric
