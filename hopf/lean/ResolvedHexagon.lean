import TrexagonCompat
import GoodPlaneExtraction

namespace Trefoil
open Set Filter OneHole.Extraction
open scoped Topology

private noncomputable def wholeEdge (v : Fin 6 → Space) (i : Fin 6) := seg (v i) (v (i+1))

private theorem open_edge_clearance (i j : Fin 6) :
    IsOpen {v : Fin 6 → Space | Disjoint (wholeEdge v i) (wholeEdge v j)} := by
  let hits : Set ((Fin 6 → Space) × (Time × Time)) :=
    {p | edge (p.1 i) (p.1 (i+1)) p.2.1=edge (p.1 j) (p.1 (j+1)) p.2.2}
  have closed : IsClosed hits := by apply isClosed_eq <;> unfold edge <;> fun_prop
  have eq : {v : Fin 6 → Space | Disjoint (wholeEdge v i) (wholeEdge v j)}=(Prod.fst '' hits)ᶜ := by
    ext v; constructor
    · rintro h ⟨⟨v,s,t⟩,hit,rfl⟩
      exact Set.disjoint_left.mp h ⟨s,rfl⟩ ⟨t,hit.symm⟩
    · intro miss
      apply Set.disjoint_left.mpr
      rintro _ ⟨s,rfl⟩ ⟨t,eq⟩
      exact miss ⟨(v,s,t),eq.symm,rfl⟩
  rw [eq]; exact (isClosedMap_fst_of_compactSpace _ closed).isOpen_compl

private noncomputable def cornerDirs (v : Fin 6 → Space) (i : Fin 6) : Fin 2 → Space :=
  ![v i-v (i+1),v (i+1+1)-v (i+1)]

private theorem no_turn_back {v : Fin 6 → Space} {i : Fin 6} (ind : LinearIndependent ℝ (cornerDirs v i))
    {s t : ℝ} (hs : s<1) : edge (v i) (v (i+1)) s ≠ edge (v (i+1)) (v (i+1+1)) t := by
  intro meet
  have zero : (1-s) • (v i-v (i+1))+(-t) • (v (i+1+1)-v (i+1))=0 := by
    calc
      _ = edge (v i) (v (i+1)) s-edge (v (i+1)) (v (i+1+1)) t := by unfold edge; module
      _ = 0 := sub_eq_zero.mpr meet
  have c := Fintype.linearIndependent_iff.mp ind ![1-s,-t] (by simpa [cornerDirs,Fin.sum_univ_two] using! zero) 0
  change 1-s=0 at c
  linarith

theorem embedded_near_single_crossing (v : Fin 6 → Space) (k q : Fin 6)
    (turn : ∀ i, LinearIndependent ℝ ![v i-v (i+1),v (i+1+1)-v (i+1)])
    (clear : ∀ i j : Fin 6, i≠j → i+1≠j → j+1≠i → (i,j)≠(k,q) → (i,j)≠(q,k) →
      Disjoint (seg (v i) (v (i+1))) (seg (v j) (v (j+1)))) :
    ∀ᶠ w in 𝓝 v, Disjoint (seg (w k) (w (k+1))) (seg (w q) (w (q+1))) →
      Function.Injective (polygonMap w) := by
  have c (i : Fin 6) : Continuous (fun w => cornerDirs w i) := by
    apply continuous_pi; intro j; fin_cases j <;> dsimp [cornerDirs] <;> fun_prop
  have good (i) : ∀ᶠ w in 𝓝 v, LinearIndependent ℝ (cornerDirs w i) :=
    ((isOpen_setOf_linearIndependent.preimage (c i)).mem_nhds (turn i))
  have ok (i j : Fin 6) : ∀ᶠ w in 𝓝 v, i≠j → i+1≠j → j+1≠i → (i,j)≠(k,q) → (i,j)≠(q,k) →
       Disjoint (wholeEdge w i) (wholeEdge w j) := by
    by_cases use : i≠j ∧ i+1≠j ∧ j+1≠i ∧ (i,j)≠(k,q) ∧ (i,j)≠(q,k)
    · have hh : ∀ᶠ w in 𝓝 v, Disjoint (wholeEdge w i) (wholeEdge w j) :=
        (open_edge_clearance i j).mem_nhds (clear _ _ use.1 use.2.1 use.2.2.1 use.2.2.2.1 use.2.2.2.2)
      exact hh.mono (fun _ h _ _ _ _ _ => h)
    · exact Eventually.of_forall (fun _ a b c d e => (use ⟨a,b,c,d,e⟩).elim)
  filter_upwards [Filter.eventually_all.mpr good,
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (ok i))] with w bends away
  intro separated
  rintro ⟨i,s⟩ ⟨j,t⟩ eq
  change edge (w i) (w (i+1)) s=edge (w j) (w (j+1)) t at eq
  by_cases same : i=j
  · subst j
    have nz := (bends i).ne_zero (0:Fin 2)
    have zero : ((t:ℝ)-(s:ℝ)) • (w i-w (i+1))=0 := by
      calc
        _ = edge (w i) (w (i+1)) s-edge (w i) (w (i+1)) t := by unfold edge; module
        _ = 0 := sub_eq_zero.mpr eq
    have ht := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nz)
    exact Prod.ext rfl (Subtype.ext ht.symm)
  by_cases adj : i+1=j
  · subst j; exact (no_turn_back (bends i) s.property.2 eq).elim
  by_cases rev : j+1=i
  · subst i; exact (no_turn_back (bends j) t.property.2 eq.symm).elim
  have apart : Disjoint (wholeEdge w i) (wholeEdge w j) := by
    by_cases a : (i,j)=(k,q)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj a; exact separated
    by_cases b : (i,j)=(q,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj b; exact separated.symm
    exact away i j same adj rev a b
  exact (Set.disjoint_left.mp apart ⟨⟨s,s.property.1,s.property.2.le⟩,rfl⟩
    ⟨⟨t,t.property.1,t.property.2.le⟩,eq.symm⟩).elim

end Trefoil
