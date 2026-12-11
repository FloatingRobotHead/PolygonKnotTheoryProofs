import IntrexagonFiniteRestoration436

/-!
# Finite composition of actual private ambient motions

Each local motion fixes the retained set and both versions of every other
private piece.  Compose the time-dependent homeomorphisms themselves. The
result retains joint forward and inverse continuity and every individual
final image, not only an endpoint homeomorphism of the union.
-/

namespace Trefoil.FixedReturn
open Set
open scoped Topology
noncomputable section

/-- Simultaneously realize finitely many private replacements by an actual
ambient motion, retaining each final piece image separately. -/
theorem finite_private_motion {ι : Type*} (F : Finset ι)
    (A B : ι → Set Space) (S : Set Space)
    (motions : ∀ i ∈ F, AmbientIsotopicFixing
      (S ∪ ⋃ j ∈ F, ⋃ (_ : j ≠ i), (A j ∪ B j)) (B i) (A i)) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x = x) ∧
      (∀ t x, x ∈ S → H t x = x) ∧
      ∀ i ∈ F, H 1 '' B i = A i := by
  classical
  induction F using Finset.induction_on generalizing S with
  | empty =>
    exact ⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd,
      fun _ => rfl,fun _ _ _ => rfl,by simp⟩
  | @insert i F outside ih =>
    have fi : i ∈ insert i F := Finset.mem_insert_self _ _
    have each (j : ι) (hj : j ∈ F) : j ∈ insert i F := Finset.mem_insert_of_mem hj
    have ji (j : ι) (hj : j ∈ F) : j ≠ i := fun eq => outside (eq ▸ hj)
    have remaining (j : ι) (hj : j ∈ F) : AmbientIsotopicFixing
        ((S ∪ (A i ∪ B i)) ∪ ⋃ k ∈ F, ⋃ (_ : k ≠ j), (A k ∪ B k)) (B j) (A j) := by
      obtain ⟨J,forward,inverse,start,fixed,finish⟩ := motions j (each j hj)
      refine ⟨J,forward,inverse,start,?_,finish⟩
      intro t x hx
      apply fixed t x
      rcases hx with (base | onI) | other
      · exact Or.inl base
      · exact Or.inr (mem_iUnion₂.mpr ⟨i,fi,mem_iUnion.mpr ⟨(ji j hj).symm,onI⟩⟩)
      · obtain ⟨k,hk,other⟩ := mem_iUnion₂.mp other
        obtain ⟨different,onK⟩ := mem_iUnion.mp other
        exact Or.inr (mem_iUnion₂.mpr ⟨k,each k hk,mem_iUnion.mpr ⟨different,onK⟩⟩)
    obtain ⟨H,hforward,hinverse,hstart,hfixed,himages⟩ := ih (S ∪ (A i ∪ B i)) remaining
    obtain ⟨J,jforward,jinverse,jstart,jfixed,jfinish⟩ := motions i fi
    refine ⟨fun t => (H t).trans (J t),
      jforward.comp (continuous_fst.prodMk hforward),
      hinverse.comp (continuous_fst.prodMk jinverse),?_,?_,?_⟩
    · intro x
      change J 0 (H 0 x)=x
      rw [hstart,jstart]
    · intro t x hx
      change J t (H t x)=x
      rw [hfixed t x (Or.inl hx),jfixed t x (Or.inl hx)]
    · intro j hj
      change (J 1 ∘ H 1) '' B j=A j
      rw [image_comp]
      rcases Finset.mem_insert.mp hj with same | hj
      · subst j
        have fixedImage : H 1 '' B i=B i := by
          calc
            _ = id '' B i := image_congr (fun x hx => hfixed 1 x (Or.inr (Or.inr hx)))
            _ = B i := image_id _
        rw [fixedImage,jfinish]
      · rw [himages j hj]
        calc
          _ = id '' A j := image_congr (fun x hx => jfixed 1 x
            (Or.inr (mem_iUnion₂.mpr ⟨j,each j hj,
              mem_iUnion.mpr ⟨ji j hj,Or.inl hx⟩⟩)))
          _ = A j := image_id _

/-- Restore a finite private family while fixing the common retained set
throughout one genuine ambient isotopy of the complete traces. -/
theorem finite_private_isotopy {ι : Type*} (F : Finset ι)
    (A B : ι → Set Space) (S : Set Space)
    (motions : ∀ i ∈ F, AmbientIsotopicFixing
      (S ∪ ⋃ j ∈ F, ⋃ (_ : j ≠ i), (A j ∪ B j)) (B i) (A i)) :
    AmbientIsotopicFixing S (S ∪ ⋃ i ∈ F, B i) (S ∪ ⋃ i ∈ F, A i) := by
  obtain ⟨H,forward,inverse,start,fixed,images⟩ := finite_private_motion F A B S motions
  exact ⟨H,forward,inverse,start,fixed,
    Intrexagon.FiniteRestoration.image_restored_trace F A B (H 1) (fixed 1) images⟩

end
end Trefoil.FixedReturn
