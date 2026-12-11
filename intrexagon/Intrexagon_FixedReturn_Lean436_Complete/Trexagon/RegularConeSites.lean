import TrexagonCompat
import RegularActualGraphBox
import PhysicalEventApproximation

namespace Trefoil.Cone
open Set OneHole OneHole.Extraction
open private Trefoil.OneHole.Extraction.finite_physicalSites from PhysicalEventApproximation
noncomputable section

structure RegularConeGeometry (K : AnalyticKnot) (a t p : ℝ) where
  anchor : K.curve a=0
  terminal : LateralHit K t 1 p
  anchor_nonfocal : p≠0
  terminal_nonfocal : p≠1
  ordinary : ∀ s∈Ioo a t, ∀ x∈Ioo (0:ℝ) 1,
    K.curve s= !₂[x,0,0] → Nonempty (LateralHit K s x p)
  retained_nonfocal : ∀ s∈physicalSites K a t, p≠K.curve s 0

namespace RegularConeGeometry
variable {K : AnalyticKnot} {a t p : ℝ}

theorem terminal_point (D : RegularConeGeometry K a t p) : K.curve t= !₂[1,0,0] := by
  have fact := D.terminal.germ.self_of_nhds
  ext j
  fin_cases j
  · exact D.terminal.level
  · simpa using! fact.1
  · simpa using! fact.2

theorem physical_site (D : RegularConeGeometry K a t p) {s : ℝ}
    (hs : s∈physicalSites K a t) :
    K.curve s 0∈Ioo (0:ℝ) 1 ∧ Nonempty (LateralHit K s (K.curve s 0) p) := by
  obtain ⟨u,hu,hit⟩ := hs.2
  have eq : K.curve s= !₂[u,0,0] := by
    rw [hit,D.anchor,D.terminal_point]
    ext j
    fin_cases j <;> simp [edge,PiLp.add_apply,PiLp.smul_apply]
  have coord : K.curve s 0=u := congrArg (fun x : Space => x 0) eq
  rw [coord]
  exact ⟨hu,D.ordinary s hs.1 u hu eq⟩

theorem finite_sites (D : RegularConeGeometry K a t p) :
    ∃ (n : ℕ) (c x : Fin n → ℝ), Function.Injective c ∧
      (∀ j, c j∈physicalSites K a t) ∧
      (∀ s∈physicalSites K a t, ∃ j, c j=s) ∧
      (∀ j, x j∈Ioo (0:ℝ) 1) ∧
      (∀ j, p≠x j) ∧
      Nonempty (∀ j, LateralHit K (c j) (x j) p) := by
  classical
  let S := physicalSites K a t
  letI : Fintype S := (Trefoil.OneHole.Extraction.finite_physicalSites K a t).fintype
  let n := Fintype.card S
  let e : S ≃ Fin n := Fintype.equivFin S
  let c (j : Fin n) : ℝ := (e.symm j).val
  let x (j : Fin n) : ℝ := K.curve (c j) 0
  have member (j : Fin n) : c j∈physicalSites K a t := (e.symm j).property
  have inj : Function.Injective c := by
    intro j k eq
    exact e.symm.injective (Subtype.ext eq)
  have onto : ∀ s∈physicalSites K a t, ∃ j, c j=s := by
    intro s hs
    refine ⟨e ⟨s,hs⟩,?_⟩
    simp [c]
  have hits (j : Fin n) : Nonempty (LateralHit K (c j) (x j) p) :=
    (D.physical_site (member j)).2
  exact ⟨n,c,x,inj,member,onto,fun j => (D.physical_site (member j)).1,
    fun j => D.retained_nonfocal (c j) (member j),⟨fun j => Classical.choice (hits j)⟩⟩

end RegularConeGeometry
end
end Trefoil.Cone
