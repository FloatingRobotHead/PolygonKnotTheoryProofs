import TrexagonCompat
import RegularConeSites

namespace Trefoil.Cone
open Set OneHole OneHole.Extraction
open private Trefoil.OneHole.Extraction.finite_physicalSites from PhysicalEventApproximation
open private Trefoil.Developable.comparison_coefficient from DevelopableHeight
noncomputable section

noncomputable def curvatureLevel (A B C x : ℝ) : ℝ := x+2*(A+B*x)/C

theorem curvatureLevel_coefficient {A B C x : ℝ} (_cn : C≠0) :
    1/(curvatureLevel A B C x-x)=C/(2*(A+B*x)) := by
  simp only [curvatureLevel,add_sub_cancel_left,one_div]
  rw [inv_div]

structure RegularDevelopableGeometry (K : AnalyticKnot) (a t A B C : ℝ) where
  anchor : K.curve a=0
  curvature_nonzero : C≠0
  anchor_nonfocal : A≠0
  terminal_nonfocal : A+B≠0
  terminal : LateralHit K t 1 (curvatureLevel A B C 1)
  ordinary : ∀ s∈Ioo a t, ∀ x∈Ioo (0:ℝ) 1,
    K.curve s= !₂[x,0,0] → Nonempty (LateralHit K s x (curvatureLevel A B C x))
  retained_nonfocal : ∀ s∈physicalSites K a t, A+B*K.curve s 0≠0

namespace RegularDevelopableGeometry
variable {K : AnalyticKnot} {a t A B C : ℝ}

theorem terminal_point (D : RegularDevelopableGeometry K a t A B C) : K.curve t= !₂[1,0,0] := by
  have fact := D.terminal.germ.self_of_nhds
  ext j
  fin_cases j
  · exact D.terminal.level
  · simpa using! fact.1
  · simpa using! fact.2

theorem physical_site (D : RegularDevelopableGeometry K a t A B C) {s : ℝ}
    (hs : s∈physicalSites K a t) :
    K.curve s 0∈Ioo (0:ℝ) 1 ∧
      Nonempty (LateralHit K s (K.curve s 0) (curvatureLevel A B C (K.curve s 0))) := by
  obtain ⟨u,hu,hit⟩ := hs.2
  have eq : K.curve s= !₂[u,0,0] := by
    rw [hit,D.anchor,D.terminal_point]
    ext j
    fin_cases j <;> simp [edge,PiLp.add_apply,PiLp.smul_apply]
  have coord : K.curve s 0=u := congrArg (fun x : Space => x 0) eq
  rw [coord]
  exact ⟨hu,D.ordinary s hs.1 u hu eq⟩

theorem coefficient_nonzero (D : RegularDevelopableGeometry K a t A B C) {s : ℝ}
    (hs : s∈physicalSites K a t) :
    1/(curvatureLevel A B C 1-1)-K.curve s 0/
      (curvatureLevel A B C (K.curve s 0)-K.curve s 0)≠0 := by
  have formula := Trefoil.Developable.comparison_coefficient D.anchor_nonfocal
    D.terminal_nonfocal (D.retained_nonfocal s hs) D.curvature_nonzero (D.physical_site hs).1
  have first := curvatureLevel_coefficient (A:=A) (B:=B) (x:=1) D.curvature_nonzero
  have second := curvatureLevel_coefficient (A:=A) (B:=B) (x:=K.curve s 0) D.curvature_nonzero
  rw [first,div_eq_mul_one_div (K.curve s 0),second]
  simpa only [mul_one] using! formula.2

theorem finite_sites (D : RegularDevelopableGeometry K a t A B C) :
    ∃ (n : ℕ) (c x : Fin n → ℝ), Function.Injective c ∧
      (∀ j, c j∈physicalSites K a t) ∧
      (∀ s∈physicalSites K a t, ∃ j, c j=s) ∧
      (∀ j, x j∈Ioo (0:ℝ) 1) ∧
      (∀ j, 1/(curvatureLevel A B C 1-1)-x j/(curvatureLevel A B C (x j)-x j)≠0) ∧
      Nonempty (∀ j, LateralHit K (c j) (x j) (curvatureLevel A B C (x j))) := by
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
  have hits (j : Fin n) : Nonempty (LateralHit K (c j) (x j) (curvatureLevel A B C (x j))) :=
    (D.physical_site (member j)).2
  exact ⟨n,c,x,inj,member,onto,fun j => (D.physical_site (member j)).1,
    fun j => D.coefficient_nonzero (member j),⟨fun j => Classical.choice (hits j)⟩⟩

end RegularDevelopableGeometry
end
end Trefoil.Cone
