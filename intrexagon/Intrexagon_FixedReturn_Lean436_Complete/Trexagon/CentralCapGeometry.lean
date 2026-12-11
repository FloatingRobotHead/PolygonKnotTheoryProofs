import TrexagonCompat
import CentralAffineCaps
import AsymmetricCapIsotopy

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem left_foot_on_ray (A B : Space) {w r : ℝ} (nz : w≠0) :
    edge A B (w-r)=edge (edge A B w) A (r/w) := by
  ext i
  simp [edge]
  field_simp [nz] <;> ring
theorem right_foot_on_ray (A B : Space) {w r : ℝ} (nz : 1-w≠0) :
    edge A B (w+r)=edge (edge A B w) B (r/(1-w)) := by
  ext i
  simp [edge]
  field_simp [nz] <;> ring
private theorem capTriangle_subset_convex {X A B : Space} {α β : ℝ}
    (ap : 0<α) (bp : 0<β) {W : Set Space} (conv : Convex ℝ W)
    (atX : X∈W) (atA : edge X A α∈W) (atB : edge X B β∈W) :
    capTriangle X A B α β ⊆ W := by
  rintro z ⟨m,n,mp,np,total,rfl⟩
  let w : Fin 3 → ℝ := ![1-(m/α+n/β),m/α,n/β]
  let q : Fin 3 → Space := ![X,edge X A α,edge X B β]
  have mem := conv.sum_mem (t:=Finset.univ) (w:=w) (z:=q)
    (by
      intro i _
      fin_cases i
      · exact sub_nonneg.mpr total
      · exact div_nonneg mp ap.le
      · exact div_nonneg np bp.le)
    (by rw [Fin.sum_univ_three]; dsimp [w]; ring)
    (by
      intro i _
      fin_cases i
      · exact atX
      · exact atA
      · exact atB)
  simp only [Finset.sum_const_zero,Fin.sum_univ_three] at mem
  have eq : w 0 • q 0+w 1 • q 1+w 2 • q 2 = X+m • (A-X)+n • (B-X) := by
    ext i
    simp [w,q,edge]
    field_simp [ap.ne',bp.ne'] <;> ring
  simpa only [eq] using! mem

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def crossingPoint : Space :=
  edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v

theorem central_fraction_bounds :
    C.v∈Ioo (0:ℝ) 1 ∧ C.w∈Ioo (0:ℝ) 1 ∧
    C.radius<C.v ∧ C.radius<C.w ∧ C.radius<1-C.v ∧ C.radius<1-C.w := by
  have lo := C.marks.self_of_nhds (1:Time)
  have hi := C.marks.self_of_nhds (0:Time)
  have sv := C.atEvent.2.1
  have sg := C.atEvent.2.2
  simp only [sv,sg,add_zero,div_one] at lo hi
  norm_num at lo hi
  have pos := C.positive
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩ <;>
    linarith [lo.1.1,lo.2.1.1,hi.1.2,hi.2.1.2]

theorem central_cylinder_convex
    (affine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
      edge (C.box E.b p) (C.box E.b q) t) : Convex ℝ (C.box E.b '' cylinder) := by
  intro x hx y hy a b ap bp ab
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have con : Convex ℝ cylinder := (convex_Icc (0:ℝ) 1).prod (convex_closedBall (0:ℂ) 1)
  refine ⟨a • u+b • v,con hu hv ap bp ab,?_⟩
  have ae : a=1-b := by linarith
  rw [ae,affine]
  rfl

theorem crossingPoint_in_cylinder : C.crossingPoint∈C.box E.b '' cylinder := by
  let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
  have m := (C.marks.self_of_nhds mid).2.2.1
  have eq : C.box E.b ((1/2:ℝ),(0:ℂ))=C.crossingPoint := by
    simpa [mid,C.atEvent.2.1,crossingPoint] using! m
  refine ⟨((1/2:ℝ),(0:ℂ)),?_,eq⟩
  norm_num [cylinder]

theorem central_cap_triangles_in_cylinder
    (affine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
      edge (C.box E.b p) (C.box E.b q) t) :
    capTriangle C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1)
      (C.radius/C.w) (C.radius/C.v) ⊆ C.box E.b '' cylinder ∧
    capTriangle C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)
      (C.radius/(1-C.w)) (C.radius/(1-C.v)) ⊆ C.box E.b '' cylinder := by
  obtain ⟨hv,hw,_,_,_,_⟩ := C.central_fraction_bounds
  have con := C.central_cylinder_convex affine
  have center := C.crossingPoint_in_cylinder
  have feet (e : Bool) :
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
        (C.fixedMark E.b (face e)) ∈ C.box E.b '' cylinder ∧
      edge (K.curve E.a) (K.curve E.b) (C.movingMark E.b (face e))
        ∈ C.box E.b '' cylinder := by
    have m := C.marks.self_of_nhds (face e)
    constructor
    · refine ⟨((face e).val,(0:ℂ)),?_,m.2.2.1⟩
      cases e <;> norm_num [cylinder,face]
    · refine ⟨((face e).val,crossingStrand (C.height E.b) (face e)),?_,m.2.2.2⟩
      cases e <;> norm_num [cylinder,face,crossingStrand,Complex.norm_def]
  have xret : C.crossingPoint=edge (K.curve E.a) (K.curve E.b) C.w := C.crossing
  have left := feet false
  have right := feet true
  have lf : C.fixedMark E.b (face false)=C.v-C.radius := by
    norm_num [fixedMark,face,C.atEvent.2.1]; ring
  have lr : C.movingMark E.b (face false)=C.w-C.radius := by
    norm_num [movingMark,face,C.atEvent.2.2]; ring
  have rf : C.fixedMark E.b (face true)=C.v+C.radius := by
    norm_num [fixedMark,face,C.atEvent.2.1]
  have rr : C.movingMark E.b (face true)=C.w+C.radius := by
    norm_num [movingMark,face,C.atEvent.2.2]
  rw [lf,lr] at left
  rw [rf,rr] at right
  have lfA : edge C.crossingPoint (K.curve E.a) (C.radius/C.w) ∈ C.box E.b '' cylinder := by
    rw [xret,←left_foot_on_ray _ _ hw.1.ne']
    exact left.2
  have lfP : edge C.crossingPoint (K.curve (E.D.cut C.i).1) (C.radius/C.v) ∈ C.box E.b '' cylinder := by
    rw [crossingPoint,←left_foot_on_ray _ _ hv.1.ne']
    exact left.1
  have rtB : edge C.crossingPoint (K.curve E.b) (C.radius/(1-C.w)) ∈ C.box E.b '' cylinder := by
    rw [xret,←right_foot_on_ray _ _ (sub_pos.mpr hw.2).ne']
    exact right.2
  have rtQ : edge C.crossingPoint (K.curve (E.D.cut C.i).2) (C.radius/(1-C.v)) ∈ C.box E.b '' cylinder := by
    rw [crossingPoint,←right_foot_on_ray _ _ (sub_pos.mpr hv.2).ne']
    exact right.1
  exact ⟨capTriangle_subset_convex (div_pos C.positive hw.1) (div_pos C.positive hv.1)
    con center lfA lfP,
    capTriangle_subset_convex (div_pos C.positive (sub_pos.mpr hw.2))
      (div_pos C.positive (sub_pos.mpr hv.2)) con center rtB rtQ⟩

end MarkedCrossingChart
end
end Trefoil.Tangle
