import TrexagonCompat
import Trefoil.PhysicalRailClosure

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def graphClosure (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ)) (p q : C(Time,ℂ)) : Set Space :=
  (D '' O ∪ range (fun z : Time => D (z.val,p z))) ∪ range (fun z : Time => D (z.val,q z))

theorem railClosure_eq_graphClosure (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ)) (j : ℝ) :
    railClosure D O j=graphClosure D O 0 (crossingStrand j) := by
  ext x
  simp only [railClosure,graphClosure,mem_union,mem_iUnion,mem_range]
  constructor
  · rintro (h|⟨e,z,eq⟩)
    · exact .inl (.inl h)
    · cases e
      · exact .inl (.inr ⟨z,by simpa [boundaryRail,chordBand] using! eq⟩)
      · exact .inr ⟨z,by simpa [boundaryRail,chordBand] using! eq⟩
  · rintro ((h|⟨z,eq⟩)|⟨z,eq⟩)
    · exact .inl h
    · exact .inr ⟨false,z,by simpa [boundaryRail,chordBand] using! eq⟩
    · exact .inr ⟨true,z,by simpa [boundaryRail,chordBand] using! eq⟩

theorem Relative.ambient_graph_closure {p q P Q : C(Time,ℂ)} (rel : Relative p q P Q {0,1})
    (D : (ℝ × ℂ) ≃ₜ Space) (O : Set (ℝ × ℂ))
    (off : ∀ y∈O, y.1≤0 ∨ 1≤y.1 ∨ 1≤‖y.2‖) :
    AmbientIsotopic (graphClosure D O p q) (graphClosure D O P Q) := by
  obtain ⟨H,level,start,move,side,ends⟩ := rel
  let clip := projIcc (0:ℝ) 1 zero_le_one
  have cc : Continuous clip := (LipschitzWith.projIcc zero_le_one).continuous
  have invlevel (y) : (H.symm y).1=y.1 := (level (H.symm y)).symm.trans (congrArg Prod.fst (H.apply_symm_apply _))
  let extend (F : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ) (t : Time) (y : ℝ × ℂ) :=
    (y.1,(F ((t,clip y.1),y.2)).2)
  have ce (F : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ) :
      Continuous (fun z : Time × (ℝ × ℂ) => extend F z.1 z.2) := by
    dsimp [extend]; fun_prop
  have undo (F : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ) (lv : ∀ y, (F y).1=y.1)
      (t : Time) (y : ℝ × ℂ) : extend F.symm t (extend F t y)=y := by
    refine Prod.ext ?_ ?_
    · rfl
    let x := ((t,clip y.1),y.2)
    have eq : (x.1,(F x).2)=F x := Prod.ext (lv x).symm rfl
    change (F.symm (x.1,(F x).2)).2=x.2
    rw [eq,F.symm_apply_apply]
  let G (t : Time) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := {
    toFun := extend H t
    invFun := extend H.symm t
    left_inv := undo H level t
    right_inv := undo H.symm invlevel t
    continuous_toFun := (ce H).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (ce H.symm).comp (continuous_const.prodMk continuous_id) }
  let A (t : Time) := (D.symm.trans (G t)).trans D
  have onChart (t) (y) : A t (D y)=D (G t y) := by simp [A]
  have cg := (ce H).comp (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd))
  have ig := (ce H.symm).comp (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd))
  refine ⟨A,D.continuous.comp cg,D.continuous.comp ig,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := D.surjective x
    rw [onChart]
    apply congrArg D; refine Prod.ext ?_ ?_
    · rfl
    exact congrArg (fun v : (Time × Time) × ℂ => v.2) (start (clip y.1) y.2)
  · change A 1 '' graphClosure D O p q=graphClosure D O P Q
    have fix (y) (hy : y∈O) : G 1 y=y := by
      refine Prod.ext ?_ ?_
      · rfl
      change (H ((1,clip y.1),y.2)).2=y.2
      have h : H ((1,clip y.1),y.2)=((1,clip y.1),y.2) := by
        rcases off y hy with lo|hi|far
        · apply ends; exact Or.inl (projIcc_of_le_left zero_le_one lo)
        · apply ends; exact Or.inr (mem_singleton_iff.mpr (projIcc_of_right_le zero_le_one hi))
        · exact side _ _ far
      exact congrArg Prod.snd h
    have ex : A 1 '' (D '' O)=D '' O := by
      rw [image_image]; exact image_congr (fun y hy => (onChart 1 y).trans (congrArg D (fix y hy)))
    have rail {a b : C(Time,ℂ)} (act : ∀ z, H ((1,z),a z)=((1,z),b z)) :
        A 1 '' range (fun z : Time => D (z.val,a z))=range (fun z : Time => D (z.val,b z)) := by
      rw [←range_comp]
      apply congrArg range
      funext z
      change A 1 (D (z.val,a z))=_
      rw [onChart]; apply congrArg D; refine Prod.ext ?_ ?_
      · rfl
      change (H ((1,clip z.val),a z)).2=b z
      rw [show clip z.val=z from projIcc_val _ _,act]
    simp only [graphClosure,image_union,ex,rail (fun z => (move z).1),rail (fun z => (move z).2)]

end
end Trefoil.Tangle
