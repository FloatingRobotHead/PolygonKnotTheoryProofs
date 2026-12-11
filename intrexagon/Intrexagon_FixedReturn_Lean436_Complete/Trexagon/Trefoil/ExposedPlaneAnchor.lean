import TrexagonCompat
import Trefoil.PlanesThroughAnchor
import Trefoil.FiniteSweep

namespace Trefoil.OneHole.Extraction
open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

private theorem center_avoiding_null_normals (K : AnalyticKnot) (B : Set ℝ) (null : volume B=0) :
    ∃ c : Space, ∀ t∈B, ⟪K.curve t-c,deriv K.curve t⟫≠0 := by
  let q := K.curve
  let v := deriv K.curve
  classical
  let solve (i : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ :=
    q p.1 i+((q p.1 (i+1)-p.2.1)*v p.1 (i+1)+(q p.1 (i+2)-p.2.2)*v p.1 (i+2))/v p.1 i
  let coord (i j : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ :=
    if j=i then solve i p else if j=i+1 then p.2.1 else p.2.2
  let chart (i : Fin 3) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (coord i 0 p,coord i 1 p,coord i 2 p)
  let domain (i : Fin 3) := (B ×ˢ (univ : Set (ℝ × ℝ))) ∩ {p | v p.1 i≠0}
  have small (i : Fin 3) : volume (domain i)=0 := by
    apply measure_mono_null inter_subset_left
    rw [Measure.volume_eq_prod,Measure.prod_prod,null,zero_mul]
  have smooth (i : Fin 3) : DifferentiableOn ℝ (chart i) (domain i) := by
    intro p hp
    have a (j : Fin 3) : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => q z.1 j) p :=
      (K.coordAt j p.1).differentiableAt.comp p differentiableAt_fst
    have b (j : Fin 3) : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => v z.1 j) p :=
      ((EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt.comp p.1 (K.analytic p.1 trivial).deriv.differentiableAt).comp p differentiableAt_fst
    have dj : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => (q z.1 (i+1)-z.2.1)*v z.1 (i+1)) p :=
      ((a (i+1)).sub differentiableAt_snd.fst).mul (b (i+1))
    have dk : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => (q z.1 (i+2)-z.2.2)*v z.1 (i+2)) p :=
      ((a (i+2)).sub differentiableAt_snd.snd).mul (b (i+2))
    have nz : v p.1 i≠0 := hp.2
    have dinv := (hasDerivAt_inv nz).differentiableAt.comp p (b i)
    have solved : DifferentiableAt ℝ (solve i) p := by
      simpa only [solve,div_eq_mul_inv] using! (a i).add ((dj.add dk).mul dinv)

    have c (j : Fin 3) : DifferentiableAt ℝ (coord i j) p := by
      by_cases ij : j=i
      · simpa only [coord,if_pos ij] using! solved
      by_cases jn : j=i+1
      · simpa only [coord,if_neg ij,if_pos jn] using! (differentiableAt_snd.fst : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => z.2.1) p)
      · simpa only [coord,if_neg ij,if_neg jn] using! (differentiableAt_snd.snd : DifferentiableAt ℝ (fun z : ℝ × ℝ × ℝ => z.2.2) p)
    exact ((c 0).prodMk ((c 1).prodMk (c 2))).differentiableWithinAt
  letI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  letI : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have none : ∀ᵐ y : ℝ × ℝ × ℝ, y∉⋃ i, chart i '' domain i := by
    rw [ae_iff]; simpa only [Classical.not_not,setOf_mem_eq] using! measure_iUnion_null (fun i => addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (smooth i) (small i))
  obtain ⟨y,avoid⟩ := none.exists
  let c : Space := !₂[y.1,y.2.1,y.2.2]
  refine ⟨c,?_⟩
  intro t ht eq
  obtain ⟨i,vi⟩ : ∃ i, v t i≠0 := by
    exact Classical.not_forall.mp (fun (h : ∀ j : Fin 3, v t j=0) => K.regular t (by ext j; exact h j))
  let p : ℝ × ℝ × ℝ := (t,c (i+1),c (i+2))
  have orth : (q t 0-c 0)*v t 0+(q t 1-c 1)*v t 1+(q t 2-c 2)*v t 2=0 := by
    simpa only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,PiLp.sub_apply,mul_comm,add_assoc] using! eq
  have cyclic : (q t i-c i)*v t i+(q t (i+1)-c (i+1))*v t (i+1)+(q t (i+2)-c (i+2))*v t (i+2)=0 := by
    fin_cases i <;> dsimp <;> linarith only [orth]
  have atI : solve i p=c i := by
    change q t i+((q t (i+1)-c (i+1))*v t (i+1)+(q t (i+2)-c (i+2))*v t (i+2))/v t i=c i
    field_simp [vi]; linarith only [cyclic]
  have values (j : Fin 3) : coord i j p=c j := by
    by_cases ji : j=i
    · subst j; simpa [coord] using! atI
    by_cases jn : j=i+1
    · simp only [coord,if_neg ji,if_pos jn]; exact congrArg c jn.symm
    have jk : j=i+2 := by fin_cases i <;> fin_cases j <;> first | rfl | contradiction
    simp only [coord,if_neg ji,if_neg jn]; exact congrArg c jk.symm
  apply avoid
  exact mem_iUnion.mpr ⟨i,p,⟨⟨ht,trivial⟩,vi⟩,Prod.ext (values 0) (Prod.ext (values 1) (values 2))⟩

theorem anchor_choice_of_null (K : AnalyticKnot) {B : Set ℝ} (null : volume B=0) : AnchorChoice K B := by
  intro S count
  obtain ⟨c,avoid⟩ := center_avoiding_null_normals K (B∪S) (measure_union_null null (count.measure_zero volume))
  obtain ⟨a,ha,out,ex⟩ := exposed_anchor_of_center K (B∪S) c avoid
  exact ⟨a,ha,fun h => out (.inl h),fun h => out (.inr h),ex⟩

theorem good_plane_anchor_choice (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    AnchorChoice K {a | a∈Icc (0:ℝ) 1 ∧ ¬GoodPlaneAnchor K a} := by
  apply anchor_choice_of_null
  simpa [ae_iff,and_assoc] using! almost_every_good_plane_anchor K np

end
end Trefoil.OneHole.Extraction
