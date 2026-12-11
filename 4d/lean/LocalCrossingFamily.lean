import LongResolutionClosure
import KnotRemanence.SmoothCrossingResolution
namespace KnotRemanence.Oriented.Annular
open Set Topology Filter
open scoped ContDiff
noncomputable section
namespace LongCube

/-- Finite smooth delta functions on distinct visit parameters. The user-supplied
neighborhood can be arbitrarily small. All supports share a bounded interval. -/
private theorem visit_bumps {I J : Type*} [Fintype I] [Fintype J]
    (v : J → ℝ) (hv : Function.Injective v) (focus : I → J)
    (U : I → Set ℝ) (hU : ∀ i, U i ∈ 𝓝 (v (focus i))) :
    ∃ (r : ℝ) (b : I → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (b i)) ∧
      (∀ i, b i (v (focus i))=1) ∧ (∀ i j, j ≠ focus i → b i (v j)=0) ∧
      (∀ i t, t ∉ U i → b i t=0) ∧ (∀ i t, r ≤ |t| → b i t=0) := by
  classical
  let r := 1 + ∑ j, |v j|
  have one (i : I) : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f (v (focus i))=1 ∧
      (∀ j, j ≠ focus i → f (v j)=0) ∧ (∀ t, t ∉ U i → f t=0) ∧ ∀ t, r ≤ |t| → f t=0 := by
    let other := (Finset.univ.erase (focus i)).image v
    have outside : v (focus i) ∈ (other : Set ℝ)ᶜ := by simp [other,hv.eq_iff]
    have inside : v (focus i) ∈ Ioo (-r) r := by
      have hb := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset J)) => abs_nonneg (v j))
        (Finset.mem_univ (focus i))
      dsimp [r]; exact abs_lt.mp (by linarith)
    let O := U i ∩ (other : Set ℝ)ᶜ ∩ Ioo (-r) r
    have hO : O ∈ 𝓝 (v (focus i)) := inter_mem (inter_mem (hU i)
      (other.finite_toSet.isClosed.isOpen_compl.mem_nhds outside)) (isOpen_Ioo.mem_nhds inside)
    obtain ⟨f,supp,_,smooth,_,atPoint⟩ := exists_contDiff_tsupport_subset (n := ⊤) hO
    have zeros (t : ℝ) (ht : t ∉ O) : f t = 0 := by
      by_contra nz
      exact ht (supp (subset_tsupport _ (show t ∈ Function.support f from nz)))
    have others (j : J) (hj : j ≠ focus i) : f (v j)=0 := by
      apply zeros
      exact fun h => h.1.2 (Finset.mem_image.mpr ⟨j,by simp [hj],rfl⟩)
    exact ⟨f,smooth,atPoint,others,(fun t ht => zeros t (fun h => ht h.1.1)),
      (fun t ht => zeros t (fun h => (not_lt_of_ge ht) (abs_lt.mpr h.2)))⟩
  choose b hs ha ho hu hr using one
  exact ⟨r,b,hs,ha,ho,hu,hr⟩

/-- Construct the independent crossing switches on an actual base curve.
The corner matching its original over/under data is pointwise the original
curve. A bit only affects the height in its assigned neighborhood. -/
theorem local_resolutions {m : ℕ} (C : LongCube 0) (mark : Fin m ↪ Fin C.count)
    (U : Fin m → Set ℝ) (hU : ∀ i, U i ∈ 𝓝 (C.visit (mark i,false))) :
    ∃ D : LongCube m, ∃ e : Fin C.count ≃ Fin D.count,
      D.p = C.p ∧ (∀ j bit, D.visit (e j,bit) = C.visit (j,bit)) ∧
      (∀ i, e (mark i) = D.mark i) ∧
      D.spatial (fun i => C.bg (mark i)) = C.spatial (zeroCube 0) ∧
      ∀ b b' t, (∀ i, t ∈ U i → b i = b' i) → D.height b t = D.height b' t := by
  classical
  let H := C.height (zeroCube 0)
  let loc := fun i : Fin m => (mark i,false)
  obtain ⟨r,β,smooth,atPoint,other,outside,bounded⟩ := visit_bumps C.visit C.distinct loc U hU
  let gap := fun i : Fin m => H (C.visit (mark i,false)) - H (C.visit (mark i,true))
  let coeff := fun (b : Cube m) (i : Fin m) => if b i = C.bg (mark i) then 0 else -2 * gap i
  let height := fun (b : Cube m) (t : ℝ) => H t + ∑ i, coeff b i * β i t
  have fixedBase (j : Fin C.count) := C.fixed (zeroCube 0) j (by rintro ⟨i,_⟩; exact Fin.elim0 i)
  have second (b : Cube m) (j : Fin C.count) : height b (C.visit (j,true)) = H (C.visit (j,true)) := by
    have away (i : Fin m) : (j,true) ≠ loc i := by simp [loc]
    simp [height,fun i => other i _ (away i)]
  have first (b : Cube m) (i : Fin m) : height b (C.visit (mark i,false)) =
      H (C.visit (mark i,false)) + coeff b i := by
    unfold height
    rw [Finset.sum_eq_single i]
    · rw [show (mark i,false) = loc i from rfl,atPoint,mul_one]
    · intro k _ hki
      rw [other k _ (fun e => hki (mark.injective (congrArg Prod.fst e)).symm),mul_zero]
    · simp
  let D : LongCube m := {
    count := C.count, p := C.p, smooth := C.smooth, regular := C.regular
    visit := C.visit, distinct := C.distinct, paired := C.paired, transverse := C.transverse
    complete := C.complete, mark := mark, height := height, bg := C.bg
    hsmooth := fun b => (C.hsmooth _).add (ContDiff.sum (fun i _ => contDiff_const.mul (smooth i)))
    switched := by
      intro b i
      rw [first,second]
      have Hbase := fixedBase (mark i)
      change (if C.bg (mark i) then H _ < H _ else H _ < H _) at Hbase
      cases hi : b i <;> cases hb : C.bg (mark i) <;> simp [hi,hb,coeff,gap] at * <;> linarith
    fixed := by
      intro b j hj
      have away (i : Fin m) : (j,false) ≠ loc i := fun e => hj ⟨i,(congrArg Prod.fst e).symm⟩
      have eq : height b (C.visit (j,false)) = H (C.visit (j,false)) := by
        simp [height,fun i => other i _ (away i)]
      rw [second,eq]
      exact fixedBase j
    tails := by
      obtain ⟨s,hs⟩ := C.tails
      refine ⟨max r s,fun t ht => ⟨(hs t ((le_max_right ..).trans ht)).1,fun b => ?_⟩⟩
      simp [height,H,(hs t ((le_max_right ..).trans ht)).2,fun i => bounded i t ((le_max_left ..).trans ht)]
  }
  refine ⟨D,Equiv.refl _,rfl,fun _ _ => rfl,fun _ => rfl,?_,?_⟩
  · funext t
    change pullPoint _ _ (height _ t) = pullPoint _ _ (H t)
    simp [D,height,coeff]
  · intro b b' t h
    change H t + _ = H t + _
    apply congrArg (H t + ·)
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t ∈ U i
    · simp [coeff,h i ht]
    · simp [outside i t ht]

#print axioms local_resolutions
end LongCube
end
end KnotRemanence.Oriented.Annular
