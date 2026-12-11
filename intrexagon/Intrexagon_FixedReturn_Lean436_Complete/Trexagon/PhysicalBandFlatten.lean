import TrexagonCompat
import CrossingBands
import RegularSourceGraphs

namespace Trefoil.Tangle
open Set
open scoped Topology
noncomputable section

private noncomputable def bandClamp (s : ℝ) : Time :=
  ⟨max 0 (min 1 s),le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

private theorem bandClamp_continuous : Continuous bandClamp :=
  Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _

private theorem bandClamp_of_time (s : Time) : bandClamp s.val=s := by
  apply Subtype.ext
  exact (max_eq_right (le_min zero_le_one s.property.1)).trans (min_eq_right s.property.2)

private theorem strand_nonzero {k : ℝ} (nonzero : k≠0) (z : Time) : crossingStrand k z≠0 := by
  intro eq
  have real := congrArg Complex.re eq
  have imag := congrArg Complex.im eq
  change (1-2*z.val)/2=0 at real
  change k*(1-(1-2*z.val)^2)=0 at imag
  have zero : 1-2*z.val=0 := by linarith
  simp only [zero,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,mul_one] at imag
  exact nonzero imag

noncomputable def bandFlatten (k : ℝ) (nonzero : k≠0) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun v := (v.1,v.2/crossingStrand k (bandClamp v.1))
  invFun v := (v.1,v.2*crossingStrand k (bandClamp v.1))
  left_inv v := by
    refine Prod.ext rfl ?_
    exact div_mul_cancel₀ _ (strand_nonzero nonzero _)
  right_inv v := by
    refine Prod.ext rfl ?_
    exact mul_div_cancel_right₀ _ (strand_nonzero nonzero _)
  continuous_toFun := by
    have hc : Continuous (fun v : ℝ × ℂ => crossingStrand k (bandClamp v.1)) :=
      (crossingStrand k).continuous.comp (bandClamp_continuous.comp continuous_fst)
    have hs : Continuous (fun v : ℝ × ℂ => v.2) := continuous_snd
    have hd := hs.div hc (fun v => strand_nonzero nonzero (bandClamp v.1))
    exact continuous_fst.prodMk hd
  continuous_invFun := by
    have hc : Continuous (fun v : ℝ × ℂ => crossingStrand k (bandClamp v.1)) :=
      (crossingStrand k).continuous.comp (bandClamp_continuous.comp continuous_fst)
    have hs : Continuous (fun v : ℝ × ℂ => v.2) := continuous_snd
    have hm := hs.mul hc
    exact continuous_fst.prodMk hm

theorem bandFlatten_rectangle (k : ℝ) (nonzero : k≠0) (p : Time × Time) :
    bandFlatten k nonzero (chordBand k p)=(p.1.val,(p.2.val:ℂ)) := by
  refine Prod.ext rfl ?_
  change ((p.2.val:ℂ)*crossingStrand k p.1)/crossingStrand k (bandClamp p.1.val)=(p.2.val:ℂ)
  rw [bandClamp_of_time,mul_div_cancel_right₀ _ (strand_nonzero nonzero _)]

theorem bandFlatten_inverse_rectangle (k : ℝ) (nonzero : k≠0) (p : Time × Time) :
    (bandFlatten k nonzero).symm (p.1.val,(p.2.val:ℂ))=chordBand k p := by
  apply (bandFlatten k nonzero).injective
  rw [Homeomorph.apply_symm_apply,bandFlatten_rectangle]

noncomputable def flatBand (p : Time × Time) : Space := !₂[p.1.val,p.2.val,0]

noncomputable def physicalBandFlatten (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (nonzero : k≠0) : Space ≃ₜ Space :=
  ((box.symm.trans (bandFlatten k nonzero)).trans
    (Cone.sourceSlabChart 0 0 1 (by norm_num)).symm)

theorem physicalBandFlatten_rectangle (box : (ℝ × ℂ) ≃ₜ Space)
    (k : ℝ) (nonzero : k≠0) (p : Time × Time) :
    physicalBandFlatten box k nonzero (box (chordBand k p))=flatBand p := by
  change (Cone.sourceSlabChart 0 0 1 (by norm_num)).symm
    (bandFlatten k nonzero (box.symm (box (chordBand k p))))=_
  rw [Homeomorph.symm_apply_apply,bandFlatten_rectangle]
  ext j
  fin_cases j <;> simp [Cone.sourceSlabChart,flatBand]

theorem physicalBandFlatten_inverse_rectangle (box : (ℝ × ℂ) ≃ₜ Space)
    (k : ℝ) (nonzero : k≠0) (p : Time × Time) :
    (physicalBandFlatten box k nonzero).symm (flatBand p)=box (chordBand k p) := by
  apply (physicalBandFlatten box k nonzero).injective
  rw [Homeomorph.apply_symm_apply,physicalBandFlatten_rectangle]

theorem physicalBandFlatten_image (box : (ℝ × ℂ) ≃ₜ Space)
    (k : ℝ) (nonzero : k≠0) (S : Set (Time × Time)) :
    physicalBandFlatten box k nonzero '' ((box ∘ chordBand k) '' S)=flatBand '' S := by
  rw [image_image]
  apply image_congr
  intro p _
  exact physicalBandFlatten_rectangle box k nonzero p

noncomputable def bandBase (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) : Set Space :=
  range (fun z : Time => box (chordBand k (z,0)))

noncomputable def bandPushedBase (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (q : Time) : Set Space :=
  range (fun z : Time => box (chordBand k (z,q))) ∪
    ((fun u : Time => box (chordBand k (0,u))) '' Icc 0 q) ∪
    ((fun u : Time => box (chordBand k (1,u))) '' Icc 0 q)

noncomputable def flatBandBase : Set Space := range (fun z : Time => flatBand (z,0))

noncomputable def flatBandPushedBase (q : Time) : Set Space :=
  range (fun z : Time => flatBand (z,q)) ∪
    ((fun u : Time => flatBand (0,u)) '' Icc 0 q) ∪
    ((fun u : Time => flatBand (1,u)) '' Icc 0 q)

theorem flatten_bandBase (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (nonzero : k≠0) :
    physicalBandFlatten box k nonzero '' bandBase box k=flatBandBase := by
  rw [bandBase,←range_comp]
  apply congrArg range
  funext z
  exact physicalBandFlatten_rectangle box k nonzero (z,0)

theorem flatten_bandPushedBase (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (nonzero : k≠0) (q : Time) :
    physicalBandFlatten box k nonzero '' bandPushedBase box k q=flatBandPushedBase q := by
  simp only [bandPushedBase,flatBandPushedBase,image_union,image_image,←range_comp,
    Function.comp_def,physicalBandFlatten_rectangle]

end
end Trefoil.Tangle

namespace Trefoil
open Set
open scoped Topology
noncomputable section

theorem AmbientIsotopicFixing.conjugate {fixed S T : Set Space}
    (move : AmbientIsotopicFixing fixed S T) (F : Space ≃ₜ Space) :
    AmbientIsotopicFixing (F '' fixed) (F '' S) (F '' T) := by
  obtain ⟨H,forward,inverse,initial,unchanged,last⟩ := move
  let J (t : Time) := (F.symm.trans (H t)).trans F
  refine ⟨J,F.continuous.comp (forward.comp
    (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd))),
    F.continuous.comp (inverse.comp
      (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd))),?_,?_,?_⟩
  · intro x
    change F (H 0 (F.symm x))=x
    rw [initial,F.apply_symm_apply]
  · intro t x hx
    obtain ⟨y,hy,rfl⟩ := hx
    change F (H t (F.symm (F y)))=F y
    rw [F.symm_apply_apply,unchanged t y hy]
  · rw [image_image]
    change (fun x => F (H 1 (F.symm (F x)))) '' S=F '' T
    simp only [F.symm_apply_apply]
    rw [←image_image,last]

theorem AmbientIsotopicFixing.attach_fixed {fixed S T : Set Space}
    (move : AmbientIsotopicFixing fixed S T) :
    AmbientIsotopicFixing fixed (fixed∪S) (fixed∪T) := by
  obtain ⟨H,cf,ci,initial,fix,last⟩ := move
  refine ⟨H,cf,ci,initial,fix,?_⟩
  rw [image_union,last]
  have same : H 1 '' fixed=fixed := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [fix 1 y hy] using! hy
    · intro hx
      exact ⟨x,hx,fix 1 x hx⟩
  rw [same]

end
end Trefoil

namespace Trefoil.Tangle
open Set
noncomputable section

theorem physical_band_push_from_flat
    (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (nonzero : k≠0)
    (q : Time) (outside : Set Space)
    (move : AmbientIsotopicFixing (physicalBandFlatten box k nonzero '' outside)
      flatBandBase (flatBandPushedBase q)) :
    AmbientIsotopicFixing outside (outside∪bandBase box k) (outside∪bandPushedBase box k q) := by
  let F := physicalBandFlatten box k nonzero
  have iso := move.conjugate F.symm
  have invOutside : F.symm '' (F '' outside)=outside := by rw [image_image]; simp
  have invBase : F.symm '' flatBandBase=bandBase box k := by
    rw [←flatten_bandBase box k nonzero,image_image]
    simp [F]
  have invPush : F.symm '' flatBandPushedBase q=bandPushedBase box k q := by
    rw [←flatten_bandPushedBase box k nonzero q,image_image]
    simp [F]
  rw [invOutside,invBase,invPush] at iso
  exact iso.attach_fixed

end
end Trefoil.Tangle
