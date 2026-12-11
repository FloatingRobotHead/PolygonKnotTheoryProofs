import TrexagonCompat
import Trefoil.SplitComponentDisk
import SplitBandMarkedContraction

namespace Trefoil
open Set Metric
open scoped Topology
noncomputable section
open private equatorialDisk_compact from Trefoil.SplitComponentDisk

theorem unknot_disk_avoids_point {S : Set Space} (unk : IsUnknot S)
    (sc : IsCompact S) {p : Space} (off : p∉S) :
    ∃ F : Space ≃ₜ Space, F '' S=roundCircle ∧ F p∉equatorialDisk := by
  obtain ⟨H,_,_,_,onto⟩ := unk
  let F := H 1
  change F '' S=roundCircle at onto
  by_cases inside : F p∈equatorialDisk
  · let flat (x : Space) : Space := !₂[x 0,x 1,(0:ℝ)]
    let n : Space := !₂[(0:ℝ),0,1]
    have cf : Continuous flat := by
      apply (PiLp.continuous_toLp 2 (β:=fun _ : Fin 3 => ℝ)).comp
      apply continuous_pi; intro i
      fin_cases i
      · exact (EuclideanSpace.proj 0).continuous
      · exact (EuclideanSpace.proj 1).continuous
      · exact continuous_const
    let h (x : Space) := infDist (flat x) roundCircle
    have ch : Continuous h := (continuous_infDist_pt roundCircle).comp cf
    have flat_add (x : Space) (t : ℝ) : flat (x+t • n)=flat x := by
      ext i; fin_cases i <;> simp [flat,n]
    let J : Space ≃ₜ Space :=
      { toFun := fun x => x+h x • n
        invFun := fun x => x+(-h x) • n
        left_inv := by intro x; dsimp [h]; rw [flat_add]; module
        right_inv := by intro x; dsimp [h]; rw [flat_add]; module
        continuous_toFun := continuous_id.add (ch.smul continuous_const)
        continuous_invFun := continuous_id.add (ch.neg.smul continuous_const) }
    have fixed {x : Space} (hx : x∈roundCircle) : J x=x := by
      obtain ⟨t,rfl⟩ := hx
      have eq : flat (!₂[Real.cos t,Real.sin t,(0:ℝ)])= !₂[Real.cos t,Real.sin t,(0:ℝ)] := by ext i; fin_cases i <;> rfl
      change _ + (infDist (flat _) roundCircle) • n=_
      rw [eq,infDist_zero_of_mem (show !₂[Real.cos t,Real.sin t,(0:ℝ)]∈roundCircle from ⟨t,rfl⟩),zero_smul,add_zero]
    have fp : flat (F p)=F p := by
      ext i; fin_cases i
      · rfl
      · rfl
      · exact inside.1.symm
    have rc : IsClosed roundCircle := onto ▸ (sc.image F.continuous).isClosed
    have nz : F p∉roundCircle := by simpa [←onto] using! off
    have pos : 0<h (F p) := by
      unfold h; rw [fp]
      exact (rc.notMem_iff_infDist_pos (range_nonempty _)).mp nz
    refine ⟨F.trans J,(image_congr (g:=F) (fun x hx => fixed (onto ▸ mem_image_of_mem F hx))).trans onto,?_⟩
    intro hit
    have hz : (F p) 2+h (F p)*1=0 := hit.1
    linarith [inside.1]
  · exact ⟨F,onto,inside⟩

theorem unknot_disk_avoids_charted_convex {S K : Set Space} (unk : IsUnknot S)
    (sc : IsCompact S) (kc : IsCompact K) (clear : Disjoint K S)
    (U : Space ≃ₜ Space) (conv : Convex ℝ (U '' K)) :
    ∃ F : Space ≃ₜ Space, F '' S=roundCircle ∧ Disjoint (F ⁻¹' equatorialDisk) K := by
  rcases K.eq_empty_or_nonempty with rfl|⟨p,pk⟩
  · obtain ⟨H,_,_,_,onto⟩ := unk
    exact ⟨H 1,onto,disjoint_empty _⟩
  obtain ⟨F,onto,off⟩ := unknot_disk_avoids_point unk sc (fun h => disjoint_left.mp clear pk h)
  let V := U.trans (Homeomorph.addRight (-(U p)))
  have vp : V p=0 := by change U p+ -U p=0; simp
  have vc : Convex ℝ (V '' K) := by
    change Convex ℝ ((fun x => U x + -U p) '' K)
    rw [show (fun x => U x + -U p) = (fun x => x + -U p) ∘ U from rfl,image_comp]
    simpa only [add_comm] using! conv.translate (-(U p))
  have zeroK : 0∈V '' K := vp ▸ mem_image_of_mem V pk
  have subset : radial (V '' K) ⊆ V '' K := by
    rintro _ ⟨⟨a,x⟩,⟨ha,hx⟩,rfl⟩
    exact vc.smul_mem_of_zero_mem zeroK hx ha
  have cs : Disjoint (radial (V '' K)) (V '' S) :=
    (Set.disjoint_image_of_injective V.injective clear).mono_left subset
  have sn : S.Nonempty := by
    have : (F '' S).Nonempty := onto.symm ▸ range_nonempty _
    exact this.of_image
  have nb : (F ∘ V.symm) ⁻¹' equatorialDiskᶜ ∈ 𝓝 (0:Space) := by
    apply ((equatorialDisk_compact.isClosed.isOpen_compl).preimage (F.continuous.comp V.symm.continuous)).mem_nhds
    simpa [←vp] using! off
  obtain ⟨d,dp,within⟩ := Metric.mem_nhds_iff.mp nb
  obtain ⟨J,_,_,_,fixed,_,small⟩ := SplitBand.radial_split_preserving_return
    (kc.image V.continuous) (sc.image V.continuous).isClosed ⟨0,zeroK⟩ (sn.image V) cs dp
  let W := V.trans ((J 1).trans (V.symm.trans F))
  refine ⟨W,(image_congr (g:=F) (fun x hx => ?_)).trans onto,disjoint_left.mpr (fun x dx hx => ?_)⟩
  · change F (V.symm (J 1 (V x)))=F x
    rw [fixed 1 _ (mem_image_of_mem V hx),V.symm_apply_apply]
  · exact (within (small (mem_image_of_mem (J 1) (mem_image_of_mem V hx)))) dx

end
end Trefoil
