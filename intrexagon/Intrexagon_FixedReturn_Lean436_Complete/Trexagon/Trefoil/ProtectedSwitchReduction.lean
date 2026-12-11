import TrexagonCompat
import Trefoil.PhysicalSwitchSurgery
import TrexagonProofBlocks

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} {F : WallData K a d} (P : F.ProtectedCube)

abbrev site (i : Fin P.index.m) : ℝ := (P.index.returned i).val
abbrev color (i : Fin P.index.m) : Bool := F.color (P.site i)
abbrev resolve (u : Fin P.index.m → Bool) : Set Space := P.boxes.indexedResolution P.index u

theorem site_range : range P.site = physicalSites K a d := by
  apply Subset.antisymm
  · rintro _ ⟨i, rfl⟩
    exact (P.index.returned i).property
  · intro j hj
    refine ⟨P.index.returned.symm ⟨j,hj⟩, ?_⟩
    simp [site]

theorem displaced_site_set (i : Fin P.index.m) :
    P.site '' {j | before P.color (P.color i) i j ≠ P.color i} = F.later (P.site i) :=
  F.canonical_displaced_sites P.site P.site_range P.index.return_order i

noncomputable def surgery (j : Fin P.index.m) (u : Fin P.index.m → Bool) : Set Space :=
  Tangle.bandSmoothing (P.boxes.switchBand (P.index.returned j) (u j)) (P.resolve u)

theorem common_surgery_and_recovery (ab : a<d) (i : Fin P.index.m) :
    let u := before P.color (P.color i) i
    let v := after P.color (P.color i) i
    let A := P.boxes.switchBand (P.index.returned i) (u i)
    let B := P.boxes.switchBand (P.index.returned i) (v i)
    Topology.IsEmbedding A ∧ Topology.IsEmbedding B ∧ P.surgery i u = P.surgery i v ∧
      Tangle.bandSmoothing (A ∘ Prod.swap) (P.surgery i u) = P.resolve u ∧
      Tangle.bandSmoothing (B ∘ Prod.swap) (P.surgery i u) = P.resolve v := by
  let j := P.index.returned i
  let u (k : Site (K := K) (a := a) (d := d)) := before P.color (P.color i) i (P.index.returned.symm k)
  let v (k : Site (K := K) (a := a) (d := d)) := after P.color (P.color i) i (P.index.returned.symm k)
  have outside (k) (h : k≠j) : u k = v k := by
    apply (path_flip P.color i).2.2
    intro eq
    exact h ((P.index.returned.apply_symm_apply k).symm.trans (congrArg P.index.returned eq))
  have same := P.boxes.common_switch_smoothing P.index ab P.short P.lower P.upper u v j outside
  have left := P.boxes.switchBand_recovery P.index ab P.short P.lower P.upper u j
  have right := P.boxes.switchBand_recovery P.index ab P.short P.lower P.upper v j
  dsimp only
  refine ⟨P.boxes.switchBand_embedding _ _,P.boxes.switchBand_embedding _ _,?_,?_,?_⟩
  · simpa only [surgery, resolve, SimultaneousBoxes.indexedResolution, u, v, j, Equiv.symm_apply_apply] using! same
  · simpa only [surgery, resolve, SimultaneousBoxes.indexedResolution, u, j, Equiv.symm_apply_apply] using! left
  · rw [←same] at right
    simpa only [surgery, resolve, SimultaneousBoxes.indexedResolution, u, v, j, Equiv.symm_apply_apply] using! right

theorem protected_inside_agreement (i : Fin P.index.m) :
    ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,d)),
      ∃ (G : GoodCut K) (W : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
        MapsTo W (closedArc K z.1.1 z.1.2) (ball 0 r) ∧
        MapsTo W (closedArc K z.2.1 z.2.2) (closedBall 0 r)ᶜ ∧
        ∀ (u : Fin P.index.m → Bool), u i = P.color i →
          (∀ k, u k ≠ P.color i → P.site k ∈ F.later (P.site i)) →
          ∀ x : Space, ‖W x‖ ≤ r →
            (x ∈ P.surgery i u ↔ x ∈ P.surgery i (fun _ => P.color i)) := by
  apply (P.protectedCuts i).mono
  rintro z ⟨G,cut,W,r,rp,inside,outside⟩
  refine ⟨G,W,r,rp,cut,inside,fun _ hx => outside (.inl hx),?_⟩
  intro u active allowed x hx
  have agrees : x ∈ P.resolve u ↔ x ∈ P.resolve (fun _ => P.color i) := by
    apply P.boxes.resolution_agrees_off_changed_boxes P.index
    intro k changed openBox
    have later := allowed (P.index.returned.symm k) changed
    have sameSite : P.site (P.index.returned.symm k) = k.val := by simp [site]
    rw [sameSite] at later
    obtain ⟨p,⟨axial,radial⟩,pos⟩ := openBox
    have solid : x ∈ F.solidBox (P.boxes.data k) :=
      ⟨p,⟨Ioo_subset_Icc_self axial,ball_subset_closedBall radial⟩,pos⟩
    exact outside (.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨later,solid⟩⟩)) (mem_closedBall_zero_iff.mpr hx)
  change (x ∈ (P.resolve u \ _) ∪ _) ↔ (x ∈ (P.resolve (fun _ => P.color i) \ _) ∪ _)
  simp only [mem_union,mem_diff,active,agrees]

theorem canonical_private_sphere (ab : a<d) (i : Fin P.index.m) :
    let s := P.color i
    let original := P.surgery i (fun _ => s)
    let first := P.surgery i (before P.color s i)
    let second := P.surgery i (after P.color s i)
    ∃ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,d)),
      ∃ (G : GoodCut K) (W : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
        MapsTo W (closedArc K z.1.1 z.1.2) (ball 0 r) ∧
        MapsTo W (closedArc K z.2.1 z.2.2) (closedBall 0 r)ᶜ ∧
        first = second ∧
        (∀ x : Space, ‖W x‖ ≤ r → (x ∈ first ↔ x ∈ original)) ∧
        ((∀ x ∈ original, ‖W x‖ ≠ r) → ∀ x ∈ second, ‖W x‖ ≠ r) := by
  dsimp only
  apply (P.protected_inside_agreement i).mono
  rintro z ⟨G,W,r,rp,cut,inner,outer,edits⟩
  have allowed (k) (changed : before P.color (P.color i) i k ≠ P.color i) :
      P.site k ∈ F.later (P.site i) :=
    P.displaced_site_set i ▸ mem_image_of_mem P.site changed
  have agree := edits _ (path_flip P.color i).1 allowed
  have equal := (P.common_surgery_and_recovery ab i).2.2.1
  refine ⟨G,W,r,rp,cut,inner,outer,equal,agree,?_⟩
  intro misses x hx onSphere
  exact misses x ((agree x onSphere.le).mp (equal.symm ▸ hx)) onSphere

theorem regular_corners {i : ℝ} (loss : LossAtAllScales K a d i) {η : ℝ} (positive : 0 < η) :
    ∃ l r : ℝ, d-η < l ∧ l < d ∧ d < r ∧ r < d+η ∧
      ¬ contact K a l ∧ ¬ contact K a r ∧
      IsUnknot (shortcut K a l) ∧ ¬ IsUnknot (shortcut K a r) ∧
      AmbientIsotopic (shortcut K a l) (P.resolve (fun _ => false)) ∧
      AmbientIsotopic (shortcut K a r) (P.resolve (fun _ => true)) := by
  obtain ⟨E, atScale⟩ := loss 1 one_pos
  have near := P.boxes.uniform_shortcut_comparison P.index loss.in_source_turn.1 P.short P.lower P.upper
  obtain ⟨δ, dp, near⟩ := Metric.mem_nhdsWithin_iff.mp near
  let h := min (min δ η) (min (d-E.L) (E.R-d)) / 2
  have hp : 0 < h := half_pos (lt_min (lt_min dp positive)
    (lt_min (sub_pos.mpr atScale.bracket.2.1) (sub_pos.mpr atScale.bracket.2.2.1)))
  have small : h < min (min δ η) (min (d-E.L) (E.R-d)) := by dsimp [h] at hp ⊢; linarith
  obtain ⟨⟨hd, he⟩, hL, hR⟩ := lt_min_iff.mp small |>.imp lt_min_iff.mp lt_min_iff.mp
  have hleft := atScale.before (d-h) ⟨by linarith, by linarith⟩
  have hright := atScale.after (d+h) ⟨by linarith, by linarith⟩
  have atOffset (x : ℝ) (close : |x| < δ) (nz : x ≠ 0) :
      AmbientIsotopic (shortcut K a (d+x)) (P.resolve (fun _ => decide (0<x))) := by
    apply near
    exact ⟨by simpa [Real.dist_eq] using! close, by simpa using! nz⟩
  refine ⟨d-h, d+h, by linarith, by linarith, by linarith, by linarith,
    hleft.1, hright.1, hleft.2, hright.2, ?_, ?_⟩
  · simpa [sub_eq_add_neg, show ¬0 < -h by linarith] using!
      atOffset (-h) (by simpa [abs_neg, abs_of_pos hp] using! hd) (neg_ne_zero.mpr hp.ne')
  · simpa [hp] using! atOffset h (by simpa [abs_of_pos hp] using! hd) hp.ne'

noncomputable def switchStatus (j : Fin P.index.m) : Prop :=
  IsUnknot (P.resolve (before P.color (P.color j) j)) ↔
    IsUnknot (P.resolve (after P.color (P.color j) j))

theorem exists_changing_switch {i : ℝ} (loss : LossAtAllScales K a d i) :
    ∃ j : Fin P.index.m, ¬ P.switchStatus j := by
  obtain ⟨_, _, _, _, _, _, _, _, left, right, fromLeft, fromRight⟩ :=
    P.regular_corners loss one_pos
  by_contra! same
  exact right (fromRight.trans ((same_status_of_path_flips P.color
    (fun bits => IsUnknot (P.resolve bits)) same).mpr (fromLeft.symm.trans left)))

private theorem flip_corner {n : ℕ} (c : Fin n → Bool) (s : Bool) (k : ℕ) :
    (fun j => !(corner (fun i => !(c i)) (!s) k j)) = corner c s k := by
  funext j
  cases s <;> cases h : c j <;> by_cases b : k ≤ j.val <;> simp [corner, h, b]

theorem status_paths_of_switches {i : ℝ} (loss : LossAtAllScales K a d i)
    (same : ∀ j, P.switchStatus j) : ProofBlocks.NondevelopableStatusPaths K a d := by
  intro η pos
  obtain ⟨l,r,hl,ld,dr,hr,_,_,_,_,left,right⟩ := P.regular_corners loss pos
  refine ⟨l,r,hl,ld,dr,hr,P.index.m,(fun j => !(P.color j)),
    (fun u => P.resolve (fun j => !(u j))),left,right,?_⟩
  intro j
  simpa only [before, after, flip_corner, switchStatus] using! same j

end
end Trefoil.Nondevelopable.WallData.ProtectedCube

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Nondevelopable Chunk9 Chunk9.Integration
noncomputable section

theorem protected_cube_of_classification {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬ IsUnknot (range K.curve)) (noHex : ¬ HasTrefoilHexagon K)
    (selected : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t), Nonempty F.ProtectedCube := by
  obtain ⟨data, rank, _⟩ := nondevelopable_data facts
  obtain ⟨F, _, _⟩ := data.nondevelopable_wallData selected.anchor selected.loss.in_source_turn.2 rank
  exact ⟨F, F.exists_protected_cube knotted noHex⟩

theorem changing_switch_of_classification {K : AnalyticKnot} {a t i : ℝ}
    (knotted : ¬ IsUnknot (range K.curve)) (noHex : ¬ HasTrefoilHexagon K)
    (selected : Selected K a t i) (facts : Facts .nondevelopable K a t i) :
    ∃ (F : WallData K a t) (P : F.ProtectedCube) (j : Fin P.index.m), ¬ P.switchStatus j := by
  obtain ⟨F, ⟨P⟩⟩ := protected_cube_of_classification knotted noHex selected facts
  exact ⟨F, P, P.exists_changing_switch selected.loss⟩

noncomputable def PhysicalSwitchSupply : Prop :=
  ∀ (K : AnalyticKnot) (a t i : ℝ), ¬ IsUnknot (range K.curve) → ¬ HasTrefoilHexagon K →
    Selected K a t i → Facts .nondevelopable K a t i →
    ∃ (F : WallData K a t) (P : F.ProtectedCube), ∀ j, P.switchStatus j

theorem status_supply_of_physical_switches (switches : PhysicalSwitchSupply) :
    NondevelopableStatusSupply := by
  intro K a t i knotted noHex selected _ facts
  obtain ⟨_, P, same⟩ := switches K a t i knotted noHex selected facts
  exact P.status_paths_of_switches selected.loss same

theorem manuscript_of_physical_switches (switches : PhysicalSwitchSupply)
    (stationary : StationaryChartSupply Facts) (focus : MovingFocusComparisonSupply) :
    Trefoil.Manuscript.ManuscriptClaim :=
  manuscript_of_three_comparison_supplies (status_supply_of_physical_switches switches) stationary focus

end
end Trefoil.OneHole.Extraction.ProofBlocks
