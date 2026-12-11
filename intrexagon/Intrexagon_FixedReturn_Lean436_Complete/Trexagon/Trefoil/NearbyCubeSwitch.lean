import TrexagonCompat
import Trefoil.CubeCrossingPath
import Trefoil.CommonSurgery

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Metric Filter Tangle OneHole.Extraction.ProofBlocks
open scoped Topology
open private strand_in_disk from CrossingBands
open private exterior_compact from Trefoil.PhysicalRailClosure
open private signed_small from Trefoil.CubeOrdinarySwitch
noncomputable section
variable {K : AnalyticKnot} {a t L U : ℝ} {F : WallData K a t}
local notation "S" => Site (K:=K) (a:=a) (d:=t)
variable {O : Site (K:=K) (a:=a) (d:=t) → Set Space} {B : F.SimultaneousBoxes L U O} {E : F.OrderedSites}
variable {j : Site (K:=K) (a:=a) (d:=t)} (M : B.OrdinaryCubeChart E j)
variable (u : Site (K:=K) (a:=a) (d:=t) → Bool)

private theorem same_end (z : Time) (ends : z.val≤0 ∨ 1≤z.val) (k h : ℝ) : crossingStrand k z=crossingStrand h z := by
  rcases ends with lo|hi
  · obtain rfl : z=0 := Subtype.ext (le_antisymm lo z.property.1)
    apply Complex.ext <;> norm_num [crossingStrand]
  · obtain rfl : z=1 := Subtype.ext (le_antisymm z.property.2 hi)
    apply Complex.ext <;> norm_num [crossingStrand]

theorem OrdinaryCubeChart.passage_exterior {h : ℝ} (small : |h|<1/4) :
    cylinderExterior M.box (M.passage u h)=cylinderExterior M.box (B.resolution E u) := by
  ext p; constructor
  · rintro ⟨member,off⟩; refine ⟨?_,off⟩
    change M.box p∈M.passage u h at member
    rw [OrdinaryCubeChart.passage,railClosure_eq_graphClosure] at member
    rcases member with (⟨q,mem,eq⟩|⟨z,eq⟩)|⟨z,eq⟩
    · exact M.box.injective eq ▸ mem.1
    · rw [←M.box.injective eq]; exact (M.trace u z 0 (by simp)).mpr (.inl rfl)
    · rw [←M.box.injective eq] at off ⊢
      apply (M.trace u z _ (strand_in_disk small z).le).mpr; right
      rcases off with lo|hi|far
      · exact same_end z (.inl lo) _ _
      · exact same_end z (.inr hi) _ _
      · exact (not_lt_of_ge far (strand_in_disk small z)).elim
  · intro mem; exact ⟨.inl ⟨p,mem,rfl⟩,mem.2⟩

theorem OrdinaryCubeChart.passage_trace {h : ℝ} (z : Time) (w : ℂ) (hw : ‖w‖≤1) :
    M.box (z.val,w)∈M.passage u h ↔ w=0 ∨ w=crossingStrand h z := by
  rw [OrdinaryCubeChart.passage,railClosure_eq_graphClosure]
  constructor
  · rintro ((⟨p,⟨member,off⟩,eq⟩|⟨y,eq⟩)|⟨y,eq⟩)
    · rw [M.box.injective eq] at off member
      rcases (M.trace u z w hw).mp member with zero|rfl
      · exact .inl zero
      · right
        rcases off with lo|hi|far
        · exact same_end z (.inl lo) _ _
        · exact same_end z (.inr hi) _ _
        · exact (not_lt_of_ge far (strand_in_disk (signed_small _) z)).elim
    · exact .inl (congrArg Prod.snd (M.box.injective eq)).symm
    · have both := M.box.injective eq
      obtain rfl : y=z := Subtype.ext (congrArg Prod.fst both)
      exact .inr (congrArg Prod.snd both).symm
  · rintro (rfl|rfl)
    · exact .inl (.inr ⟨z,rfl⟩)
    · exact .inr ⟨z,rfl⟩

theorem OrdinaryCubeChart.passage_surgery {h : ℝ} (small : |h|<1/4) :
    bandSmoothing (M.box ∘ chordBand h) (M.passage u h) =
      bandSmoothing (B.switchBand j (u j)) (B.resolution E u) := by
  have sides := fun (p : ℝ × ℂ) (hp : p∈cylinderExterior M.box (B.resolution E u)) => hp.2
  have common := (surgery_on_fixed_exterior M.box _ sides small).trans
    (surgery_on_fixed_exterior M.box _ sides (signed_small (u j))).symm
  change _=bandSmoothing _ (M.passage u (signedElbowHeight (u j))) at common
  rw [M.passage_at_corner u u (fun _ _ => rfl),show M.box ∘ chordBand (signedElbowHeight (u j))=B.switchBand j (u j)
    from funext <| M.material _] at common
  exact common

theorem OrdinaryCubeChart.passage_compact (h : ℝ) : IsCompact (M.passage u h) := by
  unfold OrdinaryCubeChart.passage; rw [railClosure_eq_graphClosure]
  apply IsCompact.union
  · apply IsCompact.union
    · exact (exterior_compact M.box (B.resolution_compact E u)).image M.box.continuous
    · exact isCompact_range (M.box.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  · exact isCompact_range (M.box.continuous.comp (continuous_subtype_val.prodMk (crossingStrand h).continuous))

theorem OrdinaryCubeChart.opposite_samples {s r : ℝ} (neg : s<0) (pos : 0<r) (ls : |s|<1/4) (rs : |r|<1/4)
    (left : IsUnknot (M.passage u s) → Nonempty (TransverseBandSphere M.box s (M.passage u s)))
    (right : IsUnknot (M.passage u r) → Nonempty (TransverseBandSphere M.box r (M.passage u r))) :
    IsUnknot (M.passage u s) ↔ IsUnknot (M.passage u r) := by
  have lm : Relative 0 (crossingStrand s) 0 (halfTurn false) {0,1} := by
    simpa only [decide_eq_false (not_lt_of_ge neg.le)] using! crossing_strand_model ls neg.ne
  have rm : Relative 0 (crossingStrand r) 0 (halfTurn true) {0,1} := by
    simpa only [decide_eq_true pos] using! crossing_strand_model rs pos.ne'
  constructor
  · intro unk; obtain ⟨P⟩ := left unk
    have iso := crossing_on_original_exterior_of_spanning_arc M.box (M.passage_compact u s) P.chart
      neg.ne ls rs lm rm (M.passage_trace u) P.pos P.misses P.spanning P.regular P.transverse
    rw [M.passage_exterior u ls] at iso
    exact iso.symm.trans unk
  · intro unk; obtain ⟨P⟩ := right unk
    have iso := crossing_on_original_exterior_from_positive M.box (M.passage_compact u r) P.chart
      pos.ne' rs ls rm lm (M.passage_trace u) P.pos P.misses P.spanning P.regular P.transverse
    rw [M.passage_exterior u rs] at iso
    exact iso.symm.trans unk

theorem OrdinaryCubeChart.switch_of_nearby_material_spheres (v : S → Bool) (flip : u j≠v j)
    (same : ∀ k, k≠j → u k=v k)
    (geometry : ∀ᶠ h in 𝓝[≠] (0:ℝ), IsUnknot (M.passage u h) →
      Nonempty (PhysicalBandSphereData M.box h (bandSmoothing (B.switchBand j (u j)) (B.resolution E u)))) :
    IsUnknot (B.resolution E u) ↔ IsUnknot (B.resolution E v) := by
  have scale : ∀ᶠ h : ℝ in 𝓝 (0:ℝ), |h|<1/4 := continuous_abs.continuousAt.eventually_lt_const (by norm_num)
  have lo : 𝓝[<] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have hi : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  obtain ⟨s,geomS,smallS,neg⟩ := ((geometry.filter_mono lo).and
    ((scale.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ s : ℝ in 𝓝[<] 0, s<0 from self_mem_nhdsWithin))).exists
  obtain ⟨r,geomR,smallR,pos⟩ := ((geometry.filter_mono hi).and
    ((scale.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin))).exists
  have eq := M.opposite_samples u neg pos smallS smallR
    (fun unk => (physical_sphere_iff_band_sphere (M.passage_surgery u smallS)).mp (geomS unk))
    (fun unk => (physical_sphere_iff_band_sphere (M.passage_surgery u smallR)).mp (geomR unk))
  have transfer {X Y : Set Space} (iso : AmbientIsotopic X Y) : IsUnknot X ↔ IsUnknot Y :=
    ⟨fun unk => iso.symm.trans unk,fun unk => iso.trans unk⟩
  by_cases hu : u j=false
  · have hv : v j=true := by cases h : v j <;> simp_all
    exact (transfer (M.regular_passage u u (fun _ _ => rfl) smallS neg.ne
      ((decide_eq_false (not_lt_of_ge neg.le)).trans hu.symm))).symm.trans
      (eq.trans (transfer (M.regular_passage u v same smallR pos.ne' ((decide_eq_true pos).trans hv.symm))))
  · have lu : u j=true := by cases h : u j <;> simp_all
    have hv : v j=false := by cases h : v j <;> simp_all
    exact (transfer (M.regular_passage u u (fun _ _ => rfl) smallR pos.ne'
      ((decide_eq_true pos).trans lu.symm))).symm.trans
      (eq.symm.trans (transfer (M.regular_passage u v same smallS neg.ne ((decide_eq_false (not_lt_of_ge neg.le)).trans hv.symm))))

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Tangle OneHole.Extraction.ProofBlocks
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

theorem canonical_status_of_nearby_spheres (ab : a<t) (i : Fin P.index.m) :
    let u := before P.color (P.color i) i
    let bits := u ∘ P.index.returned.symm
    let A := P.surgery i u
    ∃ M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i),
      (∀ h : ℝ, |h|<1/4 → bandSmoothing (M.box ∘ chordBand h) (M.passage bits h)=A) ∧
      ((∃ W : Space ≃ₜ Space, ∃ r>0, SeparatedSmoothing W r A) →
       (∀ W : Space ≃ₜ Space, ∀ r>0, SeparatedSmoothing W r A →
         ∀ᶠ h in 𝓝[≠] (0:ℝ), IsUnknot (M.passage bits h) → Nonempty (PhysicalBandSphereData M.box h A)) →
       P.switchStatus i) := by
  dsimp only
  let u := before P.color (P.color i) i
  let v := after P.color (P.color i) i
  let su := u ∘ P.index.returned.symm
  let sv := v ∘ P.index.returned.symm
  let j := P.index.returned i
  have uj : su j=u i := by simp [su,j]
  have vj : sv j=v i := by simp [sv,j]
  have flip : su j≠sv j := by
    rw [uj,vj,show u i=P.color i from (path_flip P.color i).1,
      show v i= !P.color i from (path_flip P.color i).2.1]
    cases P.color i <;> decide
  have away (k) (ne : k≠j) : su k=sv k := by
    apply (path_flip P.color i).2.2
    exact fun e => ne ((P.index.returned.apply_symm_apply k).symm.trans (congrArg P.index.returned e))
  obtain ⟨M⟩ := P.boxes.ordinary_cube_chart P.index ab P.short P.lower P.upper j
  have active : bandSmoothing (P.boxes.switchBand j (su j)) (P.boxes.resolution P.index su)=P.surgery i u := by
    rw [uj]; rfl
  refine ⟨M,fun h small => (M.passage_surgery su small).trans active,?_⟩
  rintro ⟨W,r,rp,split⟩ spheres
  exact M.switch_of_nearby_material_spheres su sv flip away (active.symm ▸ spheres W r rp split)

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
