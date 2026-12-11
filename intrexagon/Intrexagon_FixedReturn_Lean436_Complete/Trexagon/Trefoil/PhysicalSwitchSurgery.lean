import TrexagonCompat
import Trefoil.ProtectedPhysicalCube
import AlternateWallSurgery

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Filter Metric CylinderGluing Tangle
open scoped Topology
open private elbow_ends elbow_small from NondevelopableComparisonTangle
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : Site (K := K) (a := a) (d := d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)
local notation "S" => Site (K := K) (a := a) (d := d)

private abbrev sourceRail (j : S) : C(Time, ℂ) :=
  elbow ((B.data j).model.first 0) 0 ((B.data j).model.first 1)

private abbrev returnRail (b : Bool) : C(Time, ℂ) := elbow 0 (turnMark b) 0

private theorem source_small (j : S) (z : Time) : ‖B.sourceRail j z‖ < 1 :=
  elbow_small ((B.data j).model.source_inside 0) (by norm_num) ((B.data j).model.source_inside 1) z

private theorem return_small (b : Bool) (z : Time) : ‖returnRail b z‖ < 1 :=
  elbow_small (by norm_num) (by cases b <;> norm_num [turnMark,norm_div]) (by norm_num) z

noncomputable def switchBand (j : S) (b : Bool) (p : Time × Time) : Space :=
  (B.data j).model.box (p.1.val, B.sourceRail j p.1 +
    p.2.val • (returnRail b p.1 - B.sourceRail j p.1))

private theorem rail_diff_ne (j : S) (b : Bool) (z : Time) :
    returnRail b z - B.sourceRail j z ≠ 0 := by
  have h := elbow_crossing b (A := 0) (B := 0)
    (by simpa using! (B.data j).model.first_left) (by simpa using! (B.data j).model.first_right) z
  intro zero
  have atMid := h.1.mp (by rw [show elbow 0 (turnMark b) 0 z -
    elbow ((B.data j).model.first 0) 0 ((B.data j).model.first 1) z = 0 from zero]; rfl)
  have bad := zero.symm.trans (h.2 atMid)
  have nz : turnMark b ≠ 0 := by
    cases b
    · exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)
    · exact div_ne_zero Complex.I_ne_zero (by norm_num)
  exact nz bad.symm

theorem switchBand_embedding (j : S) (b : Bool) : Topology.IsEmbedding (B.switchBand j b) := by
  have cont : Continuous (B.switchBand j b) := by
    apply (B.data j).model.box.continuous.comp
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (((B.sourceRail j).continuous.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).smul
          (((returnRail b).continuous.comp continuous_fst).sub ((B.sourceRail j).continuous.comp continuous_fst))))
  apply (cont.isClosedEmbedding _).isEmbedding
  rintro ⟨z,s⟩ ⟨y,t⟩ eq
  have pair := (B.data j).model.box.injective eq
  have h : z = y := Subtype.ext (congrArg Prod.fst pair)
  subst y
  have coord := congrArg Prod.snd pair
  exact Prod.ext rfl (Subtype.ext (smul_left_injective ℝ (B.rail_diff_ne j b z) (add_left_cancel coord)))

private theorem screen_small (j : S) (b : Bool) (p : Time × Time) :
    ‖B.sourceRail j p.1 + p.2.val • (returnRail b p.1 - B.sourceRail j p.1)‖ < 1 := by
  have cv := convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.mpr (B.source_small j p.1))
    (mem_ball_zero_iff.mpr (return_small b p.1)) (sub_nonneg.mpr p.2.property.2) p.2.property.1
    (show 1-p.2.val+p.2.val=1 by ring)
  rw [show B.sourceRail j p.1 + p.2.val • (returnRail b p.1 - B.sourceRail j p.1) =
    (1-p.2.val) • B.sourceRail j p.1 + p.2.val • returnRail b p.1 by module]
  exact mem_ball_zero_iff.mp cv

private theorem band_solid (j : S) (b : Bool) (p : Time × Time) :
    B.switchBand j b p ∈ F.solidBox (B.data j) := by
  let y : ℂ := B.sourceRail j p.1 + p.2.val • (returnRail b p.1 - B.sourceRail j p.1)
  exact ⟨(p.1.val,y), ⟨p.1.property, mem_closedBall_zero_iff.mpr (B.screen_small j b p).le⟩, rfl⟩

private theorem band_face_of_outside (j : S) (b : Bool) (p : Time × Time)
    (off : B.switchBand j b p ∉ openCylinder (B.data j).model.box 0 1) :
    p.1=0 ∨ p.1=1 := by
  by_contra! none
  apply off
  let y : ℂ := B.sourceRail j p.1 + p.2.val • (returnRail b p.1 - B.sourceRail j p.1)
  refine ⟨(p.1.val,y), ⟨⟨lt_of_le_of_ne p.1.property.1 (fun eq => none.1 (Subtype.ext eq.symm)),
    lt_of_le_of_ne p.1.property.2 (fun eq => none.2 (Subtype.ext eq))⟩,
    mem_ball_zero_iff.mpr (B.screen_small j b p)⟩, rfl⟩

private theorem face_independent (j : S) (b c : Bool) (p : Time × Time) (face : p.1=0 ∨ p.1=1) :
    B.switchBand j b p = B.switchBand j c p := by
  rcases p with ⟨z,t⟩
  change z=0 ∨ z=1 at face
  rcases face with rfl | rfl <;> simp [switchBand, returnRail, (elbow_ends ..).1, (elbow_ends ..).2]

private theorem band_source (j : S) (b : Bool) (z : Time) :
    B.switchBand j b (z,0) = strand (B.data j).model.box 0 1 (B.sourceRail j) z := by
  simp [switchBand, strand, slabPoint]

private theorem band_return (j : S) (b : Bool) (z : Time) :
    B.switchBand j b (z,1) = strand (B.data j).model.box 0 1 (returnRail b) z := by
  simp [switchBand, strand, slabPoint]

private theorem exterior_band_contact (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (j : S) (b : Bool) (p : Time × Time) (k : ExteriorIndex E) (v : Time)
    (eq : B.baseExterior E k v = B.switchBand j b p) :
    p.2=0 ∨ p.2=1 := by
  have ins : B.baseExterior E k v ∈ F.solidBox (B.data j) := eq ▸ B.band_solid j b p
  obtain ⟨C, _, bound⟩ := B.baseExterior_faceMetric E ab short lower upper.le
  have ends : v=0 ∨ v=1 := by
    rcases bound k j v ⟨_,ins⟩ with ⟨e, ok, _, dist⟩ | far
    · simp only [dist_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at dist
      exact (Subtype.ext dist : v=e) ▸ ok
    · simp only [dist_self, mul_zero] at far
      linarith
  obtain ⟨z,face,mark⟩ := (B.baseExterior_boundary_labels E ab short lower upper.le).self_of_nhds k v ends j ins
  have onSource : strand (B.data j).model.box 0 1 (B.sourceRail j) z =
      (B.data j).model.box (z.val, (B.data j).model.first z) := by
    rcases face with rfl | rfl <;> simp [strand,slabPoint,sourceRail,(elbow_ends ..).1,(elbow_ends ..).2]
  have onReturn : strand (B.data j).model.box 0 1 (returnRail b) z = (B.data j).model.box (z.val,0) := by
    rcases face with rfl | rfl <;> simp [strand,slabPoint,returnRail,(elbow_ends ..).1,(elbow_ends ..).2]
  rcases mark with src | ret
  · exact .inl (congrArg Prod.snd ((B.switchBand_embedding j b).injective
      (eq.symm.trans (src.1.trans (onSource.symm.trans (B.band_source j b z).symm)))))
  · exact .inr (congrArg Prod.snd ((B.switchBand_embedding j b).injective
      (eq.symm.trans (ret.1.trans (onReturn.symm.trans (B.band_return j b z).symm)))))

private theorem local_in_own_box (j : S) (b : Bool) {x : Space}
    (hx : x ∈ range (strand (B.data j).model.box 0 1 (B.sourceRail j)) ∪
      range (strand (B.data j).model.box 0 1 (returnRail b))) : x ∈ F.solidBox (B.data j) := by
  rcases hx with ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact B.band_source j b z ▸ B.band_solid j b (z,0)
  · exact B.band_return j b z ▸ B.band_solid j b (z,1)

theorem switchBand_meets (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (u : S → Bool) (j : S) (p : Time × Time) :
    B.switchBand j (u j) p ∈ B.resolution E u ↔ p.2=0 ∨ p.2=1 := by
  constructor
  · rintro (ext | localTrace)
    · obtain ⟨k, ⟨v,eq⟩⟩ := mem_iUnion.mp ext
      exact B.exterior_band_contact E ab short lower upper j (u j) p k v eq
    · obtain ⟨k,hit⟩ := mem_iUnion.mp localTrace
      by_cases same : k=j
      · subst k
        rcases hit with ⟨z,eq⟩ | ⟨z,eq⟩
        · exact .inl (congrArg Prod.snd ((B.switchBand_embedding j (u j)).injective
            (eq.symm.trans (B.band_source j (u j) z).symm)))
        · exact .inr (congrArg Prod.snd ((B.switchBand_embedding j (u j)).injective
            (eq.symm.trans (B.band_return j (u j) z).symm)))
      · exact (disjoint_left.mp (B.disjoint same) (B.local_in_own_box k (u k) hit) (B.band_solid j _ p)).elim
  · rcases p with ⟨z,t⟩
    change t=0 ∨ t=1 → _
    rintro (rfl | rfl)
    · exact .inr (mem_iUnion.mpr ⟨j, .inl ⟨z, (B.band_source j _ z).symm⟩⟩)
    · exact .inr (mem_iUnion.mpr ⟨j, .inr ⟨z, (B.band_return j _ z).symm⟩⟩)

theorem switchBand_recovery (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (u : S → Bool) (j : S) :
    bandSmoothing (B.switchBand j (u j) ∘ Prod.swap)
      (bandSmoothing (B.switchBand j (u j)) (B.resolution E u)) = B.resolution E u :=
  (band_surgery_inverse (B.switchBand_embedding j _).injective
    (B.switchBand_meets E ab short lower upper u j)).2

private theorem active_box_covered (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (u : S → Bool) (j : S) {x : Space} (inside : x ∈ openCylinder (B.data j).model.box 0 1)
    (hx : x ∈ B.resolution E u) : x ∈ range (B.switchBand j (u j)) := by
  rcases hx with ext | localTrace
  · obtain ⟨k,⟨v,rfl⟩⟩ := mem_iUnion.mp ext
    have outside := (B.movingExterior_outside E ab short lower upper).self_of_nhds k v j
    rw [←B.movingEdge_base E k v] at inside
    exact (outside inside).elim
  · obtain ⟨k,hit⟩ := mem_iUnion.mp localTrace
    by_cases same : k=j
    · subst k
      rcases hit with ⟨z,rfl⟩ | ⟨z,rfl⟩
      · exact ⟨(z,0), B.band_source j _ z⟩
      · exact ⟨(z,1), B.band_return j _ z⟩
    · obtain ⟨y,⟨h1,h2⟩,eq⟩ := inside
      have closed : x ∈ F.solidBox (B.data j) :=
        ⟨y, ⟨Ioo_subset_Icc_self h1, ball_subset_closedBall h2⟩, eq⟩
      exact (disjoint_left.mp (B.disjoint same) (B.local_in_own_box k (u k) hit) closed).elim

private theorem smoothing_formula (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (u : S → Bool) (j : S) :
    bandSmoothing (B.switchBand j (u j)) (B.resolution E u) =
      (B.resolution E u \ openCylinder (B.data j).model.box 0 1) ∪
        B.switchBand j false '' {p : Time × Time | p.1=0 ∨ p.1=1} := by
  have caps : B.switchBand j (u j) '' {p : Time × Time | p.1=0 ∨ p.1=1} =
      B.switchBand j false '' {p : Time × Time | p.1=0 ∨ p.1=1} :=
    image_congr (fun p h => B.face_independent j _ _ p h)
  unfold bandSmoothing
  rw [←caps]
  ext x
  constructor
  · rintro (⟨member,off⟩ | face)
    · exact .inl ⟨member, fun inside => off (B.active_box_covered E ab short lower upper u j inside member)⟩
    · exact .inr face
  · rintro (⟨member,off⟩ | face)
    · by_cases onBand : x ∈ range (B.switchBand j (u j))
      · obtain ⟨p,rfl⟩ := onBand
        exact .inr ⟨p,B.band_face_of_outside j _ p off,rfl⟩
      · exact .inl ⟨member,onBand⟩
    · exact .inr face

theorem common_switch_smoothing (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (u v : S → Bool) (j : S) (apart : ∀ k, k ≠ j → u k = v k) :
    bandSmoothing (B.switchBand j (u j)) (B.resolution E u) =
      bandSmoothing (B.switchBand j (v j)) (B.resolution E v) := by
  rw [B.smoothing_formula E ab short lower upper u j, B.smoothing_formula E ab short lower upper v j]
  congr 1
  ext x
  constructor <;> rintro ⟨mem,off⟩
  · exact ⟨(B.resolution_agrees_off_changed_boxes E u v (fun k ne =>
      (show k=j from Classical.byContradiction (fun other => ne (apart k other))) ▸ off)).mp mem,off⟩
  · exact ⟨(B.resolution_agrees_off_changed_boxes E u v (fun k ne =>
      (show k=j from Classical.byContradiction (fun other => ne (apart k other))) ▸ off)).mpr mem,off⟩

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
