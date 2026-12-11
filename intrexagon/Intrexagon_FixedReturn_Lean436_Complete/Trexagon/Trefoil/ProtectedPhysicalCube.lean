import TrexagonCompat
import Trefoil.ClassifiedPhysicalCube
import NondevelopableIndexedSites

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {a d : ℝ} {F : WallData K a d}

namespace SimultaneousBoxes
open private elbow_ends elbow_small from NondevelopableComparisonTangle
variable {L U : ℝ} {O : Site (K := K) (a := a) (d := d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

noncomputable def indexedResolution (u : Fin E.m → Bool) : Set Space :=
  B.resolution E (fun j => u (E.returned.symm j))

private theorem return_strand_outside {j : Site (K := K) (a := a) (d := d)}
    (u v : Bool) (z : Time)
    (out : strand (B.data j).model.box 0 1 (elbow 0 (turnMark u) 0) z ∉
      openCylinder (B.data j).model.box 0 1) :
    strand (B.data j).model.box 0 1 (elbow 0 (turnMark u) 0) z =
      strand (B.data j).model.box 0 1 (elbow 0 (turnMark v) 0) z := by
  have atFace : z = 0 ∨ z = 1 := by
    by_contra! h
    have inner : z.val ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne z.property.1 (fun eq => h.1 (Subtype.ext eq.symm)),
       lt_of_le_of_ne z.property.2 (fun eq => h.2 (Subtype.ext eq))⟩
    have sz : ‖turnMark u‖ < 1 := by cases u <;> norm_num [turnMark,norm_div]
    apply out
    refine ⟨slabPoint 0 1 z (elbow 0 (turnMark u) 0 z), ⟨?_, ?_⟩, rfl⟩
    · simpa [slabPoint] using! inner
    · exact mem_ball_zero_iff.mpr (elbow_small (by norm_num) sz (by norm_num) z)
  rcases atFace with rfl | rfl <;> simp only [strand, (elbow_ends ..).1, (elbow_ends ..).2]

theorem resolution_agrees_off_changed_boxes
    (u v : Site (K := K) (a := a) (d := d) → Bool) {x : Space}
    (off : ∀ j, u j ≠ v j → x ∉ openCylinder (B.data j).model.box 0 1) :
    x ∈ B.resolution E u ↔ x ∈ B.resolution E v := by
  have carry (p q : Site (K := K) (a := a) (d := d) → Bool)
      (away : ∀ j, p j ≠ q j → x ∉ openCylinder (B.data j).model.box 0 1)
      (mem : x ∈ B.resolution E p) : x ∈ B.resolution E q := by
    rcases mem with outside | localTrace
    · exact .inl outside
    · obtain ⟨j, first | second⟩ := mem_iUnion.mp localTrace
      · exact .inr (mem_iUnion.mpr ⟨j, .inl first⟩)
      · obtain ⟨z, atX⟩ := second
        refine .inr (mem_iUnion.mpr ⟨j, .inr ⟨z, ?_⟩⟩)
        by_cases same : p j = q j
        · change strand (B.data j).model.box 0 1 (elbow 0 (turnMark (q j)) 0) z = x
          simpa only [same] using! (show strand (B.data j).model.box 0 1 (elbow 0 (turnMark (p j)) 0) z = x from atX)
        · exact (B.return_strand_outside (j := j) (p j) (q j) z
            (fun h => away j same (atX ▸ h))).symm.trans atX
  exact ⟨carry u v off, carry v u (fun j ne => off j ne.symm)⟩

theorem canonical_switch_exterior (i : Fin E.m) {x : Space}
    (off : x ∉ openCylinder (B.data (E.returned i)).model.box 0 1) :
    let color := fun k => F.color (E.returned k).val
    x ∈ B.indexedResolution E (before color (color i) i) ↔
      x ∈ B.indexedResolution E (after color (color i) i) := by
  let color := fun k => F.color (E.returned k).val
  apply B.resolution_agrees_off_changed_boxes E
  intro j changed
  by_cases same : E.returned.symm j = i
  · have eq : j = E.returned i := (E.returned.apply_symm_apply j).symm.trans (congrArg E.returned same)
    exact eq ▸ off
  · exact (changed ((path_flip color i).2.2 _ same)).elim

end SimultaneousBoxes

structure ProtectedCube (F : WallData K a d) where
  L : ℝ
  U : ℝ
  short : U < L + 1
  lower : L ≤ a
  upper : d < U
  rooms : Site (K := K) (a := a) (d := d) → Set Space
  boxes : F.SimultaneousBoxes L U rooms
  index : F.OrderedSites
  protectedCuts : ∀ i : Fin index.m, ∃ᶠ z : Marks in 𝓝 ((a,(index.returned i).val),((index.returned i).val,d)),
    ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
      SphereSeparated (closedArc K z.1.1 z.1.2)
        (closedArc K z.2.1 z.2.2 ∪ ⋃ (j : Site (K := K) (a := a) (d := d))
          (_ : j.val ∈ F.later (index.returned i).val), F.solidBox (boxes.data j))

theorem exists_protected_cube (F : WallData K a d)
    (knotted : ¬ IsUnknot (range K.curve)) (noHex : ¬ HasTrefoilHexagon K) :
    Nonempty F.ProtectedCube := by
  classical
  let S := Site (K := K) (a := a) (d := d)
  obtain ⟨E⟩ := F.ordered_sites
  letI : Fintype S := Fintype.ofEquiv (Fin E.m) E.returned
  choose ε pos cuts using fun i : S => F.protected_private_spheres i.property knotted noHex
  let room (j : S) := ⋂ i : S, if j.val ∈ F.later i.val then ball (K.curve j.val) (ε i) else univ
  have opened (j : S) : IsOpen (room j) := by
    apply isOpen_iInter_of_finite
    intro i
    split_ifs <;> first | exact isOpen_ball | exact isOpen_univ
  have center (j : S) : K.curve j.val ∈ room j := by
    apply mem_iInter.mpr
    intro i
    split_ifs <;> first | exact mem_ball_self (pos i) | trivial
  let g := (a + 1 - d) / 4
  have gp : 0 < g := by dsimp [g]; linarith [F.turn]
  have short : d + g < a - g + 1 := by dsimp [g]; linarith [F.turn]
  obtain ⟨B⟩ := F.simultaneous_boxes short
    (fun j hj => ⟨(sub_lt_self _ gp).trans hj.1.1, hj.1.2.trans (lt_add_of_pos_right _ gp)⟩)
    room opened center
  refine ⟨⟨a-g, d+g, short, (sub_lt_self _ gp).le, lt_add_of_pos_right _ gp, room, B, E, ?_⟩⟩
  intro i
  apply (cuts (E.returned i)).mono
  rintro z ⟨G, cut, W, r, rp, inside, outside⟩
  refine ⟨G, cut, W, r, rp, inside, ?_⟩
  intro x hx
  apply outside
  rcases hx with onArc | inBoxes
  · exact .inl onArc
  · obtain ⟨j, member⟩ := mem_iUnion.mp inBoxes
    obtain ⟨later, hx⟩ := mem_iUnion.mp member
    have inRoom : x ∈ room j := (B.exhaustive j).2.2.2.2.2.1 hx
    have near := mem_iInter.mp inRoom (E.returned i)
    rw [if_pos later] at near
    exact .inr (closedBall_subset_cthickening (mem_image_of_mem K.curve later) _
      (ball_subset_closedBall near))

end
end Trefoil.Nondevelopable.WallData
