import TrexagonCompat
import Trefoil.PrivateSpectatorCuts

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t}
local notation "S" => Site (K:=K) (a:=a) (d:=t)
variable {L U : ℝ} {O : Site (K:=K) (a:=a) (d:=t) → Set Space} (B : F.SimultaneousBoxes L U O)

private theorem image_of_graph_eq {X Y Z : Type*} (h : Y → Z) {p : X → Y} {q : X → Z}
    (eq : ∀ x, h (p x)=q x) : h '' range p = range q := by
  rw [←range_comp,show h ∘ p=q from funext eq]

structure SimultaneousBoxes.PrivateMotion (i : S) (z : Marks) where
  data : ∀ j : {j : S // j≠i}, (B.data j.val).ChordAt (spectatorEnds (F:=F) i j.val z) (F.color i)
  map : Time → Space ≃ₜ Space
  continuous_map : Continuous (fun p : Time × Space => map p.1 p.2)
  continuous_inv : Continuous (fun p : Time × Space => (map p.1).symm p.2)
  initial : ∀ x, map 0 x=x
  fixed : ∀ τ x, (∀ j : S, j≠i → x∉openCylinder (B.data j).model.box 0 1) → map τ x=x
  solid : ∀ τ j x, map τ x∈F.solidBox (B.data j) ↔ x∈F.solidBox (B.data j)
  source : ∀ (j : {j : S // j≠i}) (v : Time),
    map 1 (K.curve ((B.data j.val).model.source v)) =
      strand (B.data j.val).model.box 0 1 (elbow ((B.data j.val).model.first 0) 0 ((B.data j.val).model.first 1)) v
  chord : ∀ (j : {j : S // j≠i}) (v : Time),
    let e := spectatorEnds (F:=F) i j.val z
    map 1 (edge e.1 e.2 ((B.data j.val).fractionAt e v)) =
      strand (B.data j.val).model.box 0 1 (elbow ((data j).screen 0) (turnMark (F.color i)) ((data j).screen 1)) v

theorem SimultaneousBoxes.private_motion_of_sections (i : S) (z : Marks)
    (sections : ∀ j : S, j≠i → Nonempty ((B.data j).ChordAt (spectatorEnds (F:=F) i j z) (F.color i))) :
    Nonempty (B.PrivateMotion i z) := by
  classical
  letI : Fintype S := Fintype.ofEquiv _ F.ordered_sites.some.returned
  let I := {j : S // j≠i}
  let D (j : I) := B.data j.val
  let C (j : I) := (sections j.val j.property).some
  choose move cf ci start fix marks using fun j : I =>
    relative_spatial_motion (D j).model.box (zero_lt_one : (0:ℝ)<1) _ _ _ _ (C j).crossing
  have subset (j : S) : openCylinder (B.data j).model.box 0 1 ⊆ F.solidBox (B.data j) :=
    image_mono (prod_mono Ioo_subset_Icc_self ball_subset_closedBall)
  have support (j : I) (τ : Time) (x : Space) (out : x∉F.solidBox (D j)) : move j τ x=x :=
    fix j τ x (fun hx => out (subset j.val hx))
  obtain ⟨H,hc,hi,startH,on_solid,on_fixed⟩ := finite_disjoint_motions (fun j : I => F.solidBox (D j))
    (fun _ _ ne => B.disjoint (fun eq => ne (Subtype.ext eq))) move cf ci start support
  have fixed (τ : Time) (x : Space) (out : ∀ j : S, j≠i → x∉openCylinder (B.data j).model.box 0 1) :=
    on_fixed τ x (fun j => fix j τ x (out j.val j.property))
  have own (τ : Time) (j : S) (x : Space) (hx : x∈F.solidBox (B.data j)) :
      H τ x∈F.solidBox (B.data j) := by
    by_cases eq : j=i
    · subst j
      rw [fixed τ x (fun k ne h => disjoint_left.mp (B.disjoint ne) (subset k h) hx)]
      exact hx
    · let k : I := ⟨j,eq⟩
      rw [on_solid k τ x hx]
      by_contra out
      exact out (((move k τ).injective (support k τ (move k τ x) out)).symm ▸ hx)
  have solid (τ : Time) (j : S) (x : Space) : H τ x∈F.solidBox (B.data j) ↔ x∈F.solidBox (B.data j) := by
    refine ⟨?_,own τ j x⟩
    intro hit
    by_contra outside
    by_cases touched : ∃ k : S, k≠i ∧ x∈openCylinder (B.data k).model.box 0 1
    · obtain ⟨k,_,hx⟩ := touched
      exact disjoint_left.mp (B.disjoint (show k≠j from fun g => outside (g ▸ subset k hx)))
        (own τ k x (subset k hx)) hit
    · exact outside ((fixed τ x (fun k ne hx => touched ⟨k,ne,hx⟩)) ▸ hit)
  have material (j : I) (u : Time) (p : C(Time,ℂ)) (hp : ‖p u‖≤1) :
      H 1 ((D j).model.box (u.val,p u)) = move j 1 ((D j).model.box (u.val,p u)) :=
    on_solid j 1 _ ⟨(u.val,p u),⟨u.property,mem_closedBall_zero_iff.mpr hp⟩,rfl⟩
  refine ⟨⟨C,H,hc,hi,startH,fixed,solid,?_,?_⟩⟩
  · intro j v
    rw [←(D j).model.source_eq v,material j v _ ((D j).model.source_inside v).le]
    simpa [strand,slabPoint,D] using! (marks j v).1
  · intro j v
    dsimp only
    rw [←(C j).marks v,material j v _ ((C j).inside v).le]
    simpa [strand,slabPoint,D] using! (marks j v).2

namespace SimultaneousBoxes.PrivateMotion
variable {B} {i : Site (K:=K) (a:=a) (d:=t)} {z : Marks} (T : B.PrivateMotion i z)

theorem image_inter_solid (τ : Time) (j : Site (K:=K) (a:=a) (d:=t)) (A : Set Space) :
    (T.map τ '' A) ∩ F.solidBox (B.data j) = T.map τ '' (A ∩ F.solidBox (B.data j)) := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,box⟩
    exact ⟨y,⟨hy,(T.solid τ _ y).mp box⟩,rfl⟩
  · rintro ⟨y,⟨hy,box⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(T.solid τ _ y).mpr box⟩

theorem chord_trace (j : {j : S // j≠i}) :
    let D := B.data j.val
    let e := spectatorEnds (F:=F) i j.val z
    (T.map 1 '' (edge e.1 e.2 '' Icc (0:ℝ) 1)) ∩ F.solidBox D =
      range (strand D.model.box 0 1 (elbow ((T.data j).screen 0) (turnMark (F.color i)) ((T.data j).screen 1))) := by
  dsimp only
  rw [T.image_inter_solid]
  rw [(T.data j).trace]
  exact image_of_graph_eq _ (fun v => (congrArg (T.map 1) ((T.data j).marks v)).trans (T.chord j v))

end SimultaneousBoxes.PrivateMotion
end
end Trefoil.Nondevelopable.WallData
