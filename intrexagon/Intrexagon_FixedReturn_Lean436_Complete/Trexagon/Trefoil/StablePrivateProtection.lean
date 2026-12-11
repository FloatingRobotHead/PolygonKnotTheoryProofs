import TrexagonCompat
import Trefoil.PrivateSpectatorMotion

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
open private finite_positive_lower from RegularGeneralFinite
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} (F : WallData K a t)

theorem protection_of_nearby_good_cuts {i : ℝ} (hi : i∈physicalSites K a t)
    (free : ¬HasTrefoilHexagon K) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ z : Marks in 𝓝 ((a,i),(i,t)), ∀ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G →
      SphereSeparated (closedArc K z.1.1 z.1.2)
        (closedArc K z.2.1 z.2.2 ∪ cthickening ε (K.curve '' F.later i)) := by
  obtain ⟨ε,pos,safe⟩ := F.nearby_later_clearance hi free
  have finite : (K.curve '' F.later i).Finite :=
    ((finite_physicalSites K a t).subset (fun _ (h : _ ∈ F.later i) => h.1)).image K.curve
  have comp : IsCompact (cthickening ε (K.curve '' F.later i)) :=
    finite.isCompact.cthickening
  refine ⟨ε,pos,?_⟩
  filter_upwards [(continuous_fst.tendsto ((a,i),(i,t))).eventually safe] with z clear
  intro G cut
  have inside : closedArc K z.1.1 z.1.2 ⊆ AlignedCut.sweep (K.curve z.1.1) (closedArc K z.1.1 z.1.2) :=
    fun x hx => ⟨1,by simp,x,hx,by simp⟩
  have empty : AlignedCut.sweep (K.curve z.1.1) ∅=∅ := by ext x; simp [AlignedCut.sweep]
  apply protected_replacements_split cut free (B:=∅) (C:=cthickening ε (K.curve '' F.later i))
    isCompact_empty comp subset_union_left Subset.rfl _ clear (compact_source_loop ..)
    ((compact_source_loop ..).union comp)
    ⟨K.curve z.1.2,Or.inr ⟨0,by simp,by simp [edge]⟩⟩
    (disjoint_union_right.mpr ⟨cut.disjointLoops,clear.mono_left inside⟩)
  rw [empty]; simp

theorem cube_with_stable_protection_on (F : WallData K a t)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K)
    (V : Site (K:=K) (a:=a) (d:=t) → Set ℝ) (op : ∀ j, IsOpen (V j)) (center : ∀ j, j.val∈V j) :
    ∃ (P : F.ProtectedCube) (m : P.RoomMargin),
      (∀ j, IsOpen (P.rooms j) ∧ ∀ s∈Icc P.L P.U, K.curve s∈P.rooms j → s∈V j) ∧ P.L<a ∧ ∀ i,
      ∀ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), ∀ G : GoodCut K,
        PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G →
        SphereSeparated (closedArc K z.1.1 z.1.2)
          (closedArc K z.2.1 z.2.2 ∪ cthickening (m.width i) (K.curve '' F.later (P.site i))) := by
  classical
  let S := Site (K:=K) (a:=a) (d:=t)
  obtain ⟨E⟩ := F.ordered_sites
  letI : Fintype S := Fintype.ofEquiv (Fin E.m) E.returned
  choose ε ep stable using fun j : S => F.protection_of_nearby_good_cuts j.property free
  have cuts (j : S) : ∃ᶠ z : Marks in 𝓝 ((a,j.val),(j.val,t)),
      ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
        SphereSeparated (closedArc K z.1.1 z.1.2)
          (closedArc K z.2.1 z.2.2 ∪ cthickening (ε j) (K.curve '' F.later j.val)) := by
    apply ((F.private_marks j.property (nonplanar_of_knotted K kn)).and_eventually (stable j)).mono
    rintro w ⟨⟨G,cut⟩,near⟩
    exact ⟨G,cut,near G cut⟩
  obtain ⟨d,dp,lower⟩ := finite_positive_lower ε ep
  let m := d/3
  have mp : 0<m := by dsimp [m]; linarith
  let G := (a+1-t)/4
  have gp : 0<G := by dsimp [G]; linarith [F.turn]
  have short : t+G<a-G+1 := by dsimp [G]; linarith [F.turn]
  choose W opened contains localizes using fun j : S => source_isolation_room K short
    (show j.val∈Icc (a-G) (t+G) from ⟨(sub_lt_self _ gp).le.trans j.property.1.1.le,
      j.property.1.2.le.trans (le_add_of_nonneg_right gp.le)⟩) (op j) (center j)
  let room (j : S) := ball (K.curve j.val) m ∩ W j
  obtain ⟨B⟩ := F.simultaneous_boxes short
    (fun j hj => ⟨(sub_lt_self _ gp).trans hj.1.1,hj.1.2.trans (lt_add_of_pos_right _ gp)⟩)
    room (fun j => isOpen_ball.inter (opened j)) (fun j => ⟨mem_ball_self mp,contains j⟩)
  have thick (i j : S) (later : j.val∈F.later i.val) {x : Space} (bx : x∈F.solidBox (B.data j))
      {y : Space} (near : dist y x≤m) : y∈cthickening (ε i) (K.curve '' F.later i.val) := by
    have inner : x∈ball (K.curve j.val) m := ((B.exhaustive j).2.2.2.2.2.1 bx).1
    apply closedBall_subset_cthickening (mem_image_of_mem K.curve later) _
    rw [mem_closedBall]; have bound := mem_ball.mp inner
    have tri := dist_triangle y x (K.curve j.val)
    dsimp [m] at bound near; linarith [lower i]
  have protection (i : Fin E.m) : ∃ᶠ z : Marks in 𝓝 ((a,(E.returned i).val),((E.returned i).val,t)),
      ∃ H : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 H ∧
        SphereSeparated (closedArc K z.1.1 z.1.2)
          (closedArc K z.2.1 z.2.2 ∪ ⋃ (j : S) (_ : j.val∈F.later (E.returned i).val), F.solidBox (B.data j)) := by
    apply (cuts (E.returned i)).mono
    rintro z ⟨H,cut,W,r,rp,ins,out⟩
    refine ⟨H,cut,W,r,rp,ins,?_⟩
    rintro x (ho|boxes)
    · exact out (.inl ho)
    · obtain ⟨j,later,bx⟩ := mem_iUnion₂.mp boxes
      exact out (.inr (thick _ j later bx (by simpa using! mp.le : dist x x≤m)))
  let P : F.ProtectedCube := ⟨a-G,t+G,short,(sub_lt_self _ gp).le,lt_add_of_pos_right _ gp,room,B,E,protection⟩
  let margin : P.RoomMargin := ⟨m,mp,fun i => ε (E.returned i),fun i => ep _,fun i j later x bx y near =>
    thick _ _ later bx near,fun i => cuts (E.returned i)⟩
  exact ⟨P,margin,fun j => ⟨isOpen_ball.inter (opened j),fun s hs h => localizes j s hs h.2⟩,
    sub_lt_self _ gp,fun i => stable (E.returned i)⟩

theorem cube_with_stable_protection (F : WallData K a t)
    (kn : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ (P : F.ProtectedCube) (m : P.RoomMargin), P.L<a ∧ ∀ i,
      ∀ᶠ z : Marks in 𝓝 ((a,P.site i),(P.site i,t)), ∀ G : GoodCut K,
        PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G →
        SphereSeparated (closedArc K z.1.1 z.1.2)
          (closedArc K z.2.1 z.2.2 ∪ cthickening (m.width i) (K.curve '' F.later (P.site i))) := by
  obtain ⟨P,m,_,lo,stable⟩ := F.cube_with_stable_protection_on kn free (fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => mem_univ _)
  exact ⟨P,m,lo,stable⟩

end
end Trefoil.Nondevelopable.WallData
