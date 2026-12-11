import TrexagonCompat
import Trefoil.B07AttachedDisk

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

noncomputable def segmentUnion (v : Space) (Z : Set Space) : Set Space :=
  (fun p : ℝ × Space => edge v p.2 p.1) '' (Icc 0 1 ×ˢ Z)

private theorem segments_contain (v : Space) {Z : Set Space} : Z⊆segmentUnion v Z :=
  fun x hx => ⟨(1,x),⟨⟨zero_le_one,le_rfl⟩,hx⟩,by simp [edge]⟩

private theorem segments_compact (v : Space) {Z : Set Space} (hc : IsCompact Z) :
    IsCompact (segmentUnion v Z) := (isCompact_Icc.prod hc).image (by unfold edge; fun_prop)

private theorem segments_star (v : Space) (Z : Set Space) : StarConvex ℝ v (segmentUnion v Z) := by
  rintro _ ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩ a b ha hb ab
  have h1 : b≤1 := by linarith
  refine ⟨(b*s,x),⟨⟨mul_nonneg hb hs.1,(mul_le_of_le_one_left hs.1 h1).trans hs.2⟩,hx⟩,?_⟩
  change edge v x (b*s)=a • v+b • edge v x s
  rw [show a=1-b by linarith]
  unfold edge; module

private theorem segments_union (v : Space) (Y Z : Set Space) :
    segmentUnion v (Y∪Z)=segmentUnion v Y∪segmentUnion v Z := by
  ext x
  constructor
  · rintro ⟨⟨t,y⟩,⟨ht,hy|hz⟩,eq⟩
    · exact .inl ⟨(t,y),⟨ht,hy⟩,eq⟩
    · exact .inr ⟨(t,y),⟨ht,hz⟩,eq⟩
  · rintro (⟨⟨t,y⟩,⟨ht,hy⟩,eq⟩|⟨⟨t,y⟩,⟨ht,hz⟩,eq⟩)
    · exact ⟨(t,y),⟨ht,.inl hy⟩,eq⟩
    · exact ⟨(t,y),⟨ht,.inr hz⟩,eq⟩

private theorem norm_round {p : Space} (h : p∈roundCircle) : ‖p‖=1 := by
  obtain ⟨t,rfl⟩ := h
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp [Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]

theorem sphere_trace_of_segments (v : Space) {Z : Set Space} (atV : v∈Z)
    (unit : ∀ x∈Z, ‖x‖=1) {y : Space} (sphereY : ‖y‖=1) : y∈segmentUnion v Z ↔ y∈Z := by
  refine ⟨?_,fun hy => segments_contain v hy⟩
  rintro ⟨⟨s,x⟩,⟨hs,hx⟩,rfl⟩
  change s∈Icc (0:ℝ) 1 at hs
  change x∈Z at hx
  change ‖edge v x s‖=1 at sphereY
  change edge v x s∈Z
  rcases eq_or_ne v x with rfl|different
  · simpa [edge,←add_smul] using! atV
  rcases hs.1.eq_or_lt with zero|pos
  · rw [←zero]; simpa [edge] using! atV
  rcases hs.2.eq_or_lt with one|less
  · rw [one]; simpa [edge] using! hx
  have interior := norm_combo_lt_of_ne (unit v atV).le (unit x hx).le different (sub_pos.mpr less) pos
    (show 1-s+s=1 by ring)
  exact (interior.ne sphereY).elim

noncomputable def attachingEdge (J : (ℝ × ℂ) ≃ₜ Space) (e : Bool) : Set Space :=
  range (fun u : Time => J (coord (face e,u)))

private theorem original_component_parts (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (e : Bool) :
    range (A e)=(S ∩ range (A e))∪attachingEdge J e := by
  ext x
  constructor
  · intro hx
    have union : x∈range (A false) ∪ range (A true) := by cases e <;> first | exact Or.inl hx | exact Or.inr hx
    rw [←std.forward_surgery] at union
    rcases union with outside|⟨q,_,rfl⟩
    · exact .inl ⟨outside.1,hx⟩
    · have faceQ := (std.short_sides e q).mp hx
      exact .inr ⟨q.2,congrArg (J ∘ coord) (show (face e,q.2)=q from Prod.ext faceQ.symm rfl)⟩
  · rintro (h|⟨u,rfl⟩)
    · exact h.2
    · exact (std.short_sides e (face e,u)).mpr rfl

theorem round_exterior_trace (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (F : Space ≃ₜ Space) (round : F '' S=roundCircle) (e : Bool) {x : Space} (hx : x∈S) :
    F x∈segmentUnion (F (J ((face e).val,0))) (F '' (S∩range (A e))) ↔ x∈range (A e) := by
  obtain ⟨U,_,sub,near⟩ := rails
  have tipS : J ((face e).val,0)∈S := (near _ (sub (face e,0))).mpr (.inl rfl)
  have tipA : J ((face e).val,0)∈range (A e) := by simpa [coord] using! (std.short_sides e (face e,0)).mpr rfl
  have norm (z) (hz : z∈S) := norm_round (round ▸ mem_image_of_mem F hz)
  have tipMem : F (J ((face e).val,0))∈F '' (S∩range (A e)) := mem_image_of_mem F ⟨tipS,tipA⟩
  have unit (p) (hp : p∈F '' (S∩range (A e))) : ‖p‖=1 := by
    obtain ⟨z,hz,rfl⟩ := hp
    exact norm z hz.1
  refine (sphere_trace_of_segments _ tipMem unit (norm x hx)).trans ?_
  exact F.injective.mem_set_image.trans ⟨And.right,fun h => ⟨hx,h⟩⟩

theorem exists_round_exterior_trace (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J) :
    ∃ F : Space ≃ₜ Space, F '' S=roundCircle ∧ ∀ e, ∀ x∈S,
      F x∈segmentUnion (F (J ((face e).val,0))) (F '' (S∩range (A e))) ↔ x∈range (A e) := by
  obtain ⟨H,_,_,_,round⟩ := std.unknot
  exact ⟨H 1,round,fun e _ hx => round_exterior_trace J std rails (H 1) round e hx⟩

theorem span_from_cap_clearance (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (F : Space ≃ₜ Space) (round : F '' S=roundCircle)
    (outerCap : Disjoint (segmentUnion (F (J ((face i).val,0))) (F '' (S∩range (A i))))
      (F '' attachingEdge J (!i)))
    (innerCap : Disjoint (segmentUnion (F (J ((face i).val,0))) (F '' attachingEdge J i))
      (F '' (range (A (!i)) ∪ (fun z : Time => J (z.val,0)) '' {z | z≠face i}))) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧ Nonempty (Span (J ∘ coord) V r) := by
  classical
  let v := F (J ((face i).val,0))
  let K := segmentUnion v (F '' range (A i))
  have all : K=segmentUnion v (F '' (S∩range (A i)))∪segmentUnion v (F '' attachingEdge J i) := by
    change segmentUnion v (F '' range (A i))=_
    conv_lhs => rw [original_component_parts J std i,image_union,segments_union]
  have distinct : Disjoint (range (A i)) (range (A (!i))) := by cases i <;> first | exact std.circles_disjoint | exact std.circles_disjoint.symm
  obtain ⟨U,op,sub,lines⟩ := rails
  have tr := fun {x : Space} (hx : x∈S) => round_exterior_trace J std ⟨U,op,sub,lines⟩ F round i hx
  apply span_of_attached_star_convex_set J std F K (segments_compact v ((isCompact_range (std.circles_embedded i).continuous).image F.continuous))
    (segments_star v _) (fun _ h => segments_contain v (mem_image_of_mem F h))
  · intro x hx hit
    rw [all] at hit
    rcases hit with extHit|capHit
    · obtain outside|foot := (original_component_parts J std (!i)) ▸ hx
      · exact disjoint_left.mp distinct ((tr outside.1).mp extHit) hx
      · exact disjoint_left.mp outerCap extHit (mem_image_of_mem _ foot)
    · exact disjoint_left.mp innerCap capHit (mem_image_of_mem _ (.inl hx))
  · intro z hit
    rw [all] at hit
    by_contra off
    rcases hit with extHit|capHit
    · have hz : J (z.val,0)∈S := (lines _ (sub (z,0))).mpr (.inl rfl)
      have inc := (tr hz).mp extHit
      exact off ((std.short_sides i (z,0)).mp (by simpa [coord] using! inc))
    · exact disjoint_left.mp innerCap capHit (mem_image_of_mem _ (.inr ⟨z,off,rfl⟩))

end
end TrexagonTransfer
