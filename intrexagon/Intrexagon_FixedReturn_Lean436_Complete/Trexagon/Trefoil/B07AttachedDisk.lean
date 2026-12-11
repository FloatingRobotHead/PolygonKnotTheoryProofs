import TrexagonCompat
import Trefoil.B07MarkedCompression
import Trefoil.B07PhysicalConclusion
import Trefoil.BandDiskSphere

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
open private packed_axis_norm from Trefoil.RecenteredRailHit

theorem span_of_one_rail_hit (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (W : Space ≃ₜ Space) {r : ℝ}
    (labels : ∀ e, range (A e)⊆side W r i e) (c : Time)
    (one : ∀ z∈Icc (0:ℝ) 1, ‖W (J (z,0))‖=r ↔ z=c.val) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e)⊆side V q i e) ∧ Nonempty (Span (J ∘ coord) V q) := by
  have compact (e) := isCompact_range (std.circles_embedded e).continuous
  have tips (e) : J ((face e).val,0)∈range (A e) := by
    simpa [coord] using! (std.short_sides e (face e,0)).mpr rfl
  obtain ⟨V,d,s,L,_,hs,lab,only,der,t⟩ := regularize_labelled_rail J W (fun e => range (A e)) i c compact labels tips one
  let T := range (A false) ∪ range (A true)
  have member (e) {x} (hx : x∈range (A e)) : x∈T := by cases e <;> first | exact Or.inl hx | exact Or.inr hx
  have clear (z u v : Time) (h : J (coord (z,u))∈T) : V (J (coord (z,v)))∉sphere 0 d := by
    have keep (e) (hx : J (coord (z,u))∈range (A e)) := side_misses
      (lab e ((std.short_sides e (z,v)).mpr ((std.short_sides e (z,u)).mp hx)))
    exact h.elim (keep false) (keep true)
  obtain ⟨H,P,_,fix,_,_⟩ := standard_span_of_transverse_rail J V
    ((compact false).union (compact true)).isClosed ⟨A false 0,.inl (mem_range_self _)⟩ hs clear only der t
  refine ⟨H,d,?_,⟨P⟩⟩
  intro e x hx
  have keep := fix (member e hx)
  have old := lab e hx
  unfold side at old ⊢
  split_ifs at old ⊢ <;> simpa only [mem_preimage,keep] using! old

private theorem small_ball_at_zero (L : Space ≃ₜ Space) {r : ℝ} (acts : L 0=0) (rp : 0<r) :
    ∃ ε>0, MapsTo L (ball (0:Space) ε) (ball 0 r) := by
  obtain ⟨d,dp,small⟩ := Metric.continuousAt_iff.mp (L.continuous.continuousAt (x:=(0:Space))) r rp
  refine ⟨d,dp,fun x hx => ?_⟩
  rw [←acts]
  exact small (mem_ball.mp hx)

set_option maxHeartbeats 600000 in

theorem span_of_attached_star_convex_set (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (F : Space ≃ₜ Space) (K : Set Space)
    (compact : IsCompact K) (star : StarConvex ℝ (F (J ((face i).val,0))) K) (inside : MapsTo F (range (A i)) K)
    (apart : ∀ x∈range (A (!i)), F x∉K)
    (contact : ∀ z : Time, F (J (z.val,0))∈K → z=face i) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧ Nonempty (Span (J ∘ coord) V r) := by
  let z0 := face i
  let tip := J (z0.val,0)
  let rail (z : Time) := J (z.val,0)
  have cr : Continuous rail := J.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  have atTip : tip∈range (A i) := by simpa [tip,z0,coord] using! (std.short_sides i (face i,0)).mpr rfl
  let shift := Homeomorph.addRight (-(F tip))
  let G := F.trans shift
  let K' := shift '' K
  have zero : G tip=0 := by change F tip+ -F tip=0; simp
  have imageK (x) : G x∈K' ↔ F x∈K := shift.injective.mem_set_image
  have radial (x) (hx : x∈K') (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : t • x∈K' := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨(1-t) • F tip+t • y,star hy (sub_nonneg.mpr ht.2) ht.1 (by ring),?_⟩
    change ((1-t) • F tip+t • y) + -(F tip)=t • (y + -(F tip))
    module
  let T := range (A (!i)) ∪ range rail
  have ct : IsCompact T := (isCompact_range (std.circles_embedded (!i)).continuous).union (isCompact_range cr)
  have meet (x) (hx : x∈K') (ht : x∈G '' T) : x=0 := by
    obtain ⟨y,other|line,rfl⟩ := ht
    · exact (apart y other ((imageK y).mp hx)).elim
    · obtain ⟨z,rfl⟩ := line
      exact (contact z ((imageK _).mp hx)) ▸ zero
  let E := J.symm.trans ((Homeomorph.subRight ((z0.val,0):ℝ × ℂ)).trans packLinear.toHomeomorph)
  have coords (p : ℝ × ℂ) : E (J p)=Planar.pack (p.1-z0.val) p.2 := by simp [E]
  have base : E tip=0 := by rw [show E tip=Planar.pack (z0.val-z0.val) 0 from coords _]; ext j; fin_cases j <;> simp
  have away : (0:Space)∉E '' range (A (!i)) := by
    rintro ⟨x,hx,h⟩
    exact apart x hx (E.injective (h.trans base.symm) ▸ inside atTip)
  obtain ⟨δ,dp,room⟩ := Metric.mem_nhds_iff.mp
    (((isCompact_range (std.circles_embedded (!i)).continuous).image E.continuous).isClosed.isOpen_compl.mem_nhds away)
  let r := min δ 1 / 2
  have rp : 0<r := half_pos (lt_min dp zero_lt_one)
  have small : r<min δ 1 := half_lt_self (lt_min dp zero_lt_one)
  have rd := small.trans_le (min_le_left δ 1)
  have r1 := small.trans_le (min_le_right δ 1)
  let L := G.symm.trans E
  have origin : L 0=0 := by calc L 0 = L (G tip) := congrArg L zero.symm
                            _ = E tip := congrArg E (G.symm_apply_apply tip)
                            _ = 0 := base
  obtain ⟨ε,ep,toBall⟩ := small_ball_at_zero L origin rp
  have tn : (G '' T).Nonempty := ⟨G (rail 0),mem_image_of_mem G (.inr (mem_range_self 0))⟩
  obtain ⟨H,squeeze,fix⟩ := compress_with_fixed_attachment (compact.image shift.continuous)
    radial (ct.image G.continuous).isClosed
    tn meet ep
  let W := G.trans (H.trans L)
  have keep (x) (hx : x∈T) : W x=E x := by
    change E (G.symm (H (G x)))=_
    rw [show H (G x)=G x from fix (mem_image_of_mem _ hx),G.symm_apply_apply]
  have inner {x} (hx : x∈range (A i)) : W x∈ball 0 r := by
    exact toBall (squeeze ((imageK x).mpr (inside hx)))
  have outer {x} (hx : x∈range (A (!i))) : W x∉closedBall 0 r := by
    rw [keep x (.inl hx)]
    intro h
    exact room (closedBall_subset_ball rd h) (mem_image_of_mem E hx)
  have lab (e) : range (A e)⊆side W r i e := by
    intro x hx
    by_cases eq : e=i
    · subst e; simpa only [side,if_true,mem_preimage] using! inner hx
    · have flip : e=(!i) := by cases e <;> cases i <;> simp_all
      simpa only [side,if_neg eq,mem_preimage,mem_compl_iff] using! outer (flip ▸ hx)
  let c : Time := if i then ⟨r,rp.le,r1.le⟩ else ⟨1-r,by constructor <;> linarith⟩
  apply span_of_one_rail_hit J std W lab c
  intro z hz
  have fixed := keep (J (z,0)) (.inr ⟨(⟨z,hz⟩:Time),rfl⟩)
  rw [fixed,coords,packed_axis_norm]
  cases i
  · change |z-1|=r ↔ z=1-r
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]; constructor <;> intro h <;> linarith
  · change |z-0|=r ↔ z=r
    rw [sub_zero,abs_of_nonneg hz.1]

noncomputable def AttachedDisk (J : (ℝ × ℂ) ≃ₜ Space) (A : Bool → CircleMap) (i : Bool) : Prop :=
  ∃ F : Space ≃ₜ (ℝ × ℂ), MapsTo F (range (A i)) bandFlatDisk ∧
    (∀ x∈range (A (!i)), F x∉bandFlatDisk) ∧
    ∀ z : Time, F (J (z.val,0))∈bandFlatDisk → z=face i

theorem span_of_attached_disk (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (disk : AttachedDisk J A i) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧ Nonempty (Span (J ∘ coord) V r) := by
  obtain ⟨F,inside,other,line⟩ := disk
  let P := packLinear.toHomeomorph
  have flat : bandFlatDisk=({0}:Set ℝ) ×ˢ closedBall (0:ℂ) 1 := by
    ext q; simp only [bandFlatDisk,mem_setOf_eq,mem_prod,mem_singleton_iff,mem_closedBall_zero_iff]
  have comp : IsCompact bandFlatDisk := flat ▸ isCompact_singleton.prod (isCompact_closedBall ..)
  have cv : Convex ℝ bandFlatDisk := flat ▸ (convex_singleton (0:ℝ)).prod (convex_closedBall ..)
  have tip : J ((face i).val,0)∈range (A i) := by simpa [coord] using! (std.short_sides i (face i,0)).mpr rfl
  apply span_of_attached_star_convex_set J std (F.trans P) (P '' bandFlatDisk) (comp.image P.continuous)
    (fun _ hy => (cv.linear_image packLinear.toLinearMap) (mem_image_of_mem P (inside tip)) hy)
  · intro x hx; exact mem_image_of_mem _ (inside hx)
  · intro x hx h; exact other x hx (P.injective.mem_set_image.mp h)
  · intro z hz; exact line z (P.injective.mem_set_image.mp hz)

theorem attached_disk_of_charted (J : (ℝ × ℂ) ≃ₜ Space) (A : Bool → CircleMap)
    (disk : ChartedBandDisk J (range (A true)) (range (A false))) : AttachedDisk J A true := by
  refine ⟨disk.chart,disk.enclosed,disk.clear,?_⟩
  intro z hit
  by_contra nz
  have pos : 0<z.val := lt_of_le_of_ne z.property.1 (fun h => nz (Subtype.ext h.symm))
  exact disk.rail z.val ⟨pos,z.property.2⟩ hit

noncomputable def AttachedDiskSupply : Prop := ∀ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap)
  (i : Bool), StandardBandSum S (J ∘ coord) A i → RailNeighborhood S J → AttachedDisk J A i

theorem b07_of_attached_disks (disks : AttachedDiskSupply) : B07SpanSupply := by
  intro J S A i std rails
  exact span_of_attached_disk J std (disks J S A i std rails)

theorem manuscript_of_attached_disks (disks : AttachedDiskSupply) : Manuscript.ManuscriptClaim :=
  manuscript_of_B07 (b07_of_attached_disks disks)

end
end TrexagonTransfer
