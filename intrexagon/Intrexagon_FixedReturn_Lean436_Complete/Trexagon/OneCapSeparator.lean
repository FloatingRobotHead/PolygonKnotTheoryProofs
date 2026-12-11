import TrexagonCompat
import RailBandConstruction
import PlanarArcDisplacement

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
open private xy cxy castPlane from PlanarArcDisplacement
open private small_ball_at_zero from Trefoil.B07AttachedDisk
open private packed_axis_norm from Trefoil.RecenteredRailHit
open private original_component_parts from Trefoil.B07RoundExterior
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

theorem straighten_unknot_subarc {S : Set Space} (unk : IsUnknot S) (X : Time → Space)
    (emb : IsEmbedding X) (onK : range X ⊆ S) :
    ∃ (F : Space ≃ₜ Space) (w : Space), ∀ t, F (X t) = (1-t.val) • w := by
  obtain ⟨T,_,_,_,onto⟩ := unk
  let Q := T 1
  let f := xy ∘ Q ∘ X
  have inPlane (t) : castPlane (f t) = Q (X t) := by
    have mem : Q (X t) ∈ roundCircle := onto ▸ mem_image_of_mem Q (onK (mem_range_self t))
    obtain ⟨a,eq⟩ := mem
    change castPlane (xy (Q (X t))) = Q (X t)
    rw [←eq]
    rfl
  have ef : IsEmbedding f := (cxy.comp (Q.continuous.comp emb.continuous)).isClosedEmbedding
    (fun s t eq => emb.injective (Q.injective ((inPlane s).symm.trans ((congrArg castPlane eq).trans (inPlane t))))) |>.isEmbedding
  let g (t : Time) : ℝ × ℝ := (1-t.val,0)
  have eg : IsEmbedding g := ((continuous_const.sub continuous_subtype_val).prodMk continuous_const).isClosedEmbedding
    (fun s t eq => Subtype.ext (by have h : 1-s.val=1-t.val := congrArg Prod.fst eq; linarith)) |>.isEmbedding
  obtain ⟨H,act,_⟩ := SourceText.FixedPL.displace_planar_path f g ef eg (l:=0) (r:=1)
    (by intro t ht; exact (ht ⟨bot_le,le_top⟩).elim)
    (fun _ => ∅) (fun _ => univ) (fun _ => isCompact_empty) (fun _ => isOpen_univ)
    (fun _ => empty_subset _) (fun _ _ _ _ h => h)
  refine ⟨Q.trans H,castPlane (1,0),fun t => ?_⟩
  change H (Q (X t)) = _
  rw [←inPlane t,act,←map_smul]
  congr 1
  ext <;> simp [g]

theorem one_cap_separator (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    {δ : ℝ} (positive : 0 < δ) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), 0 < r ∧ r < 1 ∧ r < δ ∧
      (∀ x ∈ S ∩ range (A i), ‖W x‖ < r) ∧ (∀ x ∈ range (A (!i)), r < ‖W x‖) ∧
      ∀ t : Time, W (J (t.val,0)) = Planar.pack (t.val-(face i).val) 0 := by
  let B := J ∘ coord
  obtain ⟨U,_,sub,near⟩ := rails
  have trace (p : Time × Time) : B p ∈ S ↔ p.2=0 ∨ p.2=1 := by
    refine (near _ (sub p)).trans ?_
    change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
    constructor
    · exact fun h => h.imp (fun e => Subtype.ext (Complex.ofReal_injective e)) (fun e => Subtype.ext (Complex.ofReal_injective e))
    · rintro (h|h) <;> rw [h] <;> simp
  obtain ⟨X,fr⟩ := frame_from_surgery std.band_embedded std.circles_embedded std.circles_disjoint
    std.forward_surgery (fun e => (std.short_sides e _).mpr rfl) trace
  obtain ⟨F,w,act⟩ := straighten_unknot_subarc std.unknot (X i) (fr.arc_emb i) (fr.exterior i)
  let tip := B (face i,0)
  have zero : F tip = 0 := by simpa [tip,fr.finish] using! act 1
  let K := F '' range (X i)
  have compact : IsCompact K := (isCompact_range (fr.arc_emb i).continuous).image F.continuous
  have radialK (x) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc 0 1) : t • x ∈ K := by
    rcases hx with ⟨_,⟨z,rfl⟩,rfl⟩
    let u : Time := ⟨1 - t*(1-z.val),by
      have a := mul_nonneg ht.1 (sub_nonneg.mpr z.property.2)
      have b := mul_le_of_le_one_left (sub_nonneg.mpr z.property.2) ht.2
      constructor <;> linarith [z.property.1]⟩
    refine ⟨X i u,mem_range_self _,?_⟩
    rw [act,act,smul_smul]
    congr 1
    dsimp [u]; ring
  let rail (t : Time) := J (t.val,0)
  have cr : Continuous rail := J.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  let D := range (A (!i)) ∪ range rail
  have cd : IsCompact D := (isCompact_range (std.circles_embedded (!i)).continuous).union (isCompact_range cr)
  have apart : Disjoint (range (A i)) (range (A (!i))) := by
    cases i
    exacts [std.circles_disjoint,std.circles_disjoint.symm]
  have meet (x) (hx : x ∈ K) (hd : x ∈ F '' D) : x = 0 := by
    obtain ⟨z,hz,rfl⟩ := hd
    have ext := F.injective.mem_set_image.mp hx
    rcases hz with outer|⟨t,rfl⟩
    · exact (disjoint_left.mp apart ((fr.components i).symm ▸ Or.inl ext) outer).elim
    · have e := ((fr.incidence i (t,0)).mp ext).1
      change t = face i at e
      rw [e]; exact zero
  let E := J.symm.trans ((Homeomorph.subRight (((face i).val,0):ℝ × ℂ)).trans packLinear.toHomeomorph)
  have coords (p : ℝ × ℂ) : E (J p)=Planar.pack (p.1-(face i).val) p.2 := by simp [E]
  have base : E tip=0 := by rw [show E tip=Planar.pack ((face i).val-(face i).val) 0 from coords _]; ext j; fin_cases j <;> simp
  have away : (0:Space) ∉ E '' range (A (!i)) := by
    rintro ⟨x,hx,h⟩
    have eq : x = tip := E.injective (h.trans base.symm)
    subst x
    exact disjoint_left.mp apart ((std.short_sides i _).mpr rfl : tip ∈ range (A i)) hx
  obtain ⟨b,bp,room⟩ := Metric.mem_nhds_iff.mp
    (((isCompact_range (std.circles_embedded (!i)).continuous).image E.continuous).isClosed.isOpen_compl.mem_nhds away)
  let r := min b (min δ 1) / 2
  have small := half_lt_self (lt_min bp (lt_min positive zero_lt_one))
  have rp : 0 < r := half_pos (lt_min bp (lt_min positive zero_lt_one))
  have rb : r < b := small.trans_le (min_le_left _ _)
  have rd : r < min δ 1 := small.trans_le (min_le_right _ _)
  let L := F.symm.trans E
  have origin : L 0=0 := calc
    L 0 = L (F tip) := congrArg L zero.symm
    _ = E tip := congrArg E (F.symm_apply_apply tip)
    _ = 0 := base
  obtain ⟨ε,ep,toBall⟩ := small_ball_at_zero L origin rp
  obtain ⟨H,squeeze,fix⟩ := compress_with_fixed_attachment compact radialK (cd.image F.continuous).isClosed
    ⟨F (rail 0),mem_image_of_mem _ (Or.inr (mem_range_self 0))⟩ meet ep
  let W := F.trans (H.trans L)
  have keep (x) (hx : x ∈ D) : W x=E x := by
    change E (F.symm (H (F x)))=_
    rw [show H (F x)=F x from fix (mem_image_of_mem _ hx),F.symm_apply_apply]
  refine ⟨W,r,rp,rd.trans_le (min_le_right _ _),rd.trans_le (min_le_left _ _),?_,?_,?_⟩
  · intro x hx
    have ext : x ∈ range (X i) := by
      rcases (fr.components i ▸ hx.2) with arc|⟨v,eq⟩
      · exact arc
      · change B (face i,v) = x at eq
        subst x
        exact (fr.incidence i _).mpr ⟨rfl,(trace _).mp hx.1⟩
    exact mem_ball_zero_iff.mp (toBall (squeeze (mem_image_of_mem F ext)))
  · intro x hx
    rw [keep x (Or.inl hx)]
    exact lt_of_not_ge fun small => room (closedBall_subset_ball rb (mem_closedBall_zero_iff.mpr small)) (mem_image_of_mem E hx)
  · intro t
    exact (keep _ (Or.inr (mem_range_self t))).trans (coords _)

end
end TrexagonTransfer

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
open private original_component_parts from Trefoil.B07RoundExterior
open private norm_le_of_radial radial_union_eq radial_boundary_rigid from RadialRailSeparator
open private packed_axis_norm from Trefoil.RecenteredRailHit
open private bool_flip other_ne from RailBandConstruction
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
local instance : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩

private noncomputable def markedRail (J : (ℝ × ℂ) ≃ₜ Space) (W : Space ≃ₜ Space) (t : Time) := W (J (t.val,0))

noncomputable def capObstacles (J : (ℝ × ℂ) ≃ₜ Space) (W : Space ≃ₜ Space) (O : Set Space) (r : ℝ) : Set Space :=
  W '' O ∪ (range (markedRail J W) ∩ {x | r ≤ ‖x‖})

theorem span_from_one_cap_sweep (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (W : Space ≃ₜ Space) {r : ℝ}
    (rp : 0 < r) (r1 : r < 1) (inside : ∀ x ∈ S ∩ range (A i), ‖W x‖ < r)
    (outside : ∀ x ∈ range (A (!i)), r < ‖W x‖)
    (rail : ∀ t : Time, W (J (t.val,0)) = Planar.pack (t.val-(face i).val) 0)
    (clear : Disjoint (radial (W '' attachingEdge J i)) (capObstacles J W (range (A (!i))) r)) :
    ∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e) ⊆ side V q i e) ∧ Nonempty (Span (J ∘ coord) V q) := by
  let I := insert (0:Space) (W '' range (A i))
  let O := W '' range (A (!i))
  let M := range (markedRail J W)
  have cf : Continuous (markedRail J W) := W.continuous.comp (J.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have ci : IsCompact I := ((isCompact_range (std.circles_embedded i).continuous).image W.continuous).insert 0
  have co : IsCompact O := (isCompact_range (std.circles_embedded (!i)).continuous).image W.continuous
  have ext : ∀ x ∈ insert (0:Space) (W '' (S ∩ range (A i))), ‖x‖ < r := by
    rintro x (eq|⟨y,hy,rfl⟩)
    · simpa [eq] using! rp
    · exact inside _ hy
  have outer : ∀ x ∈ O, r < ‖x‖ := by rintro _ ⟨y,hy,rfl⟩; exact outside _ hy
  have all : Disjoint (radial I) (capObstacles J W (range (A (!i))) r) := by
    have parts : I = insert 0 (W '' (S ∩ range (A i))) ∪ (W '' attachingEdge J i) := by
      change insert 0 (W '' range (A i)) = _
      conv_lhs => rw [original_component_parts J std i,image_union]
      ext x; simp only [mem_insert_iff,mem_union]; tauto
    rw [parts,radial_union_eq,Set.disjoint_union_left]
    refine ⟨disjoint_left.mpr (fun y hy h => ?_),clear⟩
    obtain ⟨x,hx,le⟩ := norm_le_of_radial hy
    have tiny := le.trans_lt (ext x hx)
    rcases h with outside|onRail
    · exact lt_asymm tiny (outer _ outside)
    · exact (not_le_of_gt tiny) onRail.2
  have tests := Set.disjoint_union_right.mp all
  have mo : Disjoint (radial (M ∩ {x | ‖x‖ ≤ r})) O := by
    refine disjoint_left.mpr (fun y hy h => ?_)
    obtain ⟨x,hx,le⟩ := norm_le_of_radial hy
    exact (not_le_of_gt (outer _ h)) (le.trans hx.2)
  obtain ⟨H,ih,oh,_,mark⟩ := separator_preserving_marked_levels ci co (isCompact_range cf)
    (mem_insert 0 _) rp tests.1 tests.2 mo
  let Q := W.trans H
  have labels (e) : range (A e) ⊆ side Q 1 i e := by
    intro x hx
    by_cases ei : e = i
    · subst e
      simpa only [side,if_true,mem_preimage,Q,Homeomorph.trans_apply] using!
        ih (mem_insert_of_mem 0 (mem_image_of_mem W hx))
    · have flip := bool_flip ei
      simpa only [side,if_neg ei,mem_preimage,Q,Homeomorph.trans_apply] using! oh (mem_image_of_mem W (flip ▸ hx))
  let c : Time := if i then ⟨r,rp.le,r1.le⟩ else ⟨1-r,by constructor <;> linarith⟩
  apply span_of_one_rail_hit J std Q labels c
  intro z hz
  let t : Time := ⟨z,hz⟩
  have k := (mark _ (mem_range_self t)).2.1
  change ‖H (W (J (z,0)))‖ = 1 ↔ ‖W (J (z,0))‖ = r at k
  change ‖H (W (J (z,0)))‖ = 1 ↔ z = c.val
  rw [k,rail t,packed_axis_norm]
  cases i
  · change |z-1| = r ↔ z = 1-r
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]
    constructor <;> intro h <;> linarith
  · change |z-0| = r ↔ z = r
    rw [sub_zero,abs_of_nonneg hz.1]

theorem one_cap_clear_of_weak_inside (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (W : Space ≃ₜ Space) {r : ℝ} (rp : 0 < r)
    (outer : ∀ x ∈ range (A (!i)), r < ‖W x‖)
    (rail : ∀ t : Time, W (J (t.val,0)) = Planar.pack (t.val-(face i).val) 0)
    (weak : ∀ u : Time, ‖W (J (coord (face i,u)))‖ ≤ r) :
    Disjoint (radial (W '' attachingEdge J i)) (capObstacles J W (range (A (!i))) r) := by
  have bound : ∀ x ∈ W '' attachingEdge J i, ‖x‖ ≤ r := by
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact weak u
  refine disjoint_left.mpr (fun x hx obs => ?_)
  rcases obs with ⟨y,hy,rfl⟩|⟨⟨t,et⟩,ge⟩
  · obtain ⟨z,hz,le⟩ := norm_le_of_radial hx
    exact (not_le_of_gt (outer y hy)) (le.trans (bound _ hz))
  · obtain ⟨⟨_,⟨u,rfl⟩,eq⟩,atR⟩ := radial_boundary_rigid rp bound hx ge
    have same := W.injective (eq.trans et.symm)
    change (J ∘ coord) (face i,u) = (J ∘ coord) (t,0) at same
    have tTip : face i = t := congrArg Prod.fst (std.band_embedded.injective same)
    have normAt : ‖markedRail J W t‖ = r := (congrArg norm et).trans atR
    change ‖W (J (t.val,0))‖ = r at normAt
    rw [rail t,←tTip,sub_self,packed_axis_norm,abs_zero] at normAt
    exact rp.ne normAt

theorem one_cap_excursion_or_span (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    {δ : ℝ} (positive : 0 < δ) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), 0 < r ∧ r < 1 ∧ r < δ ∧
      (∀ x ∈ S ∩ range (A i), ‖W x‖ < r) ∧ (∀ x ∈ range (A (!i)), r < ‖W x‖) ∧
      (∀ t : Time, W (J (t.val,0)) = Planar.pack (t.val-(face i).val) 0) ∧
      ((∃ (V : Space ≃ₜ Space) (q : ℝ), (∀ e, range (A e) ⊆ side V q i e) ∧ Nonempty (Span (J ∘ coord) V q)) ∨
        ((radial (W '' attachingEdge J i) ∩ capObstacles J W (range (A (!i))) r).Nonempty ∧
          ∃ a t b : Time, 0 < a ∧ a < t ∧ t < b ∧ b < 1 ∧
            ‖W (J (coord (face i,a)))‖ = r ∧ r < ‖W (J (coord (face i,t)))‖ ∧
            ‖W (J (coord (face i,b)))‖ = r)) := by
  obtain ⟨W,r,rp,r1,rd,inside,outer,rail⟩ := one_cap_separator J std rails positive
  refine ⟨W,r,rp,r1,rd,inside,outer,rail,?_⟩
  by_cases clear : Disjoint (radial (W '' attachingEdge J i)) (capObstacles J W (range (A (!i))) r)
  · exact .inl (span_from_one_cap_sweep J std W rp r1 inside outer rail clear)
  · right
    refine ⟨Set.not_disjoint_iff_nonempty_inter.mp clear,?_⟩
    let h (u : Time) := ‖W (J (coord (face i,u)))‖
    have ch : Continuous h := (W.continuous.comp (std.band_embedded.continuous.comp
      (continuous_const.prodMk continuous_id))).norm
    have bad : ∃ t : Time, r < h t := by
      by_contra! weak
      exact clear (one_cap_clear_of_weak_inside J std W rp outer rail weak)
    obtain ⟨t,gt⟩ := bad
    obtain ⟨U,_,sub,near⟩ := rails
    have tips (v : Time) (hv : v = 0 ∨ v = 1) : h v < r := by
      apply inside _ ⟨(near _ (sub (face i,v))).mpr ?_,(std.short_sides i _).mpr rfl⟩
      rcases hv with rfl|rfl <;> first | exact Or.inl rfl | exact Or.inr rfl
    have lo := tips 0 (.inl rfl)
    have hi := tips 1 (.inr rfl)
    obtain ⟨a,ha,ar⟩ := intermediate_value_Icc (show (0:Time) ≤ t from bot_le) ch.continuousOn ⟨lo.le,gt.le⟩
    obtain ⟨b,hb,br⟩ := intermediate_value_Icc' (show t ≤ (1:Time) from le_top) ch.continuousOn ⟨hi.le,gt.le⟩
    exact ⟨a,t,b,ha.1.lt_of_ne (fun eq => lo.ne (eq.symm ▸ ar)),ha.2.lt_of_ne (fun eq => gt.ne' (eq ▸ ar)),
      hb.1.lt_of_ne (fun eq => gt.ne' (eq.symm ▸ br)),hb.2.lt_of_ne (fun eq => hi.ne (eq ▸ br)),ar,gt,br⟩

end
end TrexagonTransfer
