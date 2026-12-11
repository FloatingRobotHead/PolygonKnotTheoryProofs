import TrexagonCompat
import PrivateRadialClearance
import SplitBandCoreClearance
import SplitBandMarkedContraction

namespace Trefoil.OneHole.Extraction
open Set Filter Metric SplitBand
open scoped Topology NNReal
open private localized_affine from Trefoil.DisplacedContraction
noncomputable section

private theorem subsegment {k : ℝ} (kp : 0<k) (B : Space) :
    returnSegment (k • B) = axisPart B 0 k := by
  ext z; constructor
  · rintro ⟨r,hr,rfl⟩
    refine ⟨r*k,⟨mul_nonneg hr.1 kp.le,?_⟩,mul_smul ..⟩
    simpa using! mul_le_mul_of_nonneg_right hr.2 kp.le
  · rintro ⟨r,hr,rfl⟩
    exact ⟨r/k,⟨div_nonneg hr.1 kp.le,(div_le_one kp).mpr hr.2⟩,by
      change (r/k) • k • B = r • B
      rw [smul_smul,div_mul_cancel₀ _ kp.ne']⟩

private theorem original_return_sphere {S T : Set Space} {B M : Space}
    (hs : IsCompact S) (ht : IsCompact T) (sn : S.Nonempty) (apart : Disjoint S T)
    (offCone : ∀ (u : ℝ), 0<u → u • B ∉ radial S)
    (offCore : ∀ u∈Ico (0:ℝ) 1, u • B ∉ T)
    (available : ∀ η>0, ∃ ε∈Ioo (0:ℝ) η, Disjoint (radial S) (shifted M ε '' T)) :
    ∃ (F : Space ≃ₜ Space) (r c : ℝ), 0<r ∧ c∈Ioo (0:ℝ) 1 ∧
      MapsTo F S (ball 0 r) ∧ MapsTo F T (closedBall 0 r)ᶜ ∧
      sphere 0 r ∩ (F '' returnSegment B) = {c • B} ∧
      (∀ᶠ y in 𝓝 (c • B), F y=y) := by
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp
    ((radial_compact hs).isClosed.isOpen_compl.mem_nhds (by simpa using! offCone 1 one_pos))
  let V := closedBall B (d/2)
  have cache : Disjoint (radial S) V := by
    apply Set.disjoint_left.mpr
    intro x hx hv
    exact near ((show dist x B≤d/2 from hv).trans_lt (half_lt_self dp)) hx
  have small : ∀ᶠ u : ℝ in 𝓝 1, u • B ∈ ball B (d/2) := by
    apply (continuous_id.smul continuous_const).continuousAt.eventually
    simpa using! isOpen_ball.mem_nhds (mem_ball_self (half_pos dp) : B ∈ ball B (d/2))
  obtain ⟨w,wp,win⟩ := Metric.eventually_nhds_iff.mp small
  obtain ⟨k,lb,ku⟩ := nonempty_Ioo.mpr (max_lt zero_lt_one (sub_lt_self 1 wp))
  have kp := (le_max_left ..).trans_lt lb
  have kd := (le_max_right ..).trans_lt lb
  let tail := axisPart B k 1
  let Q := k • B
  have tailSmall : tail ⊆ ball B (d/2) := by
    rintro _ ⟨u,hu,rfl⟩
    apply win
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2]
  have qv : Q∈V := ball_subset_closedBall (tailSmall ⟨k,⟨le_rfl,ku.le⟩,rfl⟩)
  have coreSafe : Disjoint T (returnSegment Q) := by
    rw [show Q=k • B from rfl,subsegment kp]
    exact Set.disjoint_right.mpr (by rintro _ ⟨u,hu,rfl⟩; exact offCore u ⟨hu.1,hu.2.trans_lt ku⟩)
  let protectedCore := S ∪ returnSegment Q
  have cp : IsCompact protectedCore := hs.union (axisPart_compact Q 0 1)
  have dis : Disjoint protectedCore T := (disjoint_union_right.mpr ⟨apart.symm,coreSafe⟩).symm
  obtain ⟨σ,σp,thick⟩ := cp.exists_cthickening_subset_open ht.isClosed.isOpen_compl dis.subset_compl_right
  obtain ⟨g,C,lip,move,still⟩ := localized_affine M ht (show IsClosed (cthickening σ protectedCore) from isClosed_cthickening)
    (Set.disjoint_left.mpr (fun _ hT hcore => thick hcore hT))
  let step (e : ℝ) (x : Space) := x + (-e) • g x
  have cont : Continuous (fun q : ℝ × Space => step q.1 q.2) :=
    continuous_snd.add (continuous_fst.neg.smul (lip.continuous.comp continuous_snd))
  have keep : ∀ᶠ e in 𝓝 (0:ℝ), ∀ x∈tail, step e x∈ball B (d/2) := by
    apply (axisPart_compact B k 1).eventually_forall_of_forall_eventually
    intro x hx
    exact cont.continuousAt.eventually (isOpen_ball.mem_nhds (by simpa [step] using! tailSmall hx))
  obtain ⟨δ,δp,safe⟩ := Metric.eventually_nhds_iff.mp keep
  obtain ⟨ε,he,clear⟩ := available (min δ (1/((C:ℝ)+1))) (lt_min δp (by positivity))
  have eδ := he.2.trans_le (min_le_left ..)
  have ub := he.2.trans_le (min_le_right ..)
  let c : ℝ≥0 := ⟨ε,he.1.le⟩
  have contract : c*C<1 := by
    apply NNReal.coe_lt_coe.mp
    change ε*(C:ℝ)<1
    have bound := (lt_div_iff₀ (show 0<(C:ℝ)+1 by positivity)).mp ub
    linarith [he.1]
  have lip' : LipschitzWith (c*C) (fun x => (-ε) • g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg he.1.le]
    change ε * ‖g x-g y‖ ≤ (ε*(C:ℝ))*dist x y
    rw [←dist_eq_norm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) he.1.le
  obtain ⟨J,_,_,act⟩ := small_displacement_motion contract lip'
  let F := J 1
  have actF (x : Space) : F x = step ε x := by simp [F,act,step]
  have fixedNear {x} (h : x∈cthickening σ protectedCore) : F x=x := by
    rw [actF]; simp [step,still x h]
  have fix {x} (h : x∈protectedCore) : F x=x :=
    fixedNear (self_subset_cthickening _ h)
  have imageT : F '' T = shifted M ε '' T := by
    apply image_congr; intro x hx
    simpa only [actF,step,shifted,move x hx]
  have pieces : returnSegment B = returnSegment Q ∪ tail := by
    rw [show Q=k • B from rfl,subsegment kp]
    ext x; constructor
    · rintro ⟨u,hu,rfl⟩; rcases le_total u k with e|e
      · exact Or.inl ⟨u,⟨hu.1,e⟩,rfl⟩
      · exact Or.inr ⟨u,⟨e,hu.2⟩,rfl⟩
    · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
      · exact ⟨u,⟨hu.1,hu.2.trans ku.le⟩,rfl⟩
      · exact ⟨u,⟨kp.le.trans hu.1,hu.2⟩,rfl⟩
  have fixedCore : F '' returnSegment Q = returnSegment Q := by
    simpa using! (image_congr (f:=⇑F) (g:=id) (fun x hx => fix (Or.inr hx)))
  have tailInside : F '' tail ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    rw [actF]
    apply ball_subset_closedBall
    exact safe (by simpa [Real.dist_eq,abs_of_pos he.1] using! eδ) x hx
  let U := (F '' T) ∪ V
  have closedU : IsClosed U := (ht.image F.continuous).isClosed.union isClosed_closedBall
  have clearU : Disjoint (radial S) U := by
    unfold U; rw [imageT]; exact disjoint_union_right.mpr ⟨clear,cache⟩
  obtain ⟨x,hx⟩ := sn
  have zin : (0:Space)∈radial S := ⟨(0,x),⟨by simp,hx⟩,by simp⟩
  have zeroAway : (0:Space)∈Uᶜ := fun h => Set.disjoint_left.mp clearU zin h
  obtain ⟨d₀,d₀p,zball⟩ := Metric.mem_nhds_iff.mp (closedU.isOpen_compl.mem_nhds zeroAway)
  let r := d₀/2
  have rp : 0<r := half_pos d₀p
  have safeU : Disjoint (closedBall 0 r) U := Set.disjoint_left.mpr (fun y hy =>
    zball (show y∈ball 0 d₀ from (mem_closedBall.mp hy).trans_lt (half_lt_self d₀p)))
  have mark : Q∈U := Or.inr qv
  have rq : r<‖Q‖ := lt_of_not_ge (fun h => Set.disjoint_left.mp safeU (mem_closedBall_zero_iff.mpr h) mark)
  let c := (r/‖Q‖)*k
  let w := (r/‖Q‖) • Q
  have qpos := rp.trans rq
  have ratio := div_pos rp qpos
  have less := (div_lt_one qpos).mpr rq
  have ci : c∈Ioo (0:ℝ) 1 := ⟨mul_pos ratio kp,(mul_lt_of_lt_one_left kp less).trans ku⟩
  have wc : c • B=w := mul_smul _ _ _
  have wCore : w∈returnSegment Q := ⟨_,⟨ratio.le,less.le⟩,rfl⟩
  have free : w∉radial S := wc ▸ offCone c ci.1
  obtain ⟨γ,γp,patch⟩ := Metric.mem_nhds_iff.mp ((radial_compact hs).isClosed.isOpen_compl.mem_nhds free)
  let cachePatch := closedBall w (γ/2)
  have offPatch : Disjoint (radial S) cachePatch := Set.disjoint_right.mpr (fun y hy =>
    patch (show y∈ball w γ from (mem_closedBall.mp hy).trans_lt (half_lt_self γp)))
  obtain ⟨H,_,_,_,fixH,coreH,inside⟩ := radial_split_preserving_return hs (closedU.union isClosed_closedBall)
    ⟨x,hx⟩ ⟨Q,.inl mark⟩ (disjoint_union_right.mpr ⟨clearU,offPatch⟩) rp
  have fixedU (y) (h : y∈U) := fixH 1 y (Or.inl h)
  have tailH : H 1 '' (F '' tail)= F '' tail :=
    (image_congr (g:=id) (fun y hy => fixedU y (.inr (tailInside hy)))).trans (image_id _)
  refine ⟨F.trans (H 1),r,c,rp,ci,?_,?_,?_,?_⟩
  · intro y hy
    change H 1 (F y) ∈ _
    rw [fix (Or.inl hy)]; exact inside (mem_image_of_mem _ hy)
  · intro y hy
    have member : F y∈U := Or.inl (mem_image_of_mem _ hy)
    change H 1 (F y) ∉ _
    rw [fixedU _ member]
    exact fun h => Set.disjoint_left.mp safeU h member
  · change sphere 0 r ∩ (((H 1) ∘ F) '' returnSegment B) = _
    rw [image_comp,pieces,image_union,fixedCore,image_union,coreH 1 Q (.inl mark),tailH,
      inter_union_distrib_left,sphere_inter_returnSegment Q rp rq.le,wc]
    have tailOff := (safeU.mono_left sphere_subset_closedBall).mono_right (tailInside.trans subset_union_right)
    rw [tailOff.inter_eq,union_empty]
  · rw [wc]
    filter_upwards [ball_mem_nhds w (half_pos γp),ball_mem_nhds w σp] with y near nearCore
    have core : y∈cthickening σ protectedCore :=
      thickening_subset_cthickening _ _ (ball_subset_thickening (show w∈protectedCore from .inr wCore) σ nearCore)
    change H 1 (F y)=y
    rw [fixedNear core]
    exact fixH 1 y (.inr (ball_subset_closedBall near))

theorem PrivateCut.round_patch_on_original_return {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ (F : Space ≃ₜ Space) (r₀ : ℝ) (c : ℝ), 0<r₀ ∧ c∈Ioo (0:ℝ) 1 ∧
      MapsTo F (closedArc K a l) (ball 0 r₀) ∧ MapsTo F (closedArc K r b) (closedBall 0 r₀)ᶜ ∧
      sphere 0 r₀ ∩ F '' (edge (K.curve a) (K.curve b) '' Icc 0 1) = {edge (K.curve a) (K.curve b) c-K.curve a} ∧
      (∀ᶠ y in 𝓝 (edge (K.curve a) (K.curve b) c), F y=y-K.curve a) := by
  let A := K.curve a
  let B := K.curve b
  let M := (1/2:ℝ) • (K.curve b+K.curve r)
  let H := Homeomorph.subRight A
  let S := closedArc K a l
  let T := closedArc K r b
  have eq (u : ℝ) (x : Space) : u • H x = H (edge A x u) := by
    change u • (x-A) = edge A x u-A; unfold edge; module
  have clear (v : ℝ) (vp : 0<v) : v • H B ∉ radial (H '' S) := by
    rintro ⟨⟨u,_⟩,⟨hu,x,hx,rfl⟩,hit⟩
    change u • H x = v • H B at hit
    rw [eq,eq] at hit
    exact vp.ne' (cut.core_clear_of_contraction x hx u v (H.injective hit))
  have off : ∀ u∈Ico (0:ℝ) 1, u • H B ∉ H '' T := by
    rintro u hu ⟨y,hy,e⟩
    rw [eq] at e
    have one := (cut.core_line_meets_ends u).2 (H.injective e ▸ hy)
    exact hu.2.ne one
  have avail (η : ℝ) (ep : 0<η) : ∃ ε∈Ioo (0:ℝ) η,
      Disjoint (radial (H '' S)) (shifted (H M) ε '' (H '' T)) := by
    obtain ⟨ε,he,clear⟩ := private_radial_clear_at_small_scales cut noHexagon η ep
    refine ⟨ε,he,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨⟨u,_⟩,⟨hu,x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,meet⟩
    have commute : shifted (H M) ε (H y) = H (shifted M ε y) := by
      change shifted (M-A) ε (y-A) = shifted M ε y-A; unfold shifted; module
    change shifted (H M) ε (H y) = u • H x at meet
    rw [commute,eq] at meet
    exact Set.disjoint_left.mp clear ⟨u,hu,x,hx,rfl⟩ ⟨y,hy,H.injective meet⟩
  have nonempty : S.Nonempty := ⟨A,Or.inl ⟨a,⟨le_rfl,cut.order.1.le⟩,rfl⟩⟩
  obtain ⟨F,r₀,c,rp,ci,inside,outside,sphere,patch⟩ := original_return_sphere
    ((compact_source_loop K a l).image H.continuous) ((compact_source_loop K r b).image H.continuous)
    (nonempty.image H) ((disjoint_image_iff H.injective).mpr cut.disjointLoops) clear off avail
  have chord : H '' (edge A B '' Icc 0 1) = returnSegment (H B) := by
    rw [image_image]
    exact image_congr (fun u _ => (eq u B).symm)
  have point : c • H B = H (edge A B c) := eq c B
  refine ⟨H.trans F,r₀,c,rp,ci,fun y hy => inside (mem_image_of_mem _ hy),
    fun y hy => outside (mem_image_of_mem _ hy),?_,?_⟩
  · change Metric.sphere 0 r₀ ∩ ((F ∘ H) '' (edge A B '' Icc 0 1)) = {H (edge A B c)}
    rw [image_comp,chord,sphere,point]
  · rw [point] at patch
    exact H.continuous.continuousAt patch

theorem PrivateCut.sphere_crossing_original_return {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ (F : Space ≃ₜ Space) (r₀ : ℝ) (x : Space), 0<r₀ ∧
      MapsTo F (closedArc K a l) (ball 0 r₀) ∧ MapsTo F (closedArc K r b) (closedBall 0 r₀)ᶜ ∧
      sphere 0 r₀ ∩ F '' (edge (K.curve a) (K.curve b) '' Icc 0 1) = {x} := by
  obtain ⟨F,r₀,c,rp,_,left,right,hit,_⟩ := cut.round_patch_on_original_return noHexagon
  exact ⟨F,r₀,_,rp,left,right,hit⟩

end
end Trefoil.OneHole.Extraction
