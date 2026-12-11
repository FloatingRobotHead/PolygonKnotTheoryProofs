import TrexagonCompat
import SplitBandLocalRoundSphere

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

theorem original_return_sphere_locally_fixed {S T : Set Space} {B M : Space}
    (hs : IsCompact S) (ht : IsCompact T) (sn : S.Nonempty) (apart : Disjoint S T)
    (offCone : ∀ u : ℝ, 0<u → u • B ∉ radial S)
    (offCore : ∀ u∈Ico (0:ℝ) 1, u • B ∉ T)
    (available : ∀ η>0, ∃ ε∈Ioo (0:ℝ) η, Disjoint (radial S) (shifted M ε '' T)) :
    ∃ (F : Space ≃ₜ Space) (r : ℝ) (x : Space) (δ : ℝ), 0<r ∧ 0<δ ∧
      MapsTo F S (ball 0 r) ∧ MapsTo F T (closedBall 0 r)ᶜ ∧
      sphere 0 r ∩ (F '' returnSegment B) = {x} ∧
      (∀ y∈ball x δ, F y=y) := by
  obtain ⟨d,dp,near⟩ := Metric.mem_nhds_iff.mp
    ((radial_compact hs).isClosed.isOpen_compl.mem_nhds (by simpa using! offCone 1 zero_lt_one))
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
  obtain ⟨ρ,ρpos,tubeClear⟩ := coreSafe.exists_cthickenings ht
    (axisPart_compact Q 0 1).isClosed
  let tube := cthickening ρ (returnSegment Q)
  have tubeClosed : IsClosed tube := isClosed_cthickening
  have clearTube : Disjoint T tube := tubeClear.mono_left (self_subset_cthickening T)
  obtain ⟨g,C,lip,move,still⟩ := localized_affine M ht
    (hs.isClosed.union tubeClosed) (disjoint_union_right.mpr ⟨apart.symm,clearTube⟩)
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
  have fixTube {x} (h : x∈tube) : F x=x := by
    rw [actF]
    simp [step,still x (Or.inr h)]
  have fix {x} (h : x∈S ∪ returnSegment Q) : F x=x := by
    rw [actF]
    have hx' : x∈S∪tube := by
      rcases h with source|core
      · exact Or.inl source
      · exact Or.inr ((self_subset_cthickening (returnSegment Q)) core)
    have hz : g x=0 := still x hx'
    simp [step,hz]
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
  have rayClear : ∀ u : ℝ, 0<u → u • Q∉radial S := by
    intro u up
    change u • (k • B)∉radial S
    rw [smul_smul]
    exact offCone (u*k) (mul_pos up kp)
  obtain ⟨r,rp,δ,hδ,H,_,_,_,fixedU,fixedPatch,inside,outside,inCore,single⟩ :=
    separating_sphere_fixed_near_return (B:=Q) (tail:=F '' tail) hs closedU sn
      (Or.inr qv : Q∈U) (tailInside.trans subset_union_right) clearU rayClear ρpos
  refine ⟨F.trans (H 1),r,(r/‖Q‖) • Q,δ,rp,hδ.1,?_,?_,?_,?_⟩
  · intro x hx
    change H 1 (F x) ∈ _
    rw [fix (Or.inl hx)]; exact inside (mem_image_of_mem _ hx)
  · intro x hx
    have member : F x∈U := Or.inl (mem_image_of_mem _ hx)
    have stay : H 1 (F x)=F x := fixedU 1 _ member
    change H 1 (F x) ∉ _
    rw [stay]; exact fun h => Set.disjoint_left.mp outside h member
  · change sphere 0 r ∩ (((H 1) ∘ F) '' returnSegment B) = _
    rw [image_comp,pieces,image_union,fixedCore]; exact single
  · intro y hy
    have inTube : y∈tube := mem_cthickening_of_dist_le y ((r/‖Q‖) • Q) ρ
      (returnSegment Q) inCore (hy.le.trans hδ.2.le)
    change H 1 (F y)=y
    rw [fixTube inTube]
    exact fixedPatch 1 y hy

theorem PrivateCut.sphere_crossing_original_return_locally_round {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ (F : Space ≃ₜ Space) (r₀ : ℝ) (x : Space) (δ : ℝ), 0<r₀ ∧ 0<δ ∧
      MapsTo F (closedArc K a l) (ball 0 r₀) ∧ MapsTo F (closedArc K r b) (closedBall 0 r₀)ᶜ ∧
      sphere 0 r₀ ∩ F '' (edge (K.curve a) (K.curve b) '' Icc 0 1) = {x} ∧
      (∀ y∈ball (K.curve a+x) δ, F y=y-K.curve a) := by
  let A := K.curve a
  let B := K.curve b
  let M := (1/2:ℝ) • (K.curve b+K.curve r)
  let H := Homeomorph.subRight A
  let S := closedArc K a l
  let T := closedArc K r b
  have eq (u : ℝ) (x : Space) : u • H x = H (edge A x u) := by
    change u • (x-A) = edge A x u-A; unfold edge; module
  have clear : ∀ v : ℝ, 0<v → v • H B ∉ radial (H '' S) := by
    rintro v vp ⟨⟨u,_⟩,⟨hu,x,hx,rfl⟩,hit⟩
    change u • H x = v • H B at hit
    rw [eq,eq] at hit
    have e := H.injective hit
    exact vp.ne' (cut.core_clear_of_contraction x hx u v e)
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
  obtain ⟨F,r₀,x,δ,rp,δp,inside,outside,sphere,fixed⟩ := original_return_sphere_locally_fixed
    ((compact_source_loop K a l).image H.continuous) ((compact_source_loop K r b).image H.continuous)
    (nonempty.image H) ((disjoint_image_iff H.injective).mpr cut.disjointLoops) clear off avail
  have chord : H '' (edge A B '' Icc 0 1) = returnSegment (H B) := by
    rw [image_image]
    exact image_congr (fun u _ => (eq u B).symm)
  refine ⟨H.trans F,r₀,x,δ,rp,δp,fun y hy => inside (mem_image_of_mem _ hy),
    fun y hy => outside (mem_image_of_mem _ hy),?_,?_⟩
  · change Metric.sphere 0 r₀ ∩ ((F ∘ H) '' (edge A B '' Icc 0 1)) = _
    rw [image_comp,chord]
    exact sphere
  · intro y hy
    have near : H y∈ball x δ := by
      change dist (y-A) x<δ
      change dist y (A+x)<δ at hy
      rwa [dist_eq_norm,show (y-A)-x=y-(A+x) by abel,←dist_eq_norm]
    change F (H y)=y-A
    rw [fixed (H y) near]
    rfl

end
end Trefoil.OneHole.Extraction
