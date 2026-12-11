import TrexagonCompat
import Trefoil.B07SpanConstruction
import Trefoil.Tube
import Mathlib.Analysis.Normed.Module.Connected

namespace TrexagonTransfer
open Set Metric Filter Topology Trefoil
open scoped Topology OnePoint
noncomputable section

private theorem move_in_open_ball {U : Set Space} (op : IsOpen U) {x : Space} (hx : x∈U) :
    ∃ V : Set Space, IsOpen V ∧ x∈V ∧ V⊆U ∧ ∀ y∈V,
      ∃ (H : Space ≃ₜ Space) (K : Set Space), IsCompact K ∧ K⊆U ∧ EqOn H id Kᶜ ∧ H x=y := by
  obtain ⟨radius,positive,inU⟩ := Metric.isOpen_iff.mp op x hx
  let d := radius/2
  have dp : 0<d := half_pos positive
  have room : closedBall x d⊆U := (closedBall_subset_ball (half_lt_self positive)).trans inU
  refine ⟨ball x (d/2),isOpen_ball,mem_ball_self (half_pos dp),
    (ball_subset_ball (half_le_self dp.le)).trans (ball_subset_closedBall.trans room),?_⟩
  intro y hy
  let w (z : Space) := max 0 (d-dist z x)
  have lip : LipschitzWith 1 w := by
    apply LipschitzWith.const_max
    apply LipschitzWith.of_dist_le_mul
    intro p q
    simpa only [NNReal.coe_one,one_mul,Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm,dist_comm q p] using!
      (abs_dist_sub_le q p x)
  let v := d⁻¹ • (y-x)
  have small : ‖v‖≤1/2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr dp.le),←dist_eq_norm]
    change dist y x<d/2 at hy
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ dp).2 (by linarith)
  obtain ⟨H,_,_,acts⟩ := Cap.fiber_shift_motion (0 : Space →L[ℝ] ℝ) (ContinuousMap.const ℝ v)
    (fun _ => rfl) (fun _ => small) w lip
  refine ⟨H 1,closedBall x d,isCompact_closedBall _ _,room,?_,?_⟩
  · intro z hz
    have far : d≤dist z x := (lt_of_not_ge (show ¬dist z x≤d from hz)).le
    simp [acts,w,max_eq_left (sub_nonpos.mpr far)]
  · rw [acts]
    simp [w,v,max_eq_right dp.le,smul_smul,dp.ne']

private theorem move_in_euclidean_open {U : Set Space} (op : IsOpen U) (conn : IsPreconnected U)
    {x y : Space} (hx : x∈U) (hy : y∈U) :
    ∃ (H : Space ≃ₜ Space) (K : Set Space), IsCompact K ∧ K⊆U ∧ EqOn H id Kᶜ ∧ H x=y := by
  let orbit := {z | ∃ (F : Space ≃ₜ Space) (K : Set Space), IsCompact K ∧ K⊆U ∧ EqOn F id Kᶜ ∧ F x=z}
  have ox : x∈orbit := ⟨Homeomorph.refl _,∅,isCompact_empty,empty_subset _,fun _ _ => rfl,rfl⟩
  have translate {z w : Space} (F : Space ≃ₜ Space) (K : Set Space) (kc : IsCompact K)
      (ku : K⊆U) (fix : EqOn F id Kᶜ) (moves : F z=w) :
      z∈orbit ↔ w∈orbit := by
    constructor
    · rintro ⟨G,L,lc,lu,g,go⟩
      exact ⟨G.trans F,L∪K,lc.union kc,union_subset lu ku,fun a ha =>
        (congrArg F (g (fun h => ha (.inl h)))).trans (fix (fun h => ha (.inr h))),
        (congrArg F go).trans moves⟩
    · rintro ⟨G,L,lc,lu,g,go⟩
      refine ⟨G.trans F.symm,L∪K,lc.union kc,union_subset lu ku,
        fun a ha => (congrArg F.symm (g (fun h => ha (.inl h)))).trans ?_,?_⟩
      · exact F.symm_apply_eq.mpr (fix (fun h => ha (.inr h))).symm
      · exact (congrArg F.symm go).trans (F.symm_apply_eq.mpr moves.symm)
  have openPart (flag : Bool) : IsOpen {z | z∈U ∧ (z∈orbit ↔ flag=true)} := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨zu,status⟩
    obtain ⟨V,ov,zv,vU,near⟩ := move_in_open_ball op zu
    apply Filter.mem_of_superset (ov.mem_nhds zv)
    intro w hw
    obtain ⟨F,K,kc,ku,fix,fw⟩ := near w hw
    exact ⟨vU hw,(translate F K kc ku fix fw).symm.trans status⟩
  by_contra bad
  let L := {z | z∈U ∧ (z∈orbit ↔ true=true)}
  let R := {z | z∈U ∧ (z∈orbit ↔ false=true)}
  have cover : U⊆L∪R := by
    intro z hz
    by_cases hit : z∈orbit
    · exact .inl ⟨hz,iff_of_true hit rfl⟩
    · exact .inr ⟨hz,iff_of_false hit Bool.false_ne_true⟩
  obtain ⟨v,_,left,right⟩ := conn L R (openPart true) (openPart false) cover
    ⟨x,hx,hx,iff_of_true ox rfl⟩ ⟨y,hy,hy,iff_of_false bad Bool.false_ne_true⟩
  exact Bool.false_ne_true (right.2.mp (left.2.mpr rfl))

theorem move_in_spherical_open {U : Set AmbientThreeSphere} (op : IsOpen U)
    (conn : IsPreconnected U) {o x y : AmbientThreeSphere} (omitted : o∉U) (hx : x∈U) (hy : y∈U) :
    ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (K : Set AmbientThreeSphere),
      IsCompact K ∧ K⊆U ∧ EqOn H id Kᶜ ∧ H x=y := by
  let j := finitePoint o
  let V := j ⁻¹' U
  have emb : IsOpenEmbedding j := finitePoint_openEmbedding o
  have allU : U⊆range j := by
    rw [show range j={o}ᶜ from finitePoint_range o]
    intro a ha e
    exact omitted (e ▸ ha)
  have img : j '' V=U := Set.image_preimage_eq_of_subset allU
  have cv : IsPreconnected V := emb.isInducing.isPreconnected_image.mp (img ▸ conn)
  obtain ⟨a,rfl⟩ := allU hx
  obtain ⟨b,rfl⟩ := allU hy
  obtain ⟨F,K,kc,ku,fix,last⟩ := move_in_euclidean_open (op.preimage emb.continuous) cv hx hy
  let s := compactificationToSphere o
  let H := s.symm.trans (F.onePointCongr.trans s)
  have finite (z : Space) : H (j z)=j (F z) := by
    change s (F.onePointCongr (s.symm (s _)))=_
    rw [s.symm_apply_apply]
    rfl
  refine ⟨H,j '' K,kc.image emb.continuous,?_,?_,(finite a).trans (congrArg j last)⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ku ha
  intro z hz
  by_cases point : z=o
  · subst z
    change s (F.onePointCongr (s.symm o))=o
    rw [show s.symm o=∞ from s.injective (s.apply_symm_apply o)]
    rfl
  · obtain ⟨t,rfl⟩ := (finitePoint_range o).ge point
    exact (finite t).trans (congrArg j (fix (fun h => hz (mem_image_of_mem j h))))

theorem finitePoint_dense (o : AmbientThreeSphere) : DenseRange (finitePoint o) :=
  (compactificationToSphere o).surjective.denseRange.comp OnePoint.denseRange_coe
    (compactificationToSphere o).continuous

theorem compactified_complement {K : Set Space} (o : AmbientThreeSphere) (compact : IsCompact K)
    (conn : IsPreconnected Kᶜ) : IsPreconnected (finitePoint o '' K)ᶜ := by
  let j := finitePoint o
  have ej := finitePoint_openEmbedding o
  have op : IsOpen (j '' K)ᶜ := (compact.image ej.continuous).isClosed.isOpen_compl
  have eq : (j '' K)ᶜ ∩ range j = j '' Kᶜ := by
    ext p
    constructor
    · rintro ⟨off,x,rfl⟩
      exact ⟨x,fun h => off (mem_image_of_mem j h),rfl⟩
    · rintro ⟨x,off,rfl⟩
      exact ⟨fun h => off ((ej.injective.mem_set_image).mp h),mem_range_self x⟩
  have c : IsPreconnected (j '' Kᶜ) := conn.image _ ej.continuous.continuousOn
  exact c.subset_closure (eq ▸ inter_subset_left)
    (eq ▸ (finitePoint_dense o).open_subset_closure_inter op)

private theorem euclidean_exterior_connected {r : ℝ} (rp : 0<r) :
    IsPreconnected (closedBall (0:Space) r)ᶜ := by
  have dim : 1<Module.rank ℝ Space := Module.one_lt_rank_of_one_lt_finrank (by simp [finrank_euclideanSpace_fin])
  let f (p : ℝ × Space) := p.1 • p.2
  have cf : Continuous f := continuous_fst.smul continuous_snd
  have c := (isPreconnected_Ioi (a:=r)).prod ((isPathConnected_sphere dim (0:Space) zero_le_one).isConnected.isPreconnected)
  have eq : f '' (Ioi r ×ˢ sphere (0:Space) 1)=(closedBall (0:Space) r)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩ member
      have high : ‖t • v‖=t := by rw [norm_smul,mem_sphere_zero_iff_norm.mp hv,Real.norm_of_nonneg (rp.trans ht).le,mul_one]
      exact (not_le_of_gt ht) (high ▸ mem_closedBall_zero_iff.mp member)
    · intro hy
      have ht : r<‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
      have yp : 0<‖y‖ := rp.trans ht
      refine ⟨(‖y‖,‖y‖⁻¹ • y),⟨ht,mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
      · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr yp.le),inv_mul_cancel₀ yp.ne']
      · change ‖y‖ • ‖y‖⁻¹ • y=y
        rw [smul_smul,mul_inv_cancel₀ yp.ne',one_smul]
  exact eq ▸ c.image _ cf.continuousOn

theorem exterior_motion {o p : AmbientThreeSphere} {r : ℝ} (rp : 0<r)
    (out : p∉finitePoint o '' closedBall 0 r) :
    ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (K : Set AmbientThreeSphere),
      IsCompact K ∧ K⊆(finitePoint o '' closedBall 0 r)ᶜ ∧ EqOn H id Kᶜ ∧ H p=o := by
  let K := finitePoint o '' closedBall 0 r
  have compact : IsCompact K := (isCompact_closedBall (0:Space) r).image (finitePoint_openEmbedding o).continuous
  have atInf : o∉K := fun h => ((finitePoint_range o).le (image_subset_range _ _ h)) rfl
  have origin : finitePoint o 0∈K := mem_image_of_mem _ (mem_closedBall_self rp.le)
  exact move_in_spherical_open compact.isClosed.isOpen_compl
    (compactified_complement o (isCompact_closedBall _ _) (euclidean_exterior_connected rp))
    (o:=finitePoint o 0) (fun h => h origin) out atInf

end
end TrexagonTransfer
