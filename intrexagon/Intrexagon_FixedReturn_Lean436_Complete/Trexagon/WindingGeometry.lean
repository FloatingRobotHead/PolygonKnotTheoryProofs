import TrexagonCompat
import MeridianWinding

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section

noncomputable def segmentPath (X Y : Space) : Path X Y where
  toFun t := edge X Y t
  continuous_toFun := by unfold edge; fun_prop
  source' := by simp [edge]
  target' := by simp [edge]

noncomputable def cornerPath (P A L : Space) {h : ℝ} (hu : h≤1) : Path A L where
  toFun t := Tangle.cornerArc P A L h (2*(t:ℝ)-1)
  continuous_toFun := by unfold Tangle.cornerArc; fun_prop
  source' := by simpa using! (Tangle.corner_endpoints P A L hu).1
  target' := by simpa only [Set.Icc.coe_one,mul_one,show (2:ℝ)-1=1 by norm_num] using! (Tangle.corner_endpoints P A L hu).2

theorem cornerPath_range (P A L : Space) {h : ℝ} (hu : h≤1) :
    range (cornerPath P A L hu)=Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1 := by
  ext z; constructor
  · rintro ⟨s,rfl⟩
    exact ⟨2*(s:ℝ)-1,⟨by linarith [s.property.1],by linarith [s.property.2]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨⟨(t+1)/2,by constructor <;> linarith [ht.1,ht.2]⟩,?_⟩
    change Tangle.cornerArc _ _ _ _ (2*((t+1)/2)-1)=_
    rw [show 2*((t+1)/2)-1=t by ring]

theorem meridian_height_affine (M : Space →L[ℝ] ℝ) (P X Y : Space) (s : ℝ) :
    M (edge X Y s-P)=(1-s)*M (X-P)+s*M (Y-P) := by
  rw [show edge X Y s-P=(1-s) • (X-P)+s • (Y-P) by unfold edge; module]; simp

theorem winding_on_piercing_segment {X Y P : Space} (q : Path Y X)
    (F : C(Space,ℂ)) (M : Space →L[ℝ] ℝ) (rim : Set Space) (zero : F ⁻¹' {0}=rim)
    (height : ∀ x, (F x).im=M (x-P)) (start : M (X-P)≠0)
    {k : ℝ} (hk : k∈Ioo (0:ℝ) 1) (hit : F (edge X Y k)∈closedRay)
    (away : F (edge X Y k)≠0) (clear : ∀ t, F (q t)∉closedRay) :
    UnitMeridianWinding (seg X Y ∪ range q) rim := by
  have affine (s) : (F (edge X Y s)).im = (1-s)*M (X-P)+s*M (Y-P) := by
    rw [height,meridian_height_affine]
  have atK := hit.1
  rw [affine] at atK
  have diff : M (Y-P)-M (X-P)≠0 := by
    intro he; rw [sub_eq_zero.mp he] at atK
    apply start; linarith only [atK]
  have atS (s : ℝ) : (F (edge X Y s)).im=0 → s=k := by
    rw [affine]; intro eq
    have e : (s-k)*(M (Y-P)-M (X-P))=0 := by linear_combination eq-atK
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right diff)
  have re : 0<(F (edge X Y k)).re := by
    apply lt_of_le_of_ne hit.2
    intro e; apply away; exact Complex.ext e.symm hit.1
  apply winding_of_two_slits (segmentPath X Y) q F rim zero
  · intro s
    change F (edge X Y s) ∈ Complex.slitPlane
    by_cases z : (F (edge X Y s)).im=0
    · left; rwa [atS s z]
    · exact Or.inr z
  · intro t
    change -(F (q t)) ∈ Complex.slitPlane
    by_cases z : (F (q t)).im=0
    · left; rw [Complex.neg_re,neg_pos]; exact lt_of_not_ge (fun nn => clear t ⟨z,nn⟩)
    · right; simpa using! z
  · rw [height,height]
    rcases lt_or_gt_of_ne start with a|a
    · apply mul_neg_of_neg_of_pos a
      by_contra! bad
      linarith only [atK,mul_neg_of_pos_of_neg (sub_pos.mpr hk.2) a,mul_nonpos_of_nonneg_of_nonpos hk.1.le bad]
    · apply mul_neg_of_pos_of_neg a
      by_contra! bad
      linarith only [atK,mul_pos (sub_pos.mpr hk.2) a,mul_nonneg hk.1.le bad]

theorem winding_obstructs_contraction {loop rim : Set Space} (wind : UnitMeridianWinding loop rim) :
    ∃ (x : Space) (p : Path x x), range p=loop ∧
      ¬ ∃ D : C(Time × Time,Space), (∀ t, D (0,t)=p t) ∧
        (∀ s, D (s,0)=D (s,1)) ∧ (∀ t, D (1,t)=D (1,0)) ∧
        (∀ z, D z∉rim) := by
  obtain ⟨x,p,F,L,ran,zero,nz,init,law,turn⟩ := wind
  refine ⟨x,p,ran,?_⟩
  rintro ⟨D,top,sides,bottom,off⟩
  let g := F.comp D
  have gn (z) : g z≠0 := by intro e; apply off z; rw [←zero]; exact e
  obtain ⟨A,expA,a0,_⟩ := Tangle.lift_normal_motion g gn
  have same (s) : A (s,0)=A (s,1) := by
    let B (i : Time) := A.comp (⟨fun s => (s,i),continuous_id.prodMk continuous_const⟩ : C(Time,Time × Time))
    have eq : B 0=B 1 := by
      apply Tangle.based_log_unique
      · exact (a0 0).trans (a0 1).symm
      · intro t
        apply mul_right_cancel₀ (gn (0,0))
        have at0 : g (0,0)=g (0,1) := congrArg F (sides 0)
        change Complex.exp (A (t,0))*_=Complex.exp (A (t,1))*_
        calc
          _ = g (t,0) := expA _
          _ = g (t,1) := congrArg F (sides t)
          _ = _ := by rw [at0]; exact (expA (t,1)).symm
    exact DFunLike.congr_fun eq s
  let final : C(Time,ℂ) := A.comp ⟨fun t => (1,t),continuous_const.prodMk continuous_id⟩ + L
  have fixed (t : Time) : Complex.exp (final t)*F x = g (1,0) := by
    change Complex.exp (A (1,t)+L t)*F x=_
    rw [Complex.exp_add,mul_assoc,law,←top]
    exact (expA (1,t)).trans (congrArg F (bottom t))
  have fx : F x≠0 := by simpa using! nz 0
  have constant : final=ContinuousMap.const Time (final 0) := by
    apply Tangle.based_log_unique final (ContinuousMap.const Time (final 0)) rfl
    intro t; exact mul_right_cancel₀ fx ((fixed t).trans (fixed 0).symm)
  have ends := DFunLike.congr_fun constant (1:Time)
  change A (1,1)+L 1=A (1,0)+L 0 at ends
  rw [same 1,init,add_zero] at ends
  have zeroTurn : L 1=0 := by linear_combination ends
  have period : (2*(Real.pi:ℂ)*Complex.I)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rcases turn with e|e
  · exact period (e ▸ zeroTurn)
  · exact (neg_ne_zero.mpr period) (e ▸ zeroTurn)

theorem winding_not_sphere_separated {loop rim : Set Space} (wind : UnitMeridianWinding loop rim) :
    ¬SphereSeparated loop rim := by
  obtain ⟨x,p,ran,obstruct⟩ := winding_obstructs_contraction wind
  rintro ⟨H,r,rp,inside,outside⟩
  let D : C(Time × Time,Space) :=
    ⟨fun z => H.symm ((1-(z.1:ℝ)) • H (p z.2)),by fun_prop⟩
  apply obstruct
  refine ⟨D,?_,?_,?_,?_⟩
  · intro t; simp [D]
  · intro t; simp [D]
  · intro t; simp [D]
  · intro z bad
    have inBall := inside (x:=p z.2) (ran ▸ mem_range_self z.2)
    have notIn := outside bad
    apply notIn
    change H (H.symm ((1-(z.1:ℝ)) • H (p z.2))) ∈ Metric.closedBall 0 r
    rw [H.apply_symm_apply,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
    have lt : ‖H (p z.2)‖ < r := by simpa [Metric.mem_ball] using! inBall
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [z.1.property.1])).trans lt.le

end
end Trefoil.OneHole.Extraction
