import TrexagonCompat
import Trefoil.AngleSlide

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology

structure Fan where
  O : Space
  D : Space →L[ℝ] ℝ
  N : Space →L[ℝ] ℝ
  V : C(ℝ,Space)
  floor : ℝ
  positive : 0<floor
  depthBound : ∀ h, floor≤D (V h)
  bound : ℝ
  size : ∀ h, ‖V h‖≤bound

namespace Fan
noncomputable def angle (F : Fan) (x : Space) := F.N (x-F.O) / F.D (x-F.O)
noncomputable def scale (F : Fan) (x : Space) := F.D (x-F.O) / F.D (F.V (F.angle x))
noncomputable def err (F : Fan) (x : Space) := (F.scale x)⁻¹ • (x-F.O) - F.V (F.angle x)
noncomputable def move (F : Fan) (x : Space) (h : ℝ) :=
  x+F.scale x • (F.V h-F.V (F.angle x))

theorem depth_pos (F : Fan) (h : ℝ) : 0<F.D (F.V h) := F.positive.trans_le (F.depthBound h)

theorem move_same (F : Fan) (x : Space) : F.move x (F.angle x)=x := by simp [move]

theorem move_plane (F : Fan) {x : Space} (h : F.D (x-F.O)=0) (q : ℝ) : F.move x q=x := by simp [move,scale,h]

theorem at_ray (F : Fan) {h k : ℝ} (hk : k≠0) (valid : F.N (F.V h)=h*F.D (F.V h)) :
    F.angle (F.O+k • F.V h)=h ∧ F.scale (F.O+k • F.V h)=k ∧ F.err (F.O+k • F.V h)=0 := by
  have p := (F.depth_pos h).ne'
  have ang : F.angle (F.O+k • F.V h)=h := by
    simp only [angle,add_sub_cancel_left,map_smul,smul_eq_mul,valid];field_simp [hk,p] <;> ring
  have sc : F.scale (F.O+k • F.V h)=k := by simp [scale,ang,p]
  exact ⟨ang,sc,by simp [err,sc,ang,smul_smul,hk]⟩

theorem move_ray (F : Fan) {h : ℝ} (valid : F.N (F.V h)=h*F.D (F.V h)) (k dest : ℝ) :
    F.move (F.O+k • F.V h) dest=F.O+k • F.V dest := by
  by_cases zero : k=0
  · subst k; simp [move,scale]
  obtain ⟨A,S,_⟩ := F.at_ray zero valid
  simp [move,A,S,smul_sub]

private theorem coords_move (F : Fan) {x : Space} (nonzero : F.D (x-F.O)≠0) {h : ℝ}
    (old : F.N (F.V (F.angle x))=F.angle x*F.D (F.V (F.angle x)))
    (new : F.N (F.V h)=h*F.D (F.V h)) :
    F.angle (F.move x h)=h ∧ F.scale (F.move x h)=F.scale x ∧ F.err (F.move x h)=F.err x := by
  have sc : F.scale x≠0 := div_ne_zero nonzero (F.depth_pos _).ne'
  have base : F.scale x*F.D (F.V (F.angle x))=F.D (x-F.O) := div_mul_cancel₀ _ (F.depth_pos _).ne'
  have proj : F.angle x*F.D (x-F.O)=F.N (x-F.O) := div_mul_cancel₀ _ nonzero
  have vec : F.move x h-F.O=(x-F.O)+F.scale x • (F.V h-F.V (F.angle x)) := by unfold move;abel
  have d : F.D (F.move x h-F.O)=F.scale x*F.D (F.V h) := by
    rw [vec,map_add,map_smul,F.D.map_sub (F.V h)];change _+F.scale x*(_-_)=_;linarith only [base]
  have n : F.N (F.move x h-F.O)=h*(F.scale x*F.D (F.V h)) := by
    rw [vec,map_add,map_smul,F.N.map_sub (F.V h),old,new]
    change F.N (x-F.O)+F.scale x*(h*F.D (F.V h)-F.angle x*F.D (F.V (F.angle x)))=_
    linear_combination -proj - F.angle x*base
  have ang : F.angle (F.move x h)=h := by rw [angle,d,n,mul_div_cancel_right₀ _ (mul_ne_zero sc (F.depth_pos _).ne')]
  have rat : F.scale (F.move x h)=F.scale x := by rw [scale,ang,d,mul_div_cancel_right₀ _ (F.depth_pos _).ne']
  refine ⟨ang,rat,?_⟩
  simp only [err,rat,ang,vec,smul_add,smul_smul,inv_mul_cancel₀ sc,one_smul]
  abel

private theorem continuous_move (F : Fan) (w : Time → ℝ → ℝ → Space → ℝ)
    (hw : Continuous (fun p : Time × ℝ × ℝ × Space => w p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Continuous (fun p : Time × Space => F.move p.2 (w p.1 (F.angle p.2) (F.scale p.2) (F.err p.2))) := by
  have depth : Continuous (fun p : Time × Space => F.D (p.2-F.O)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases zero : F.D (z.2-F.O)=0
  · let v (p : Time × Space) := F.scale p.2 •
      (F.V (w p.1 (F.angle p.2) (F.scale p.2) (F.err p.2))-F.V (F.angle p.2))
    have bound (p : Time × Space) : ‖v p‖ ≤ |F.D (p.2-F.O)|/F.floor*(2*F.bound) := by
      rw [show ‖v p‖=|F.scale p.2| * ‖F.V (w p.1 (F.angle p.2) (F.scale p.2) (F.err p.2))-F.V (F.angle p.2)‖
        from norm_smul _ _]
      apply mul_le_mul
      · rw [scale,abs_div,abs_of_pos (F.depth_pos _)]
        exact div_le_div_of_nonneg_left (abs_nonneg _) F.positive (F.depthBound _)
      · exact (norm_sub_le ..).trans (by linarith [F.size (w p.1 (F.angle p.2) (F.scale p.2) (F.err p.2)),F.size (F.angle p.2)])
      · exact norm_nonneg _
      · exact div_nonneg (abs_nonneg _) F.positive.le
    have lim : Tendsto v (𝓝 z) (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _) bound
      simpa only [zero,abs_zero,zero_div,zero_mul] using! ((depth.continuousAt (x := z)).tendsto.abs.div_const F.floor).mul_const (2*F.bound)
    change Tendsto _ _ (𝓝 (F.move z.2 _))
    rw [F.move_plane zero]
    simpa only [add_zero] using! (continuous_snd.continuousAt.tendsto (x := z)).add lim
  · have ang : ContinuousAt (fun p : Time × Space => F.angle p.2) z := (F.N.continuous.comp (continuous_snd.sub continuous_const)).continuousAt.div depth.continuousAt zero
    have sc : ContinuousAt (fun p : Time × Space => F.scale p.2) z :=
      depth.continuousAt.div (F.D.continuous.continuousAt.comp (F.V.continuous.continuousAt.comp ang)) (F.depth_pos _).ne'
    have err : ContinuousAt (fun p : Time × Space => F.err p.2) z := by
      have sn : F.scale z.2≠0 := div_ne_zero zero (F.depth_pos _).ne'
      exact (sc.inv₀ sn |>.smul (continuous_snd.continuousAt.sub continuousAt_const)).sub (F.V.continuous.continuousAt.comp ang)
    have coord := continuous_fst.continuousAt.prodMk (ang.prodMk (sc.prodMk err))
    exact continuous_snd.continuousAt.add (sc.smul ((F.V.continuous.continuousAt.comp
      (hw.continuousAt.comp coord)).sub (F.V.continuous.continuousAt.comp ang)))

set_option maxHeartbeats 500000 in
theorem lift_maps (F : Fan) (l r : ℝ) (valid : ∀ h ∈ Ioo l r, F.N (F.V h)=h*F.D (F.V h))
    (g : Time → ℝ → Space → ℝ ≃ₜ ℝ)
    (outside : ∀ t k e h, h ∉ Ioo l r → g t k e h=h)
    (inside : ∀ t k e h, h ∈ Ioo l r → g t k e h∈Ioo l r)
    (start : ∀ k e h, g 0 k e h=h)
    (cg : Continuous (fun p : Time × ℝ × ℝ × Space => g p.1 p.2.2.1 p.2.2.2 p.2.1))
    (ci : Continuous (fun p : Time × ℝ × ℝ × Space => (g p.1 p.2.2.1 p.2.2.2).symm p.2.1))
    : ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      ∀ t x, H t x=F.move x (g t (F.scale x) (F.err x) (F.angle x)) := by
  let act (f : ℝ → Space → ℝ ≃ₜ ℝ) (x : Space) := F.move x (f (F.scale x) (F.err x) (F.angle x))
  have cancel (f : ℝ → Space → ℝ ≃ₜ ℝ)
      (out : ∀ k e h, h∉Ioo l r → f k e h=h)
      (ins : ∀ k e h, h∈Ioo l r → f k e h∈Ioo l r) (x : Space) :
      act (fun k e => (f k e).symm) (act f x)=x := by
    as_aux_lemma =>
      by_cases zero : F.D (x-F.O)=0
      · dsimp only [act];rw [F.move_plane zero,F.move_plane zero]
      let dest := f (F.scale x) (F.err x) (F.angle x)
      by_cases yes : F.angle x∈Ioo l r
      · obtain ⟨A,B,C⟩ := F.coords_move zero (valid _ yes) (valid dest (ins _ _ _ yes))
        change F.move (F.move x dest) (_)=_
        rw [A,B,C,show ((f (F.scale x) (F.err x)).symm dest)=F.angle x from (f _ _).symm_apply_apply _]
        change (F.move x dest)+F.scale (F.move x dest) • (F.V (F.angle x)-F.V (F.angle (F.move x dest)))=x
        rw [B,A];unfold move;simp only [smul_sub];abel
      · have id := out (F.scale x) (F.err x) (F.angle x) yes
        have inv := (f (F.scale x) (F.err x)).symm_apply_eq.mpr id.symm
        have fixed : act f x=x := by change F.move x _=x;rw [id,F.move_same]
        rw [fixed];exact (congrArg (F.move x) inv).trans (F.move_same x)
  have cf := F.continuous_move (fun t h k e => g t k e h) cg
  have cinv := F.continuous_move (fun t h k e => (g t k e).symm h) ci
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := act (g t), invFun := act (fun k e => (g t k e).symm)
    left_inv := by
      intro x
      exact cancel (g t) (outside t) (inside t) x
    right_inv := by
      have out : ∀ k e h, h ∉ Ioo l r → (g t k e).symm h = h := by
        intro k e h out
        exact (g t k e).symm_apply_eq.mpr (outside t k e h out).symm
      have ins : ∀ k e h, h ∈ Ioo l r → (g t k e).symm h ∈ Ioo l r := by
        intro k e h insideH
        apply Classical.byContradiction
        intro n
        have id := outside t k e ((g t k e).symm h) n
        rw [(g t k e).apply_symm_apply] at id
        exact n (id ▸ insideH)
      intro x
      simpa only [Homeomorph.symm_symm] using! cancel (fun k e => (g t k e).symm) out ins x
    continuous_toFun := by
      have ht : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
      have hc := cf.comp ht
      exact hc
    continuous_invFun := by
      have ht : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
      have hc := cinv.comp ht
      exact hc }
  exact ⟨H,cf,cinv,fun x => (congrArg (F.move x) (start _ _ _)).trans (F.move_same x),fun _ _ => rfl⟩

theorem lift (F : Fan) (l r : ℝ) (valid : ∀ h ∈ Ioo l r, F.N (F.V h)=h*F.D (F.V h))
    (g : Time → ℝ → Space → ℝ ≃ₜ ℝ)
    (outside : ∀ t k e h, h ∉ Ioo l r → g t k e h=h)
    (inside : ∀ t k e h, h ∈ Ioo l r → g t k e h∈Ioo l r)
    (start : ∀ k e h, g 0 k e h=h)
    (cg : Continuous (fun p : Time × ℝ × ℝ × Space => g p.1 p.2.2.1 p.2.2.2 p.2.1))
    (ci : Continuous (fun p : Time × ℝ × ℝ × Space => (g p.1 p.2.2.1 p.2.2.2).symm p.2.1))
    (S : Set Space) :
    AmbientIsotopic S ((fun x => F.move x (g 1 (F.scale x) (F.err x) (F.angle x))) '' S) := by
  obtain ⟨H,cf,ci,zero,act⟩ := F.lift_maps l r valid g outside inside start cg ci
  exact ⟨H,cf,ci,zero,image_congr (fun x _ => act 1 x)⟩

end Fan
end Trefoil.Slide
