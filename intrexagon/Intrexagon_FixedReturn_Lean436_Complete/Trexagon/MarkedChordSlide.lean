import TrexagonCompat
import Trefoil.AngleSlide

namespace Trefoil.Tangle
open Set Metric Filter
open scoped Topology NNReal
noncomputable section

private theorem dist_edge_eq (A B : Space) (u v : ℝ) :
    dist (edge A B u) (edge A B v) = |u-v| * ‖B-A‖ := by
  rw [dist_eq_norm,show edge A B u-edge A B v = (u-v) • (B-A) by unfold edge; module,
    norm_smul,Real.norm_eq_abs]

theorem chord_parameter_injective {A B : Space} (ab : A ≠ B) : Function.Injective (edge A B) := by
  intro u v eq
  have h := dist_edge_eq A B u v
  rw [eq,dist_self] at h
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab.symm))))

theorem chord_foot_slide {A B : Space} (ab : A≠B) {c d h : ℝ}
    (hp : 0<h) (close : |d-c| ≤ h/2) :
    ∃ (H : Time → Space ≃ₜ Space) (f : ℝ → ℝ),
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, h*‖B-A‖ ≤ dist x (edge A B c) → H t x=x) ∧
      Continuous f ∧ StrictMono f ∧ f c=d ∧
      (∀ u, h ≤ |u-c| → f u=u) ∧
      ∀ u, H 1 (edge A B u)=edge A B (f u) := by
  let R := h*‖B-A‖
  have npos : 0<‖B-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  have rp : 0<R := mul_pos hp npos
  let P := edge A B c
  let w (x : Space) := max (R-dist x P) 0
  have lip : LipschitzWith 1 w := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_dist_sub_le x y _
  let V := ((d-c)/R) • (B-A)
  have small : ‖V‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos rp,div_mul_eq_mul_div,div_le_iff₀ rp]
    change _ ≤ 1/2*(h*‖B-A‖)
    nlinarith [mul_le_mul_of_nonneg_right close npos.le]
  have lipD : LipschitzWith (1/2) (fun x => w x • V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←Real.dist_eq]
    have W : dist (w x) (w y) ≤ dist x y := by simpa using! lip.dist_le_mul x y
    exact (mul_le_mul W small (norm_nonneg _) dist_nonneg).trans_eq (by norm_num;ring)
  obtain ⟨H,cf,ci,act⟩ := small_displacement_motion
    (show (1/2:ℝ≥0)<1 by apply NNReal.coe_lt_coe.mp; norm_num) lipD
  let f (u : ℝ) := u+w (edge A B u)*((d-c)/R)
  have onLine (u) : H 1 (edge A B u)=edge A B (f u) := by
    rw [act]; change _+(1:ℝ) • _=_
    rw [one_smul]; dsimp [f,V]; unfold edge; module
  have cf' : Continuous f := by
    have cw := lip.continuous
    dsimp [f,edge]; fun_prop
  have inj : Function.Injective f := by
    intro u v eq
    apply chord_parameter_injective ab
    apply (H 1).injective
    rw [onLine,onLine,eq]
  have out (u) (hu : h≤|u-c|) : f u=u := by
    have far : R ≤ dist (edge A B u) P := by
      rw [dist_edge_eq]; exact mul_le_mul_of_nonneg_right hu npos.le
    simp [f,w,max_eq_right (sub_nonpos.mpr far)]
  have mono : StrictMono f := by
    rcases cf'.strictMono_of_inj inj with m|m
    · exact m
    · have a : f (c-h)=c-h := out _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hp])
      have b : f (c+h)=c+h := out _ (by rw [add_sub_cancel_left,abs_of_pos hp])
      have bad := m (show c-h<c+h by linarith)
      linarith
  refine ⟨H,f,cf,ci,?_,?_,cf',mono,?_,out,onLine⟩
  · intro x; simp [act]
  · intro t x hx; change R ≤ dist x P at hx; simp [act,w,max_eq_right (sub_nonpos.mpr hx)]
  · dsimp [f,w,P]; rw [dist_self,sub_zero,max_eq_left rp.le]
    field_simp [rp.ne'] <;> ring

theorem chord_two_feet {A B : Space} (ab : A≠B) {l r l' r' h : ℝ}
    (hp : 0<h) (separate : l+2*h≤r)
    (nearL : |l'-l|≤h/2) (nearR : |r'-r|≤h/2) :
    ∃ (H : Time → Space ≃ₜ Space) (f : ℝ → ℝ),
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, h*‖B-A‖ ≤ dist x (edge A B l) →
        h*‖B-A‖ ≤ dist x (edge A B r) → H t x=x) ∧
      StrictMono f ∧ f l=l' ∧ f r=r' ∧
      (∀ u, h≤|u-l| → h≤|u-r| → f u=u) ∧
      (∀ u, H 1 (edge A B u)=edge A B (f u)) ∧
      ∀ u v, u≤v → H 1 '' (edge A B '' Icc u v)=edge A B '' Icc (f u) (f v) := by
  obtain ⟨F,f,cf,ci,zF,fixF,cf',mf,fl,of',lineF⟩ := chord_foot_slide ab hp nearL
  obtain ⟨G,g,cg,cj,zG,fixG,cg',mg,gr,og,lineG⟩ := chord_foot_slide ab hp nearR
  let H (t : Time) := (F t).trans (G t)
  have onLine (u) : H 1 (edge A B u)=edge A B ((g ∘ f) u) := by
    change G 1 (F 1 _)=_; rw [lineF,lineG]; rfl
  have gf := mg.comp mf
  refine ⟨H,g ∘ f,cg.comp (continuous_fst.prodMk cf),ci.comp (continuous_fst.prodMk cj),
    ?_,?_,gf,?_,?_,?_,onLine,?_⟩
  · intro x; change G 0 (F 0 x)=x; rw [zF,zG]
  · intro t x hl hr; change G t (F t x)=x; rw [fixF t x hl,fixG t x hr]
  · change g (f l)=l'; rw [fl]; apply og
    linarith [(abs_le.mp nearL).2,neg_le_abs (l'-r)]
  · change g (f r)=r'; rw [of' r (by linarith [le_abs_self (r-l)]),gr]
  · intro u hl hr; change g (f u)=u; rw [of' u hl,og u hr]
  · intro u v huv
    have eq : (g ∘ f) '' Icc u v=Icc ((g ∘ f) u) ((g ∘ f) v) := by
      apply Subset.antisymm _ (intermediate_value_Icc huv ((cg'.comp cf').continuousOn))
      rintro _ ⟨s,hs,rfl⟩
      exact ⟨gf.monotone hs.1,gf.monotone hs.2⟩
    rw [←eq,image_image,image_image]
    exact image_congr (fun s _ => onLine s)

end
end Trefoil.Tangle
