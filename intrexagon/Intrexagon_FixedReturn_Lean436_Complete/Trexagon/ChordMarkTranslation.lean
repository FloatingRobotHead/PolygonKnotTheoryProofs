import TrexagonCompat
import MarkedChordSlide

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

private theorem marked_chord_distance (A B : Space) (u v : ℝ) :
    dist (edge A B u) (edge A B v)=|u-v| * ‖B-A‖ := by
  rw [dist_eq_norm,show edge A B u-edge A B v=(u-v) • (B-A) by unfold edge; module,
    norm_smul,Real.norm_eq_abs]

theorem chord_foot_slide_translation {A B : Space} (ab : A≠B)
    {c d h : ℝ} (hp : 0<h) (close : |d-c|≤h/4) :
    ∃ (H : Space ≃ₜ Space) (f : ℝ → ℝ),
      (∀ x, h*‖B-A‖≤dist x (edge A B c) → H x=x) ∧
      Continuous f ∧ StrictMono f ∧ f c=d ∧
      (∀ u, h≤|u-c| → f u=u) ∧
      (∀ u, H (edge A B u)=edge A B (f u)) ∧
      ∀ x∈ball (edge A B c) (h*‖B-A‖/2),
        H x=x+(edge A B d-edge A B c) := by
  let R := h*‖B-A‖
  have npos : 0<‖B-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  have rp : 0<R := mul_pos hp npos
  let P := edge A B c
  let w (x : Space) := min (R/2) (max (R-dist x P) 0)
  have lip : LipschitzWith 1 w := by
    apply LipschitzWith.const_min
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_dist_sub_le x y _
  let V := (2*(d-c)/R) • (B-A)
  have vectorSmall : ‖V‖≤1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos rp,div_mul_eq_mul_div,div_le_iff₀ rp]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change _≤1/2*(h*‖B-A‖)
    nlinarith [mul_le_mul_of_nonneg_right close npos.le]
  have lipD : LipschitzWith (1/2) (fun x => w x • V) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,←sub_smul,norm_smul,Real.norm_eq_abs,←Real.dist_eq]
    have weight : dist (w x) (w y)≤dist x y := by simpa using! lip.dist_le_mul x y
    exact (mul_le_mul weight vectorSmall (norm_nonneg _) dist_nonneg).trans_eq (by norm_num; ring)
  obtain ⟨J,_,_,act⟩ := small_displacement_motion
    (show (1/2:ℝ≥0)<1 by apply NNReal.coe_lt_coe.mp; norm_num) lipD
  let H := J 1
  have action (x : Space) : H x=x+w x • V := by simpa [H] using! act 1 x
  let f (u : ℝ) := u+w (edge A B u)*(2*(d-c)/R)
  have onLine (u : ℝ) : H (edge A B u)=edge A B (f u) := by
    rw [action]
    dsimp [f,V]
    unfold edge
    module

  have cont : Continuous f := by
    have cw := lip.continuous
    dsimp [f,edge]
    fun_prop
  have out (u : ℝ) (hu : h≤|u-c|) : f u=u := by
    have far : R≤dist (edge A B u) P := by
      rw [marked_chord_distance]
      exact mul_le_mul_of_nonneg_right hu npos.le
    simp [f,w,max_eq_right (sub_nonpos.mpr far),min_eq_right (half_pos rp).le]
  have mono : StrictMono f := by
    have inj : Function.Injective f := by
      intro u v eq
      apply chord_parameter_injective ab
      apply H.injective
      rw [onLine,onLine,eq]
    rcases cont.strictMono_of_inj inj with mono|anti
    · exact mono
    · have lo := out (c-h) (by rw [sub_sub_cancel_left,abs_neg,abs_of_pos hp])
      have hi := out (c+h) (by rw [add_sub_cancel_left,abs_of_pos hp])
      have bad := anti (show c-h<c+h by linarith)
      linarith
  refine ⟨H,f,?_,cont,mono,?_,out,onLine,?_⟩
  · intro x far
    change R≤dist x P at far
    simp [action,w,max_eq_right (sub_nonpos.mpr far),min_eq_right (half_pos rp).le]
  · dsimp [f,w,P]
    rw [dist_self,sub_zero,max_eq_left rp.le,min_eq_left (by linarith : R/2≤R)]
    field_simp [rp.ne'] <;> ring
  · intro x near
    have inside : dist x P<R/2 := near
    have positive : 0≤R-dist x P := by linarith
    rw [action]
    dsimp [w]
    rw [max_eq_left positive,min_eq_left (by linarith : R/2≤R-dist x P)]
    dsimp [V]
    rw [smul_smul,show R/2*(2*(d-c)/R)=d-c by field_simp [rp.ne'] <;> ring]
    unfold edge
    module

theorem inverse_of_local_translation (H : Space ≃ₜ Space) {P Q : Space} {δ : ℝ}
    (translate : ∀ x∈ball P δ, H x=x+(Q-P)) :
    ∀ y∈ball Q δ, H.symm y=y+(P-Q) := by
  intro y hy
  have member : y+(P-Q)∈ball P δ := by
    change dist (y+(P-Q)) P<δ
    rw [dist_eq_norm,show y+(P-Q)-P=y-Q by abel,←dist_eq_norm]
    exact hy
  have action := translate (y+(P-Q)) member
  have eq : H (y+(P-Q))=y := by simpa only [show y+(P-Q)+(Q-P)=y by abel] using! action
  exact (congrArg H.symm eq).symm.trans (H.symm_apply_apply _)

theorem chord_mark_slide_on_clear_subarc {A B : Space} (ab : A≠B)
    {c d : ℝ} {S : Set Space} (closed : IsClosed S) (fixedA : A∈S) (fixedB : B∈S)
    (clear : Disjoint (edge A B '' Icc (min c d) (max c d)) S) :
    ∃ (H : Space ≃ₜ Space) (δ : ℝ), 0<δ ∧
      (∀ x∈S, H x=x) ∧
      H '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1 ∧
      (∀ x∈ball (edge A B c) δ, H x=x+(edge A B d-edge A B c)) ∧
      (∀ y∈ball (edge A B d) δ, H.symm y=y+(edge A B c-edge A B d)) := by
  have compact : IsCompact (edge A B '' Icc (min c d) (max c d)) :=
    isCompact_Icc.image (by unfold edge; fun_prop)
  obtain ⟨ρ,ρpos,gap⟩ := Metric.exists_pos_forall_lt_edist compact closed clear
  let r : ℝ := ρ
  have rp : 0<r := ρpos
  have npos : 0<‖B-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ab.symm)
  let h := r/(2*‖B-A‖)
  have hp : 0<h := div_pos rp (by positivity)
  have hr : h*‖B-A‖=r/2 := by dsimp [h]; field_simp [npos.ne'] <;> ring
  have separated {u : ℝ} (hu : u∈Icc (min c d) (max c d)) {x : Space} (hx : x∈S) :
      h*‖B-A‖≤dist x (edge A B u) := by
    have g := gap (edge A B u) ⟨u,hu,rfl⟩ x hx
    rw [edist_nndist,ENNReal.coe_lt_coe] at g
    have small : r<dist (edge A B u) x := g
    rw [hr,dist_comm]
    linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4*|d-c|/h+1)
  have Npos : 0<(N:ℝ) := by linarith [div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (abs_nonneg (d-c))) hp.le]
  let step : ℝ := (d-c)/(N:ℝ)
  let mark (n : ℕ) := c+(n:ℝ)*step
  have stepSmall : |step|≤h/4 := by
    have bound := (div_lt_iff₀ hp).mp (show 4*|d-c|/h<(N:ℝ) by linarith)
    rw [show |step|=|d-c|/(N:ℝ) by dsimp [step]; rw [abs_div,abs_of_pos Npos]]
    apply (div_le_iff₀ Npos).mpr
    linarith
  have first : mark 0=c := by simp [mark]
  have last : mark N=d := by dsimp [mark,step]; field_simp [Npos.ne'] <;> ring
  have member (n : ℕ) (hn : n≤N) : mark n∈Icc (min c d) (max c d) := by
    have ratio : (n:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by positivity) Npos.le,(div_le_one Npos).mpr (by exact_mod_cast hn)⟩
    have formula : mark n=(1-(n:ℝ)/(N:ℝ))*c+((n:ℝ)/(N:ℝ))*d := by dsimp [mark,step]; ring
    rw [formula]
    exact (convex_Icc (min c d) (max c d))
      ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
      (sub_nonneg.mpr ratio.2) ratio.1 (by ring)
  let δ := h*‖B-A‖/2
  have δpos : 0<δ := half_pos (mul_pos hp npos)
  have chain (n : ℕ) (hn : n≤N) :
      ∃ H : Space ≃ₜ Space, (∀ x∈S, H x=x) ∧
        H '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1 ∧
        ∀ x∈ball (edge A B c) δ, H x=x+(edge A B (mark n)-edge A B c) := by
    induction n with
    | zero =>
      refine ⟨Homeomorph.refl Space,fun _ _ => rfl,?_,?_⟩
      · simp
      · intro x _
        simp [first]
    | succ n ih =>
      have nle : n≤N := Nat.le_of_succ_le hn
      obtain ⟨F,fixed,whole,translate⟩ := ih nle
      have close : |mark (n+1)-mark n|≤h/4 := by
        simpa [mark,Nat.cast_succ,add_mul,add_sub_add_left_eq_sub,add_sub_cancel_left] using! stepSmall
      obtain ⟨G,f,out,cont,mono,_,_,line,localTranslation⟩ := chord_foot_slide_translation ab hp close
      have fixedG (x : Space) (hx : x∈S) : G x=x := out x (separated (member n nle) hx)
      have fzero : f 0=0 := chord_parameter_injective ab (by
        rw [←line]
        simpa [edge] using! fixedG A fixedA)
      have fone : f 1=1 := chord_parameter_injective ab (by
        rw [←line]
        simpa [edge] using! fixedG B fixedB)
      have interval : f '' Icc (0:ℝ) 1=Icc (0:ℝ) 1 := by
        apply Subset.antisymm
        · rintro _ ⟨u,hu,rfl⟩
          simpa [fzero,fone] using! And.intro (mono.monotone hu.1) (mono.monotone hu.2)
        · simpa only [fzero,fone] using! intermediate_value_Icc zero_le_one cont.continuousOn
      have wholeG : G '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1 := by
        rw [image_image,show (fun x => G (edge A B x))=edge A B ∘ f from funext line,
          image_comp,interval]
      refine ⟨F.trans G,fun x hx => by change G (F x)=x; rw [fixed x hx,fixedG x hx],?_,?_⟩
      · change (G ∘ F) '' _=_
        rw [image_comp,whole,wholeG]
      · intro x hx
        have near : F x∈ball (edge A B (mark n)) δ := by
          rw [translate x hx]
          change dist (x+(edge A B (mark n)-edge A B c)) (edge A B (mark n))<δ
          rw [dist_eq_norm,show x+(edge A B (mark n)-edge A B c)-edge A B (mark n)=x-edge A B c by abel,
            ←dist_eq_norm]
          exact hx
        change G (F x)=_
        rw [localTranslation (F x) near,translate x hx]
        abel
  obtain ⟨H,fixed,whole,translate⟩ := chain N le_rfl
  rw [last] at translate
  exact ⟨H,δ,δpos,fixed,whole,translate,inverse_of_local_translation H translate⟩

end
end Trefoil.Tangle
