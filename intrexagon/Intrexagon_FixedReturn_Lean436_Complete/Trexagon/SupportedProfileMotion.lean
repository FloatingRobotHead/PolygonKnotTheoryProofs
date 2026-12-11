import TrexagonCompat
import RelativeCapProfiles

namespace Trefoil.Cap
open Set Metric
open scoped Topology NNReal

theorem fiber_shift_fixing_zeros (p : Space →L[ℝ] ℝ) (D : C(ℝ,Space)) (zero : ∀ s, p (D s)=0)
    (small : ∀ s, ‖D s‖ ≤ 1/2) (w : Space → ℝ) (lip : LipschitzWith 1 w) (S : Set Space) :
    AmbientIsotopicFixing {x | w x=0 ∨ D (p x)=0} S ((fun x => x + w x • D (p x)) '' S) := by
  let F (t : Time) (x : Space) := x+(t.val*w x) • D (p x)
  let f (z : Time × Space) (x : Space) := z.2-(z.1.val*w x) • D (p z.2)
  have contr (z : Time × Space) : ContractingWith (1/2) (f z) := by
    refine ⟨by apply NNReal.coe_lt_coe.mp; norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have L := lip.dist_le_mul y x
    rw [Real.dist_eq,dist_comm y x] at L
    have T := z.1.property.2
    change dist (z.2-_) (z.2-_) ≤ _
    rw [dist_eq_norm,sub_sub_sub_cancel_left,←sub_smul,←mul_sub,norm_smul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg z.1.property.1]
    calc
      _ ≤ 1 * dist x y * (1/2 : ℝ) := by
        apply mul_le_mul _ (small _) (norm_nonneg _) (by positivity)
        exact mul_le_mul T (by simpa using! L) (abs_nonneg _) zero_le_one
      _ = _ := by norm_num;ring
  let inv (z : Time × Space) := (contr z).fixedPoint (f z)
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f]; fun_prop)
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by
    have hw := lip.continuous
    dsimp [F]; fun_prop
  have same (t : Time) (x : Space) : p (F t x)=p x := by simp [F,zero]
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t, invFun := fun y => inv (t,y)
    left_inv := fun x => ((contr (t,F t x)).fixedPoint_unique (x := x) (by
      change F t x-(t.val*w x) • D (p (F t x))=x
      rw [same]; simp [F])).symm
    right_inv := fun y => by
      have eq := (contr (t,y)).fixedPoint_isFixedPt.eq
      change y-(t.val*w (inv (t,y))) • D (p y)=inv (t,y) at eq
      have h := congrArg p eq
      simp [zero] at h
      change inv (t,y)+(t.val*w (inv (t,y))) • D (p (inv (t,y)))=y
      rw [←h]; exact (eq_add_of_sub_eq eq).symm
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,ci,?_,?_,?_⟩
  · intro x; change x+(0*w x) • _=x; simp
  · intro t x hx
    change x+(t.val*w x) • D (p x)=x
    rcases hx with weight|direction
    · simp [weight]
    · simp [direction]
  · change (fun x => x+(1*w x) • _) '' S = _; simp

end Trefoil.Cap

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal
noncomputable section

theorem profile_interpolation_isotopy_supported (X U V : Space) (p : Space →L[ℝ] ℝ)
    (pu : p U=1) (pv : p V=0) (f g : C(ℝ,ℝ)) (a b B : ℝ)
    (bp : 0≤B) (bound : ∀ x, |g x-f x|≤B)
    (supported : ∀ x, x∉Icc a b → f x=g x)
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (profileStrip X U V f g a b) R) :
    AmbientIsotopicFixing (R ∪ {x | f (p x-p X)=g (p x-p X)})
      (profileArc X U V f '' Icc (-1:ℝ) 1)
      (profileArc X U V g '' Icc (-1:ℝ) 1) := by
  classical
  let S := profileStrip X U V f g a b
  have compact : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc).image
    dsimp [profileArc]
    fun_prop
  obtain ⟨d,dp,gap⟩ := Metric.exists_pos_forall_lt_edist compact closed clear
  let δ : ℝ := d
  have pos : 0<δ := dp
  let w (x : Space) := if R.Nonempty then min δ (infDist x R) else δ
  have lip : LipschitzWith 1 w := by
    by_cases h : R.Nonempty
    · simpa [w,h,min_comm] using! (lipschitz_infDist_pt R).min_const δ
    · simpa [w,h] using! (LipschitzWith.const' (K:=1) δ : LipschitzWith 1 (fun _ : Space => δ))
  have wr (x) (hx : x∈R) : w x=0 := by
    simp [w,show R.Nonempty from ⟨x,hx⟩,infDist_zero_of_mem hx,pos.le]
  have ws (x) (hx : x∈S) : w x=δ := by
    by_cases h : R.Nonempty
    · apply (if_pos h).trans
      apply min_eq_left
      apply (le_infDist h).mpr
      intro y hy
      have e := gap x hx y hy
      rw [edist_nndist,ENNReal.coe_lt_coe] at e
      exact (show (d:ℝ)<dist x y from e).le
    · simp [w,h]
  let path (t x : ℝ) := profileArc X U V (fun x => (1-t)*f x+t*g x) x
  let arc (t : ℝ) := path t '' Icc (-1:ℝ) 1
  have proj (t x : ℝ) : p (path t x)-p X=x := by
    simp [path,profileArc,pu,pv]
  have advance {s t : ℝ} (sp : 0≤s) (st : s≤t) (tu : t≤1)
      (step : (t-s)*B*‖V‖≤δ/2) : AmbientIsotopicFixing (R ∪ {x | f (p x-p X)=g (p x-p X)}) (arc s) (arc t) := by
    let D : C(ℝ,Space) := ⟨fun y => ((t-s)/δ*(g (y-p X)-f (y-p X))) • V,by fun_prop⟩
    have zero y : p (D y)=0 := by simp [D,pv]
    have small y : ‖D y‖≤1/2 := by
      change ‖((t-s)/δ*(g (y-p X)-f (y-p X))) • V‖≤1/2
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_div,
        abs_of_nonneg (sub_nonneg.mpr st),abs_of_pos pos]
      calc
        _ ≤ ((t-s)/δ*B)*‖V‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (bound (y-p X))
              (div_nonneg (sub_nonneg.mpr st) pos.le)) (norm_nonneg V)
        _ = ((t-s)*B*‖V‖)/δ := by ring
        _ ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
    let M (y : Space) := y+w y • D (p y)
    have point (x : ℝ) (_ : x∈Icc (-1:ℝ) 1) : M (path s x)=path t x := by
      change path s x+w (path s x) • (((t-s)/δ*(g (p (path s x)-p X)-f (p (path s x)-p X))) • V) = _
      rw [proj]
      by_cases inSupport : x∈Icc a b
      · rw [ws _ ⟨(s,x),⟨⟨sp,st.trans tu⟩,inSupport⟩,rfl⟩,smul_smul]
        have cancel : δ*((t-s)/δ*(g x-f x))=(t-s)*(g x-f x) := by field_simp
        rw [cancel]
        dsimp [path,profileArc]
        module
      · rw [supported x inSupport,sub_self,mul_zero,zero_smul,smul_zero,add_zero]
        dsimp [path,profileArc]
        rw [supported x inSupport]
        module
    obtain ⟨H,cf,ci,start,fixed,im⟩ := Cap.fiber_shift_fixing_zeros p D zero small w lip (arc s)
    refine ⟨H,cf,ci,start,?_,?_⟩
    · intro u x hx
      apply fixed u x
      rcases hx with original|same
      · exact Or.inl (wr x original)
      · refine Or.inr ?_
        change ((t-s)/δ*(g (p x-p X)-f (p x-p X))) • V=0
        rw [same,sub_self,mul_zero,zero_smul]
    · rw [im]
      change M '' (path s '' Icc (-1:ℝ) 1)=path t '' Icc (-1:ℝ) 1
      rw [←image_comp]
      exact image_congr point
  obtain ⟨N,hN⟩ := exists_nat_gt (2*B*‖V‖/δ+1)
  have hn : 0<(N:ℝ) := by
    linarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) bp)
      (norm_nonneg V)) pos.le]
  have smallStep : (1/(N:ℝ))*B*‖V‖≤δ/2 := by
    have h := (div_lt_iff₀ pos).mp (show 2*B*‖V‖/δ<N by linarith)
    rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith
  let time (n : ℕ) := (n:ℝ)/(N:ℝ)
  have chain (n : ℕ) (leN : n≤N) : AmbientIsotopicFixing (R ∪ {x | f (p x-p X)=g (p x-p X)}) (arc 0) (arc (time n)) := by
    induction n with
    | zero => simpa [time] using! AmbientIsotopicFixing.refl (R ∪ {x | f (p x-p X)=g (p x-p X)}) (arc 0)
    | succ n ih =>
      apply (ih (Nat.le_of_succ_le leN)).trans
      apply advance
      · exact div_nonneg (Nat.cast_nonneg _) hn.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hn.le
      · exact (div_le_one hn).mpr (by exact_mod_cast leN)
      · simpa [time,Nat.cast_succ,add_div] using! smallStep
  simpa [arc,path,profileArc,time,hn.ne'] using! chain N le_rfl

end
end Trefoil.Tangle
