import TrexagonCompat
import Trefoil.SmoothingIsotopy

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal ENNReal
open private strip_compact corner_projection from Trefoil.SmoothingIsotopy

noncomputable def cornerProfile (X A B : Space) (f : ℝ → ℝ) (x : ℝ) : Space :=
  X+((f x-x)/2) • (A-X)+((f x+x)/2) • (B-X)

theorem cornerProfile_balanced (X A B : Space) (h : ℝ) :
    cornerProfile X A B (fun x => max |x| h)=cornerArc X A B h := rfl

set_option maxHeartbeats 1600000 in

theorem corner_profile_general_isotopy (X A B : Space) (p : Space →L[ℝ] ℝ)
    (pa : p (A-X) = -1) (pb : p (B-X)=1)
    {l u : ℝ} (order : l≤u) (f : C(ℝ,ℝ))
    (bounds : ∀ x, max |x| l ≤ f x ∧ f x ≤ max |x| u)
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A B l u) R) :
    AmbientIsotopicFixing R (cornerProfile X A B f '' Icc (-1:ℝ) 1)
      (cornerArc X A B u '' Icc (-1:ℝ) 1) := by
  classical
  let S := movingStrip X A B l u
  obtain ⟨d,dp,gap⟩ := Metric.exists_pos_forall_lt_edist (strip_compact X A B l u) closed clear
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
  let V := ((1/2:ℝ) • ((A-X)+(B-X)))
  have pv : p V=0 := by simp [V,pa,pb]
  have proj (q : ℝ → ℝ) (x : ℝ) : p (cornerProfile X A B q x)-p X=x := by
    simp [cornerProfile,pa,pb]; ring
  let F (t x : ℝ) := (1-t)*f x+t*max |x| u
  let arc (t : ℝ) := cornerProfile X A B (F t) '' Icc (-1:ℝ) 1
  have Fbounds (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) :
      max |x| l ≤ F t x ∧ F t x ≤ max |x| u := by
    have lu : max |x| l ≤ max |x| u := max_le_max le_rfl order
    dsimp [F]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2)
        (sub_nonneg.mpr (bounds x).1),mul_nonneg ht.1 (sub_nonneg.mpr lu)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2)
        (sub_nonneg.mpr (bounds x).2)]
  have flat (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (x : ℝ) (hx : u≤|x|) :
      F t x=|x| := by
    have b := Fbounds t ht x
    rw [max_eq_left hx,max_eq_left (order.trans hx)] at b
    exact le_antisymm b.2 b.1
  have width (x : ℝ) : 0≤max |x| u-f x ∧ max |x| u-f x≤u-l := by
    refine ⟨sub_nonneg.mpr (bounds x).2,?_⟩
    by_cases h : |x|≤u
    · rw [max_eq_right h]
      have low := (le_max_right |x| l).trans (bounds x).1
      linarith
    · have h' := (not_le.mp h).le
      have eq : f x=|x| := le_antisymm
        ((bounds x).2.trans_eq (max_eq_left h'))
        ((le_max_left |x| l).trans (bounds x).1)
      rw [eq,max_eq_left h',sub_self]
      exact sub_nonneg.mpr order
  have advance {s t : ℝ} (s0 : 0≤s) (st : s≤t) (t1 : t≤1)
      (step : (t-s)*(u-l)*‖V‖≤δ/2) : AmbientIsotopicFixing R (arc s) (arc t) := by
    let D : C(ℝ,Space) := ⟨fun z => ((F t (z-p X)-F s (z-p X))/δ) • V,
      by dsimp [F]; fun_prop⟩
    have zero z : p (D z)=0 := by simp [D,pv]
    have diff x : F t x-F s x=(t-s)*(max |x| u-f x) := by dsimp [F]; ring
    have small z : ‖D z‖≤1/2 := by
      change ‖((F t (z-p X)-F s (z-p X))/δ) • V‖≤1/2
      rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos pos,
        div_mul_eq_mul_div,div_le_iff₀ pos,diff,
        abs_of_nonneg (mul_nonneg (sub_nonneg.mpr st) (width _).1)]
      have bound := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (width (z-p X)).2 (sub_nonneg.mpr st)) (norm_nonneg V)
      linarith
    let M (y : Space) := y+w y • D (p y)
    have point (x) (hx : x∈Icc (-1:ℝ) 1) :
        M (cornerProfile X A B (F s) x)=cornerProfile X A B (F t) x := by
      change cornerProfile X A B (F s) x +
        w _ • (((F t (p (cornerProfile X A B (F s) x)-p X)-
          F s (p (cornerProfile X A B (F s) x)-p X))/δ) • V) = _
      rw [proj]
      by_cases active : |x|≤u
      · have fb := Fbounds s ⟨s0,st.trans t1⟩ x
        have lF : l≤F s x := (le_max_right |x| l).trans fb.1
        have aF : |x|≤F s x := (le_max_left |x| l).trans fb.1
        have Fu : F s x≤u := by simpa only [max_eq_right active] using! fb.2
        have inS : cornerProfile X A B (F s) x∈S := by
          refine ⟨(F s x,x),⟨⟨⟨lF,Fu⟩,hx⟩,aF⟩,?_⟩
          simp [cornerArc,cornerProfile,max_eq_right aF]
        rw [ws _ inS,smul_smul,
          show δ*((F t x-F s x)/δ)=F t x-F s x by field_simp]
        dsimp [cornerProfile,V]; module
      · have us := (not_le.mp active).le
        rw [flat s ⟨s0,st.trans t1⟩ x us,flat t ⟨s0.trans st,t1⟩ x us,
          sub_self,zero_div,zero_smul,smul_zero,add_zero]
        simp [cornerProfile,flat s ⟨s0,st.trans t1⟩ x us,flat t ⟨s0.trans st,t1⟩ x us]
    obtain ⟨H,c,i,start,fixed,im⟩ := Cap.fiber_shift_fixing p D zero small w lip (arc s)
    refine ⟨H,c,i,start,fun t x hx => fixed t x (wr x hx),?_⟩
    rw [im]
    change M '' (cornerProfile X A B (F s) '' _) = _
    rw [←image_comp]
    exact image_congr point
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(u-l)*‖V‖/δ+1)
  have hn : 0<(N:ℝ) := by
    linarith [div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2)
      (sub_nonneg.mpr order)) (norm_nonneg V)) pos.le]
  have bound : (1/(N:ℝ))*(u-l)*‖V‖≤δ/2 := by
    have q : 2*(u-l)*‖V‖/δ < N := by linarith
    have v := (div_lt_iff₀ pos).mp q
    rw [one_div,mul_comm (N:ℝ)⁻¹ (u-l),←div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ hn]
    linarith
  let time (n : ℕ) : ℝ := n/(N:ℝ)
  have last : time N=1 := by simp [time,hn.ne']
  have chain (n : ℕ) (leN : n≤N) : AmbientIsotopicFixing R (arc 0) (arc (time n)) := by
    induction n with
    | zero => simpa [time] using! AmbientIsotopicFixing.refl R (arc 0)
    | succ n ih =>
      apply (ih (Nat.le_of_succ_le leN)).trans
      apply advance
      · exact div_nonneg (Nat.cast_nonneg n) hn.le
      · dsimp [time]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hn.le
      · dsimp [time]
        apply (div_le_one hn).mpr
        exact_mod_cast leN
      · have diff : time (n+1)-time n=1/(N:ℝ) := by dsimp [time]; push_cast; ring
        simpa only [diff] using! bound
  have result := chain N le_rfl
  simpa only [last,arc,F,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_mul,zero_add,
    cornerProfile_balanced] using result

noncomputable def unequalCapProfile (a b : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max |x| ((2*a*b+(b-a)*x)/(a+b)),by fun_prop⟩

theorem unequalCapProfile_left {a b x : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : x≤-a) : unequalCapProfile a b x = -x := by
  have xp : x≤0 := by linarith
  change max |x| ((2*a*b+(b-a)*x)/(a+b)) = -x
  rw [abs_of_nonpos xp]
  apply max_eq_left
  apply (div_le_iff₀ (by linarith : 0<a+b)).mpr
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.le (show a+x≤0 by linarith)]

theorem unequalCapProfile_right {a b x : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : b≤x) : unequalCapProfile a b x = x := by
  have xp : 0≤x := hb.le.trans hx
  change max |x| ((2*a*b+(b-a)*x)/(a+b)) = x
  rw [abs_of_nonneg xp]
  apply max_eq_left
  apply (div_le_iff₀ (by linarith : 0<a+b)).mpr
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le (show b-x≤0 by linarith)]

theorem unequalCapProfile_middle {a b x : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : x∈Icc (-a) b) :
    unequalCapProfile a b x=(2*a*b+(b-a)*x)/(a+b) := by
  change max |x| ((2*a*b+(b-a)*x)/(a+b)) = _
  apply max_eq_right
  apply abs_le.mpr
  constructor
  · have h : -x≤(2*a*b+(b-a)*x)/(a+b) := by
      apply (le_div_iff₀ (by linarith : 0<a+b)).mpr
      nlinarith [mul_nonneg hb.le (show 0≤x+a by linarith [hx.1])]
    linarith
  · apply (le_div_iff₀ (by linarith : 0<a+b)).mpr
    nlinarith [mul_nonneg ha.le (show 0≤b-x by linarith [hx.2])]

theorem unequalCapProfile_bounds {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : ℝ) :
    max |x| (min a b) ≤ unequalCapProfile a b x ∧
      unequalCapProfile a b x ≤ max |x| (max a b) := by
  rcases le_or_gt x (-a) with left|left
  · rw [unequalCapProfile_left ha hb left,abs_of_nonpos (by linarith : x≤0)]
    exact ⟨max_le le_rfl (by linarith [min_le_left a b]),le_max_left _ _⟩
  rcases le_or_gt b x with right|right
  · rw [unequalCapProfile_right ha hb right,abs_of_nonneg (hb.le.trans right)]
    exact ⟨max_le le_rfl ((min_le_right a b).trans right),le_max_left _ _⟩
  have inside : x∈Icc (-a) b := ⟨left.le,right.le⟩
  have line_low : min a b ≤ (2*a*b+(b-a)*x)/(a+b) := by
    apply (le_div_iff₀ (by linarith : 0<a+b)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left a b))
        (show 0≤b-x by linarith),
      mul_nonneg (sub_nonneg.mpr (min_le_right a b))
        (show 0≤x+a by linarith)]
  have line_high : (2*a*b+(b-a)*x)/(a+b) ≤ max a b := by
    apply (div_le_iff₀ (by linarith : 0<a+b)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_max_left a b))
        (show 0≤b-x by linarith),
      mul_nonneg (sub_nonneg.mpr (le_max_right a b))
        (show 0≤x+a by linarith)]
  refine ⟨max_le (le_max_left _ _) ?_,?_⟩
  · rw [unequalCapProfile_middle ha hb inside]
    exact line_low
  · change max |x| ((2*a*b+(b-a)*x)/(a+b)) ≤ _
    exact max_le_max le_rfl line_high

noncomputable def unequalTruncatedCorner (X A B : Space) (a b : ℝ) : Set Space :=
  (edge X A '' Icc a 1 ∪
    edge (edge X A a) (edge X B b) '' Icc 0 1) ∪ edge X B '' Icc b 1

private theorem unequal_corner_left (X A B : Space) {a b x : ℝ}
    (ha : 0<a) (hb : 0<b) (hx : x≤-a) :
    cornerProfile X A B (unequalCapProfile a b) x=edge X A (-x) := by
  simp only [cornerProfile,unequalCapProfile_left ha hb hx,edge]
  module

private theorem unequal_corner_right (X A B : Space) {a b x : ℝ}
    (ha : 0<a) (hb : 0<b) (hx : b≤x) :
    cornerProfile X A B (unequalCapProfile a b) x=edge X B x := by
  simp only [cornerProfile,unequalCapProfile_right ha hb hx,edge]
  module

private theorem unequal_corner_middle (X A B : Space) {a b x : ℝ}
    (ha : 0<a) (hb : 0<b) (hx : x∈Icc (-a) b) :
    cornerProfile X A B (unequalCapProfile a b) x=
      edge (edge X A a) (edge X B b) ((x+a)/(a+b)) := by
  rw [cornerProfile,unequalCapProfile_middle ha hb hx]
  have den : a+b≠0 := (by linarith : 0<a+b).ne'
  have left : (((2*a*b+(b-a)*x)/(a+b)-x)/2)=(1-(x+a)/(a+b))*a := by
    field_simp <;> ring
  have right : (((2*a*b+(b-a)*x)/(a+b)+x)/2)=((x+a)/(a+b))*b := by
    field_simp <;> ring
  rw [left,right]
  dsimp [edge]
  module

set_option maxHeartbeats 800000 in

theorem unequalTruncatedCorner_eq_profile (X A B : Space) {a b : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    unequalTruncatedCorner X A B a b =
      cornerProfile X A B (unequalCapProfile a b) '' Icc (-1:ℝ) 1 := by
  have den : 0<a+b := add_pos ha.1 hb.1
  ext y
  constructor
  · rintro ((⟨x,hx,rfl⟩|⟨t,ht,rfl⟩)|⟨x,hx,rfl⟩)
    · refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1,ha.1]⟩,?_⟩
      simpa using! unequal_corner_left X A B ha.1 hb.1 (show -x≤-a by linarith [hx.1])
    · let x := (1-t)*(-a)+t*b
      have xx : x∈Icc (-a) b := by
        dsimp [x]
        constructor <;> nlinarith [mul_nonneg ht.1 den.le,mul_nonneg (sub_nonneg.mpr ht.2) den.le]
      have t_eq : (x+a)/(a+b)=t := by dsimp [x]; field_simp <;> ring
      refine ⟨x,⟨by linarith [xx.1,ha.2],by linarith [xx.2,hb.2]⟩,?_⟩
      rw [unequal_corner_middle X A B ha.1 hb.1 xx,t_eq]
    · refine ⟨x,⟨by linarith [hx.1,hb.1],hx.2⟩,
        unequal_corner_right X A B ha.1 hb.1 hx.1⟩
  · rintro ⟨x,hx,rfl⟩
    rcases le_or_gt x (-a) with left|left
    · exact Or.inl (Or.inl ⟨-x,⟨by linarith,by linarith [hx.1]⟩,
        (unequal_corner_left X A B ha.1 hb.1 left).symm⟩)
    rcases le_or_gt b x with right|right
    · exact Or.inr ⟨x,⟨right,hx.2⟩,(unequal_corner_right X A B ha.1 hb.1 right).symm⟩
    have middle : x∈Icc (-a) b := ⟨left.le,right.le⟩
    refine Or.inl (Or.inr ⟨(x+a)/(a+b),⟨?_,?_⟩,
      (unequal_corner_middle X A B ha.1 hb.1 middle).symm⟩)
    · exact div_nonneg (by linarith [middle.1]) den.le
    · exact (div_le_one den).mpr (by linarith [middle.2])

theorem unequal_cap_isotopy (X A B : Space) (p : Space →L[ℝ] ℝ)
    (pa : p (A-X) = -1) (pb : p (B-X)=1)
    {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A B (min a b) (max a b)) R) :
    AmbientIsotopicFixing R (unequalTruncatedCorner X A B a b)
      (cornerArc X A B (max a b) '' Icc (-1:ℝ) 1) := by
  rw [unequalTruncatedCorner_eq_profile X A B ha hb]
  exact corner_profile_general_isotopy X A B p pa pb min_le_max
    (unequalCapProfile a b) (unequalCapProfile_bounds ha.1 hb.1) closed clear

set_option maxHeartbeats 1000000 in

theorem two_corner_profiles_relative_motion (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {l u : ℝ} (pos : 0<l) (order : l≤u) (f g : C(ℝ,ℝ))
    (fb : ∀ x, max |x| l ≤ f x ∧ f x ≤ max |x| u)
    (gb : ∀ x, max |x| l ≤ g x ∧ g x ≤ max |x| u)
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A P l u ∪ movingStrip X B Q l u) R) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∈R → H t x=x) ∧
      H 1 '' (cornerProfile X A P f '' Icc (-1:ℝ) 1)=cornerArc X A P u '' Icc (-1:ℝ) 1 ∧
      H 1 '' (cornerProfile X B Q g '' Icc (-1:ℝ) 1)=cornerArc X B Q u '' Icc (-1:ℝ) 1 := by
  obtain ⟨di,dj⟩ := corner_directions_independent A B P Q X velocity hw hv atR atC ind
  obtain ⟨p,pa,pb⟩ := corner_projection _ _ _ _ di
  obtain ⟨q,qa,qb⟩ := corner_projection _ _ _ _ dj
  let L := cornerProfile X A P f '' Icc (-1:ℝ) 1
  let T := cornerProfile X B Q g '' Icc (-1:ℝ) 1
  let L' := cornerArc X A P u '' Icc (-1:ℝ) 1
  let T' := cornerArc X B Q u '' Icc (-1:ℝ) 1
  have clT : IsClosed T := by
    apply IsCompact.isClosed
    apply isCompact_Icc.image
    unfold cornerProfile
    fun_prop
  have clL' : IsClosed L' := by
    apply IsCompact.isClosed
    apply isCompact_Icc.image
    unfold cornerArc
    fun_prop
  have apart h (hp : 0<h) k (kp : 0<k) :=
    (oriented_connectors_at_heights A B P Q X velocity hv hw atC atR ind h hp k kp).2.2
  have dl : Disjoint (movingStrip X A P l u) T := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨h,x⟩,⟨⟨hh,_⟩,_⟩,rfl⟩ ⟨y,_,eq⟩
    have gy : |y|≤g y := (le_max_left |y| l).trans (gb y).1
    have gp : 0<g y := pos.trans_le ((le_max_right |y| l).trans (gb y).1)
    have point : cornerProfile X B Q g y=cornerArc X B Q (g y) y := by
      simp [cornerProfile,cornerArc,max_eq_right gy]
    exact Set.disjoint_left.mp (apart h (pos.trans_le hh.1) (g y) gp)
      ⟨x,rfl⟩ ⟨y,point.symm.trans eq⟩
  have dh : Disjoint (movingStrip X B Q l u) L' := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨h,x⟩,⟨⟨hh,_⟩,_⟩,rfl⟩ ⟨y,_,eq⟩
    exact Set.disjoint_left.mp (apart u (pos.trans_le order) h (pos.trans_le hh.1))
      ⟨y,eq⟩ ⟨x,rfl⟩
  obtain ⟨F,fc,fi,f0,ff,fl⟩ := corner_profile_general_isotopy X A P p pa pb order f fb
    (closed.union clT) (disjoint_union_right.mpr ⟨clear.mono_left subset_union_left,dl⟩)
  obtain ⟨G,gc,gi,g0,gf,gt⟩ := corner_profile_general_isotopy X B Q q qa qb order g gb
    (closed.union clL') (disjoint_union_right.mpr ⟨clear.mono_left subset_union_right,dh⟩)
  let H (t : Time) := (F t).trans (G t)
  have Ffix : F 1 '' T=T := by
    simpa using! (image_congr (g:=id) (fun x hx => ff 1 x (Or.inr hx)) : F 1 '' T=id '' T)
  have Gfix : G 1 '' L'=L' := by
    simpa using! (image_congr (g:=id) (fun x hx => gf 1 x (Or.inr hx)) : G 1 '' L'=id '' L')
  refine ⟨H,gc.comp (continuous_fst.prodMk fc),fi.comp (continuous_fst.prodMk gi),?_,?_,?_,?_⟩
  · intro x
    change G 0 (F 0 x)=x
    rw [f0,g0]
  · intro t x hx
    change G t (F t x)=x
    rw [ff t x (Or.inl hx),gf t x (Or.inl hx)]
  · change ((G 1) ∘ (F 1)) '' L=L'
    rw [image_comp,fl,Gfix]
  · change ((G 1) ∘ (F 1)) '' T=T'
    rw [image_comp,Ffix,gt]

theorem two_unequal_caps_relative_motion (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {a b c d l u : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1)
    (hc : c∈Ioo (0:ℝ) 1) (hd : d∈Ioo (0:ℝ) 1)
    (pos : 0<l) (low : l≤min (min a b) (min c d))
    (high : max (max a b) (max c d)≤u)
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (movingStrip X A P l u ∪ movingStrip X B Q l u) R) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∈R → H t x=x) ∧
      H 1 '' unequalTruncatedCorner X A P a b=cornerArc X A P u '' Icc (-1:ℝ) 1 ∧
      H 1 '' unequalTruncatedCorner X B Q c d=cornerArc X B Q u '' Icc (-1:ℝ) 1 := by
  have low₁ : l≤min a b := low.trans (min_le_left _ _)
  have low₂ : l≤min c d := low.trans (min_le_right _ _)
  have high₁ : max a b≤u := (le_max_left _ _).trans high
  have high₂ : max c d≤u := (le_max_right _ _).trans high
  have order : l≤u := low₁.trans (min_le_left a b) |>.trans (le_max_left a b) |>.trans high₁
  rw [unequalTruncatedCorner_eq_profile X A P ha hb,unequalTruncatedCorner_eq_profile X B Q hc hd]
  apply two_corner_profiles_relative_motion A B P Q X velocity hw hv atR atC ind pos order
    (unequalCapProfile a b) (unequalCapProfile c d)
  · intro x
    have h := unequalCapProfile_bounds ha.1 hb.1 x
    exact ⟨(max_le_max le_rfl low₁).trans h.1,h.2.trans (max_le_max le_rfl high₁)⟩
  · intro x
    have h := unequalCapProfile_bounds hc.1 hd.1 x
    exact ⟨(max_le_max le_rfl low₂).trans h.1,h.2.trans (max_le_max le_rfl high₂)⟩
  · exact closed
  · exact clear

end Trefoil.Tangle
