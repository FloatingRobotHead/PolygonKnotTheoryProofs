import TrexagonCompat
import Trefoil.ThinBandSpanningArc

namespace Trefoil.SplitBand
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem transverse_cone_injective {F : ℝ × ℂ → ℝ} {c : ℝ} {L : (ℝ × ℂ) →L[ℝ] ℝ}
    (der : HasStrictFDerivAt F L (c,0)) (trans : L (1,0)≠0) :
    ∃ ε>0, ∃ m>0, ∀ p∈ball (c,0) ε, ∀ q∈ball (c,0) ε,
      ‖p.2-q.2‖≤m*|p.1-q.1| → F p=F q → p.1=q.1 := by
  classical
  let k := |L (1,0)|
  have kp : 0<k := abs_pos.mpr trans
  let e : ℝ≥0 := ⟨k/4,by positivity⟩
  obtain ⟨S,nb,approx⟩ := der.approximates_deriv_on_nhds (c:=e) (.inr (by change 0<k/4; positivity))
  obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp nb
  let m := min 1 (k/(4*(‖L‖+1)))
  have pos : 0<m := lt_min one_pos (by positivity)
  have mk : ‖L‖*m≤k/4 := by
    have h : m≤k/(4*(‖L‖+1)) := min_le_right ..
    have h' := (le_div_iff₀ (by positivity : 0<4*(‖L‖+1))).mp h
    nlinarith
  refine ⟨ε,ep,m,pos,?_⟩
  intro p hp q hq slope same
  have err := approx p (inside hp) q (inside hq)
  have transverseBound : ‖p.2-q.2‖≤|p.1-q.1| :=
    slope.trans (mul_le_of_le_one_left (abs_nonneg _) (min_le_left ..))
  have normEq : ‖p-q‖=|p.1-q.1| := by
    rw [Prod.norm_def]; exact max_eq_left (by simpa only [Prod.snd_sub,Prod.fst_sub,Real.norm_eq_abs] using! transverseBound)
  have small : ‖L (p-q)‖≤k/4*|p.1-q.1| := by
    rw [same,sub_self,zero_sub,norm_neg,normEq] at err; exact err
  have split : p-q=(p.1-q.1) • ((1,0):ℝ × ℂ)+(0,p.2-q.2) := by ext <;> simp
  have lateral : ‖L (0,p.2-q.2)‖≤k/4*|p.1-q.1| := calc
    _ ≤ ‖L‖*‖((0,p.2-q.2):ℝ × ℂ)‖ := L.le_opNorm _
    _ = ‖L‖*‖p.2-q.2‖ := by simp [Prod.norm_def]
    _ ≤ ‖L‖*(m*|p.1-q.1|) := mul_le_mul_of_nonneg_left slope (norm_nonneg _)
    _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right mk (abs_nonneg _)
  have size : k*|p.1-q.1|≤‖L (p-q)‖+‖L (0,p.2-q.2)‖ := by
    calc
      _ = ‖(p.1-q.1) • L (1,0)‖ := by rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_comm]
      _ = ‖L (p-q)-L (0,p.2-q.2)‖ := by rw [split,map_add,map_smul,add_sub_cancel_right]
      _ ≤ _ := norm_sub_le ..
  apply Classical.byContradiction
  intro ne
  have positive : 0<k*|p.1-q.1| := mul_pos kp (abs_pos.mpr (sub_ne_zero.mpr ne))
  linarith

theorem shell_for_small_rail_perturbations
    (F : ℝ × ℂ → ℝ) (cf : Continuous F) (base : C(Time × Time,ℂ))
    {c r : ℝ} (hc : c∈Ioo (0:ℝ) 1)
    (zero : ∀ᶠ s : ℝ in 𝓝 c, ∀ hs : s∈Icc (0:ℝ) 1, ∀ u : Time, base (u,⟨s,hs⟩)=0)
    (core : ∀ u t : Time, F (t.val,base (u,t))=r ↔ t.val=c)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt F L (c,0)) (trans : L (1,0)≠0) :
    ∃ l h δ η m : ℝ, 0<l ∧ l<c ∧ c<h ∧ h<1 ∧ 0<δ ∧ 0<η ∧ 0<m ∧
      (∀ s∈Icc l h, ∀ hs : s∈Icc (0:ℝ) 1, ∀ u : Time, base (u,⟨s,hs⟩)=0) ∧
      ∀ u : Time, ∀ v : C(Time,ℂ), (∀ t, ‖v t-base (u,t)‖<η) →
        (∀ t j : Time, t.val∈Icc l h → j.val∈Icc l h →
          ‖v t-v j‖≤m*|t.val-j.val|) →
        ∀ ρ∈Icc (r-δ) (r+δ), ∃! t : Time, F (t.val,v t)=ρ := by
  classical
  obtain ⟨e,ep,m,mp,inj⟩ := transverse_cone_injective der trans
  obtain ⟨d,dp,clear⟩ := Metric.mem_nhds_iff.mp zero
  let w := min (min c (1-c)) (min d e)/2
  have wp : 0<w := half_pos (lt_min (lt_min hc.1 (sub_pos.mpr hc.2)) (lt_min dp ep))
  have wc : w<c := by dsimp [w]; linarith [min_le_left (min c (1-c)) (min d e),min_le_left c (1-c),hc.1]
  have wh : w<1-c := by dsimp [w]; linarith [min_le_left (min c (1-c)) (min d e),min_le_right c (1-c),hc.2]
  have wd : w<d := by dsimp [w]; linarith [min_le_right (min c (1-c)) (min d e),min_le_left d e]
  have we : w<e := by dsimp [w]; linarith [min_le_right (min c (1-c)) (min d e),min_le_right d e]
  let l := c-w
  let h := c+w
  have li : 0<l := sub_pos.mpr wc
  have lc : l<c := sub_lt_self _ wp
  have ch : c<h := lt_add_of_pos_right _ wp
  have hi : h<1 := by dsimp [h]; linarith
  have distBound {s : ℝ} (hs : s∈Icc l h) : dist s c≤w := by
    change c-w≤s ∧ s≤c+w at hs
    rw [Real.dist_eq,abs_le]; exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have vanish (s : ℝ) (hs : s∈Icc l h) (mem : s∈Icc (0:ℝ) 1) (u : Time) :
      base (u,⟨s,mem⟩)=0 := clear ((distBound hs).trans_lt wd) mem u
  let f (s : ℝ) := F (s,0)
  have continuousF : Continuous f := cf.comp (continuous_id.prodMk continuous_const)
  have injF : InjOn f (Icc l h) := fun j hj k hk eq => inj (j,0) (max_lt ((distBound hj).trans_lt we) (by simpa using! ep))
    (k,0) (max_lt ((distBound hk).trans_lt we) (by simpa using! ep)) (by simpa using! mul_nonneg mp.le (abs_nonneg (j-k))) eq
  let tc : Time := ⟨c,hc.1.le,hc.2.le⟩
  have center : f c=r := by
    have z : base (0,tc)=0 := vanish c ⟨lc.le,ch.le⟩ tc.property 0
    simpa only [z] using! (core 0 tc).mpr rfl
  let left : Time := ⟨l,li.le,(lc.trans hc.2).le⟩
  let right : Time := ⟨h,(hc.1.trans ch).le,hi.le⟩
  let I := Icc l h
  have lb : l∈I := left_mem_Icc.mpr (lc.trans ch).le
  have hb : h∈I := right_mem_Icc.mpr (lc.trans ch).le
  have cb : c∈I := ⟨lc.le,ch.le⟩
  have bracket : f l<r ∧ r<f h ∨ f h<r ∧ r<f l := by
    rw [←center]
    rcases continuousF.continuousOn.strictMonoOn_of_injOn_Icc' (lc.trans ch).le injF with up|down
    · exact .inl ⟨up lb cb lc,up cb hb ch⟩
    · exact .inr ⟨down cb hb ch,down lb cb lc⟩
  let P := {p : Time × Time | p.2.val∉Ioo l h}
  have compact : IsCompact P := (isOpen_Ioo.isClosed_compl.preimage (continuous_subtype_val.comp continuous_snd)).isCompact
  let G (p : (ℂ × ℝ) × (Time × Time)) := F (p.2.2.val,base p.2+p.1.1)
  have cg : Continuous G := by dsimp [G]; fun_prop
  have away : ∀ᶠ q : ℂ × ℝ in 𝓝 (0,r), ∀ p∈P, G (q,p)≠q.2 := by
    apply compact.eventually_forall_of_forall_eventually
    intro p hp
    apply isOpen_ne_fun cg (continuous_snd.comp continuous_fst) |>.mem_nhds
    change F (p.2.val,base p+0)≠r
    rw [add_zero]; exact fun eq => hp ((core _ _).mp eq ▸ (show c∈Ioo l h from ⟨lc,ch⟩))
  have endNear (s : ℝ) (ne : f s≠r) :
      ∀ᶠ q : ℂ × ℝ in 𝓝 (0,r), (F (s,q.1)<q.2 ↔ f s<r) ∧ (q.2<F (s,q.1) ↔ r<f s) := by
    have cs : Continuous (fun q : ℂ × ℝ => F (s,q.1)) := cf.comp (continuous_const.prodMk continuous_fst)
    rcases lt_or_gt_of_ne ne with less|more
    · filter_upwards [cs.continuousAt.eventually_lt continuous_snd.continuousAt less] with q small
      exact ⟨iff_of_true small less,iff_of_false (not_lt_of_ge small.le) (not_lt_of_ge less.le)⟩
    · filter_upwards [continuous_snd.continuousAt.eventually_lt cs.continuousAt more] with q large
      exact ⟨iff_of_false (not_lt_of_ge large.le) (not_lt_of_ge more.le),iff_of_true large more⟩
  have nl : f l≠r := bracket.elim (fun b => b.1.ne) (fun b => b.2.ne')
  have nh : f h≠r := bracket.elim (fun b => b.2.ne') (fun b => b.1.ne)
  obtain ⟨d',dp',valid⟩ := Metric.mem_nhds_iff.mp (away.and ((endNear l nl).and (endNear h nh)))
  let η := min e d'/2
  have ηp : 0<η := half_pos (lt_min ep dp')
  have ηe : η<e := by dsimp [η]; linarith [min_le_left e d']
  have ηd : η<d' := by dsimp [η]; linarith [min_le_right e d']
  refine ⟨l,h,d'/2,η,m,li,lc,ch,hi,half_pos dp',ηp,mp,vanish,?_⟩
  intro u v close slope ρ hr
  have rd : dist ρ r<d' := by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2]
  have good (x : ℂ) (hx : ‖x‖<η) := valid (show (x,ρ)∈ball (0,r) d' from
    by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (by simpa only [dist_zero_right] using! hx.trans ηd) rd)
  have normSmall (t : Time) (ht : t.val∈I) : ‖v t‖<η := by simpa only [vanish t.val ht t.property u,sub_zero] using! close t
  have inside (t : Time) (eq : F (t.val,v t)=ρ) : t.val∈Ioo l h := by
    by_contra out
    have miss := (good _ (close t)).1 (u,t) out
    apply miss
    simpa [G,add_sub_cancel] using! eq
  have vl := (good _ (normSmall left lb)).2.1
  have vh := (good _ (normSmall right hb)).2.2
  let value (t : Time) := F (t.val,v t)
  have cv : Continuous value := cf.comp (continuous_subtype_val.prodMk v.continuous)
  have hit : ∃ t : Time, value t=ρ := by
    let clip := projIcc (0:ℝ) 1 zero_le_one
    let ext := value ∘ clip
    have ce : Continuous ext := cv.comp (LipschitzWith.projIcc zero_le_one).continuous
    have low : ext l=value left := congrArg value (projIcc_val _ left)
    have high : ext h=value right := congrArg value (projIcc_val _ right)
    rcases bracket with up|down
    · obtain ⟨t,_,eq⟩ := intermediate_value_Icc (lc.trans ch).le ce.continuousOn
        (show ρ∈Icc (ext l) (ext h) by rw [low,high]; exact ⟨(vl.1.mpr up.1).le,(vh.2.mpr up.2).le⟩)
      exact ⟨clip t,eq⟩
    · obtain ⟨t,_,eq⟩ := intermediate_value_Icc' (lc.trans ch).le ce.continuousOn
        (show ρ∈Icc (ext h) (ext l) by rw [low,high]; exact ⟨(vh.1.mpr down.1).le,(vl.2.mpr down.2).le⟩)
      exact ⟨clip t,eq⟩
  obtain ⟨t,eq⟩ := hit
  refine ⟨t,eq,?_⟩
  intro j hj
  have within (s : Time) (hs : s.val∈I) : (s.val,v s)∈ball (c,0) e := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((distBound hs).trans_lt we) (by simpa only [dist_zero_right] using! (normSmall s hs).trans ηe)
  have jt := Ioo_subset_Icc_self (inside j hj)
  have tt := Ioo_subset_Icc_self (inside t eq)
  exact Subtype.ext (inj _ (within j jt) _ (within t tt) (slope j t jt tt) (hj.trans eq.symm))

end
end Trefoil.SplitBand
