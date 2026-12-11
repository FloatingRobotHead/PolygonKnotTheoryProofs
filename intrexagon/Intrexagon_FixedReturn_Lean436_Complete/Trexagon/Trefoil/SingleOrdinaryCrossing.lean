import TrexagonCompat
import Trefoil.ClassifiedLoss
import Trefoil.SingleSitePassage

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

private theorem cyclic_volume (x y z : Space) : binormalForm x y z = binormalForm z x y := by
  unfold binormalForm; simp; ring

private theorem volume_self (x y : Space) : binormalForm x y x = 0 ∧ binormalForm x y y = 0 := by
  unfold binormalForm; constructor <;> simp <;> ring

private theorem plane_of_meeting {A P Q B : Space} {v w : ℝ} (pw : w ≠ 0)
    (hit : edge P Q v=edge A B w) : binormalForm (P-A) (Q-P) (B-A)=0 := by
  let N := binormalForm (P-A) (Q-P)
  have h : w • (B-A) = (P-A)+v • (Q-P) := by
    calc
      _ = edge A B w-A := by unfold edge; module
      _ = edge P Q v-A := by rw [hit]
      _ = _ := by unfold edge; module
  have eq := congrArg N h
  simp only [map_smul,map_add,smul_eq_mul] at eq
  rw [(volume_self (P-A) (Q-P)).1,(volume_self (P-A) (Q-P)).2,mul_zero,add_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left pw

private theorem volume_rolle (K : AnalyticKnot) (N : Space →L[ℝ] ℝ) (O : Space) {l r : ℝ} (lt : l<r)
    (equal : N (K.curve l-O)=N (K.curve r-O)) :
    ∃ u ∈ Ioo l r, N (deriv K.curve u)=0 := by
  let f (u : ℝ) := N (K.curve u-O)
  have hd (u : ℝ) : HasDerivAt f (N (deriv K.curve u)) u :=
    N.hasFDerivAt.comp_hasDerivAt _ ((K.analytic u trivial).differentiableAt.hasDerivAt.sub_const O)
  obtain ⟨u,hu,zero⟩ := exists_deriv_eq_zero lt (fun u _ => (hd u).continuousAt.continuousWithinAt) equal
  exact ⟨u,hu,(hd u).deriv ▸ zero⟩

theorem ordinary_site_crossing_times_subsingleton (K : AnalyticKnot) {a t j : ℝ} (span : t<a+1)
    (rank : binormalForm (K.curve j-K.curve a) (deriv K.curve j) (deriv K.curve t) ≠ 0) :
    ∃ ε>0, ∀ i (E : Event K), LocalizedLoss K a t i ε E → j∈E.D.sites →
      (secantEvents K E.a (E.D.cut j).1 (E.D.cut j).2 E.L E.R).Subsingleton := by
  let V (p : (ℝ × ℝ) × ℝ) := binormalForm (K.curve p.1.1-K.curve a)
    (deriv K.curve p.1.2) (deriv K.curve p.2)
  have c := (K.analytic.contDiff (n:=1)).continuous
  have dc := (K.analytic.contDiff (n:=1)).continuous_deriv le_rfl
  have cv : Continuous V := by
    unfold V
    simp_rw [show ∀ x y z : Space, binormalForm x y z = (x 1*y 2-x 2*y 1)*z 0 + (x 2*y 0-x 0*y 2)*z 1 + (x 0*y 1-x 1*y 0)*z 2 from fun _ _ _ => rfl]
    fun_prop (disch := assumption)
  obtain ⟨d,dp,safe⟩ := Metric.mem_nhds_iff.mp (cv.continuousAt.eventually_ne (x:=((j,j),t)) rank)
  obtain ⟨ε,ep,cuts⟩ := localized_cut_parameters_near K span dp
  refine ⟨min ε d,lt_min ep dp,?_⟩
  intro i E loc hj
  have base : E.a=a := loc.anchor
  have cutsAt : ∀ {L R : ℝ} (D : ResolvedSweep K E.a L R), L≤t → (∀ j, D.room j⊆ball (K.curve j) ε) →
      ∀ j ∈ D.sites, ∀ x ∈ Icc (D.cut j).1 (D.cut j).2, dist x j < d := base.symm ▸ cuts
  have nearby := cutsAt E.D loc.bracket.2.1.le
    (fun j => (loc.support j).trans (ball_subset_ball (min_le_left ..))) j hj
  let l := (E.D.cut j).1
  let r := (E.D.cut j).2
  have lr : l<r := (E.D.order j hj).2.1.trans (E.D.order j hj).2.2.1
  have dl : dist l j<d := nearby _ (left_mem_Icc.mpr lr.le)
  have dt {v : ℝ} (hv : v ∈ Icc E.L E.R) : dist v t<d := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2,min_le_right ε d,hv.1,hv.2]
  have unique {x y : ℝ} (hx : x∈secantEvents K E.a l r E.L E.R)
      (hy : y∈secantEvents K E.a l r E.L E.R) (xy : x<y) : False := by
    obtain ⟨wx,_,_,px,pw,mx⟩ := hx
    obtain ⟨wy,_,_,py,qw,my⟩ := hy
    have zx := plane_of_meeting pw.1.ne' mx
    have zy := plane_of_meeting qw.1.ne' my
    obtain ⟨v,hv,zv⟩ := volume_rolle K _ _ xy (zx.trans zy.symm)
    rw [base,cyclic_volume] at zv
    let M := binormalForm (deriv K.curve v) (K.curve l-K.curve a)
    obtain ⟨u,hu,zu⟩ := volume_rolle K M (K.curve l) lr (by simpa only [sub_self,map_zero] using! zv.symm)
    have safe' : V ((l,u),v)≠0 := safe (max_lt (max_lt dl (nearby _ (Ioo_subset_Icc_self hu)))
      (dt ⟨wx.1.trans hv.1.le,hv.2.le.trans wy.2⟩))
    exact safe' ((cyclic_volume ..).trans zu)
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (unique hy hx)) (le_of_not_gt (unique hx hy))

theorem ordinary_site_unique_crossing (K : AnalyticKnot) {a t i : ℝ} (span : t<a+1)
    (rank : binormalForm (K.curve i-K.curve a) (deriv K.curve i) (deriv K.curve t) ≠ 0) :
    ∃ ε>0, ∀ (E : Event K), LocalizedLoss K a t i ε E →
      secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R = {E.b} := by
  obtain ⟨ε,ep,one⟩ := ordinary_site_crossing_times_subsingleton K span rank
  refine ⟨ε,ep,?_⟩
  intro E loc
  exact (one i E loc loc.active.1).eq_singleton_of_mem loc.active.2

theorem TrackedHit.ordinary_of_nondevelopable {K : AnalyticKnot} {a t u z : ℝ}
    {R : FullLineTracking K a t} (P : TrackedHit R u z)
    (nz : z≠0) (other : z≠1) (rank : rulingDet K R.endpoint a≠0) :
    binormalForm (K.curve u-K.curve a) (deriv K.curve u) (deriv K.curve t)≠0 := by
  let A := deriv K.curve a
  let D := K.curve t-K.curve a
  let B := deriv K.curve t
  let N := binormalForm D B
  have na : N A ≠ 0 := by
    intro zero
    apply rank
    unfold rulingDet
    rw [R.atAnchor,map_smul,←cyclic_volume D B A,zero,smul_zero]
  have along := P.velocity
  unfold lineVelocity at along
  rw [R.atAnchor] at along
  have h := congrArg N along
  simp only [map_smul,map_add,smul_eq_mul] at h
  have zeroD : N (K.curve t - K.curve a)=0 := (volume_self D B).1
  have zeroB : N (deriv K.curve t)=0 := (volume_self D B).2
  rw [zeroB,zeroD,mul_zero,mul_zero,mul_zero,add_zero,add_zero] at h
  have nu : N (deriv K.curve u)≠0 := by
    intro zero
    rw [zero,mul_zero] at h
    exact (mul_ne_zero (sub_ne_zero.mpr other.symm) na) h.symm
  have hit := P.incidence.self_of_nhds
  rw [P.source,P.location,R.atAnchor] at hit
  have offset : K.curve u-K.curve a=z • D := by rw [hit]; dsimp [D,edge]; module
  rw [cyclic_volume,cyclic_volume,offset,map_smul,smul_eq_mul]
  apply mul_ne_zero nz
  have sign : binormalForm (deriv K.curve u) B D = - N (deriv K.curve u) := by
    change binormalForm (deriv K.curve u) B D = -binormalForm D B (deriv K.curve u)
    unfold binormalForm; simp; ring
  rw [sign]
  exact neg_ne_zero.mpr nu

theorem single_ordinary_resolved_passage (K : AnalyticKnot) {a t i : ℝ} (span : t<a+1)
    (rank : binormalForm (K.curve i-K.curve a) (deriv K.curve i) (deriv K.curve t) ≠ 0)
    (only : ∀ j ∈ physicalSites K a t, j=i)
    (fans : ∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) :
    ∃ ε>0, ∀ (E : Event K), LocalizedLoss K a t i ε E →
      E.D.events={E.b} ∧ ∃ p : IsolatedPassage E i t E.L E.R, p.center=E.b := by
  obtain ⟨ε,pos,test⟩ := ordinary_site_unique_crossing K span rank
  refine ⟨ε,pos,?_⟩
  intro E loc
  have events : E.D.events={E.b} := by
    apply Set.Subset.antisymm _ (singleton_subset_iff.mpr E.event)
    rintro s ev
    obtain ⟨j,hj,jhit⟩ := mem_iUnion₂.mp ev
    rw [only j ((loc.sites j).mp hj),test E loc] at jhit
    exact jhit
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  have left := Lp.trans pb
  have right := bq.trans qR
  have base : E.a=a := loc.anchor
  have fansE : ∀ s ∈ Ioo E.a (E.a+1), Nonempty (Slide.SourceFan K E.a s) := base.symm ▸ fans
  have motion (s) (hs : s∈Icc E.L E.R) (ne : s≠E.b) := E.D.regular_motion E.anchor Ra hs
    (fansE s ⟨aL.trans_le hs.1,hs.2.trans_lt Ra⟩).some
    (events.symm ▸ ne)
  refine ⟨events,⟨E.b,⟨left,right⟩,Subset.rfl,loc.active.1,loc.regular.1,loc.active.2,
    E.D.transverse i loc.active.1 E.b loc.active.2,fun s _ => by rw [events]; rfl,?_,?_⟩,rfl⟩
  · intro s hs
    apply family_motion_on_connected E.D.family isPreconnected_Ico _ (left_mem_Ico.mpr left) hs
    exact fun u hu => motion u ⟨hu.1,hu.2.le.trans right.le⟩ hu.2.ne
  · intro s hs
    apply family_motion_on_connected E.D.family isPreconnected_Ioc _ (right_mem_Ioc.mpr right) hs
    exact fun u hu => motion u ⟨left.le.trans hu.1.le,hu.2⟩ hu.1.ne'

end Trefoil.OneHole.Extraction
