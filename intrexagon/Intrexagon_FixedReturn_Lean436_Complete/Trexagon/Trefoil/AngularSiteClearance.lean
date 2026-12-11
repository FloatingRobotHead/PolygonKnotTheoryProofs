import TrexagonCompat
import RestoreTransverseSite

namespace Trefoil.OneHole.Extraction
open Set Metric
open scoped Topology

private theorem strip_positive (H : Space →L[ℝ] ℝ) (O X A P : Space)
    (hx : 0<H (X-O)) (ha : 0≤H (A-O)) (hp : 0≤H (P-O)) {l u : ℝ} (um : u<1) :
    ∀ z∈Tangle.movingStrip X A P l u, 0<H (z-O) := by
  rintro _ ⟨⟨h,y⟩,⟨⟨bound,_⟩,hy⟩,rfl⟩
  change |y|≤h at hy
  have eq : Tangle.cornerArc X A P h y-O =
      (1-h) • (X-O)+((h-y)/2) • (A-O)+((h+y)/2) • (P-O) := by
    unfold Tangle.cornerArc; rw [max_eq_right hy]; module
  change 0<H (Tangle.cornerArc X A P h y-O)
  rw [eq]; simp only [map_add,map_smul,smul_eq_mul]
  have p : 0≤(h-y)/2 := by linarith [le_abs_self y]
  have q : 0≤(h+y)/2 := by linarith [neg_le_abs y]
  linarith [mul_pos (sub_pos.mpr (bound.2.trans_lt um)) hx,mul_nonneg p ha,mul_nonneg q hp]

private theorem edge_observation (H : Space →L[ℝ] ℝ) (A B O : Space) (k : ℝ) :
    H (edge A B k-O)=(1-k)*H (A-O)+k*H (B-O) := by
  have eq : edge A B k-O=(1-k) • (A-O)+k • (B-O) := by unfold edge; module
  rw [eq]; simp

theorem angular_site_clearance (K : AnalyticKnot) {a t i : ℝ} (span : t<a+1)
    (F : Slide.SourceFan K a i) :
    ∃ d>0, ∃ ε>0, ∀ {L R : ℝ} (D : ResolvedSweep K a L R), L≤t →
      (∀ j, D.room j ⊆ ball (K.curve j) ε) → ∀ hi : i∈D.sites, ∀ b v w : ℝ,
      v∈Ioo (0:ℝ) 1 → w∈Ioo (0:ℝ) 1 →
      let P := K.curve (D.cut i).1
      let Q := K.curve (D.cut i).2
      let X := edge P Q v
      X=edge (K.curve a) (K.curve b) w →
      ∀ l u : ℝ, u<1 → Disjoint
        (stripWithSide X (K.curve a) P l u ∪ stripWithSide X (K.curve b) Q l u)
        (K.curve '' (Icc (i-d) (i+d) \ Ioo (D.cut i).1 (D.cut i).2)) := by
  let d := min (i-F.l) (F.r-i)
  have dp : 0<d := lt_min (sub_pos.mpr F.lb) (sub_pos.mpr F.br)
  obtain ⟨ε,ep,cuts⟩ := localized_cut_parameters_near K span dp
  refine ⟨d,dp,ε,ep,?_⟩
  intro L R D Lt rooms hi b v w hv hw
  dsimp only
  intro hit l u um
  let O := K.curve a
  let A := (D.cut i).1
  let B := (D.cut i).2
  let P := K.curve A
  let Q := K.curve B
  let X := edge P Q v
  let Y := K.curve b
  have xy : X=edge O Y w := hit
  have ab : A<B := (D.order i hi).2.1.trans (D.order i hi).2.2.1
  have win {s : ℝ} (hs : s∈Icc (i-d) (i+d)) : s∈Icc F.l F.r := by
    constructor <;> linarith [hs.1,hs.2,min_le_left (i-F.l) (F.r-i),min_le_right (i-F.l) (F.r-i)]
  have within (s) (hs : s∈Icc A B) : s∈Icc F.l F.r := by
    have near := cuts D Lt rooms i hi s hs
    rw [Real.dist_eq,abs_lt] at near
    exact win ⟨by linarith [near.1],by linarith [near.2]⟩
  have aw := within _ (left_mem_Icc.mpr ab.le)
  have bw := within _ (right_mem_Icc.mpr ab.le)
  let ang (s : ℝ) := F.toFan.angle (K.curve s)
  let obs (s : ℝ) : Space →L[ℝ] ℝ := F.N-ang s • F.D
  have observed (s c : ℝ) (hc : c∈Icc F.l F.r) :
      obs s (K.curve c-O)=(ang c-ang s)*F.D (K.curve c-O) := by
    have pos := F.positiveDepth c ⟨F.al.trans_le hc.1,hc.2.trans_lt F.ra⟩
    rw [F.origin] at pos
    change F.N (K.curve c-O)-ang s*F.D (K.curve c-O)=_
    rw [sub_mul]; congr 1
    unfold ang Slide.Fan.angle; rw [F.origin]
    exact (div_mul_cancel₀ _ pos.ne').symm
  have ordering : ang A<ang B := F.ordered aw bw ab
  let low := obs A
  let high := -(obs B)
  have lp : low (P-O)=0 := by simp [low,P,observed A A aw]
  have hq : high (Q-O)=0 := by simp [high,Q,observed B B bw]
  have depth (s : ℝ) (hs : s∈Icc F.l F.r) : 0<F.D (K.curve s-O) := by
    simpa only [O,F.origin] using! F.positiveDepth s ⟨F.al.trans_le hs.1,hs.2.trans_lt F.ra⟩
  have lq : 0<low (Q-O) := by
    rw [show low (Q-O)=_ from observed A B bw]; exact mul_pos (sub_pos.mpr ordering) (depth B bw)
  have hp : 0<high (P-O) := by
    change 0< -(obs B (K.curve A-O))
    rw [observed B A aw]; exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr ordering) (depth A aw))
  have lx : 0<low (X-O) := by
    dsimp only [X]; rw [edge_observation,lp,mul_zero,zero_add]; exact mul_pos hv.1 lq
  have hx : 0<high (X-O) := by
    dsimp only [X]; rw [edge_observation,hq,mul_zero,add_zero]; exact mul_pos (sub_pos.mpr hv.2) hp
  have toward (H : Space →L[ℝ] ℝ) (pos : 0<H (X-O)) : 0<H (Y-O) := by
    rw [xy,edge_observation,sub_self,map_zero,mul_zero,zero_add] at pos
    exact pos_of_mul_pos_right pos hw.1.le
  have ly := toward low lx
  have hy := toward high hx
  have below {s : ℝ} (m : s∈Icc F.l F.r) (h : s≤A) : low (K.curve s-O)≤0 := by
    rw [show low (K.curve s-O)=_ from observed A s m]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (F.ordered.monotoneOn m aw h)) (depth s m).le
  have above {s : ℝ} (m : s∈Icc F.l F.r) (h : B≤s) : high (K.curve s-O)≤0 := by
    change -(obs B (K.curve s-O))≤0
    rw [observed B s m]; exact neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr (F.ordered.monotoneOn bw m h)) (depth s m).le)
  apply Set.disjoint_left.mpr
  rintro _ part ⟨s,⟨inside,outside⟩,rfl⟩
  have m := win inside
  have outside' : s≤A ∨ B≤s := by simpa only [Set.mem_Ioo,not_and_or,not_lt] using! outside
  have excludes (left : 0<low (K.curve s-O)) (right : 0<high (K.curve s-O)) : False :=
    outside'.elim (fun h => (not_lt_of_ge (below m h)) left) (fun h => (not_lt_of_ge (above m h)) right)
  rcases part with (early|⟨k,hk,eq⟩)|(late|⟨k,hk,eq⟩)
  · exact excludes (strip_positive low O X O P lx (by simp) lp.ge um _ early)
      (strip_positive high O X O P hx (by simp) hp.le um _ early)
  · change edge O P k=K.curve s at eq
    have zl : low (K.curve s-O)=0 := by rw [←eq,edge_observation,lp,sub_self,map_zero]; ring
    have same : ang s=ang A := sub_eq_zero.mp ((mul_eq_zero.mp ((observed A s m).symm.trans zl)).resolve_right (depth s m).ne')
    have sA := F.ordered.injOn m aw same
    subst s
    have dz := congrArg (fun x : Space => F.D (x-O)) eq
    change F.D (edge O P k-O)=F.D (P-O) at dz
    rw [edge_observation,sub_self,map_zero,mul_zero,zero_add] at dz
    exact (ne_of_lt (mul_lt_of_lt_one_left (depth A aw) hk.2)) dz
  · exact excludes (strip_positive low O X Y Q lx ly.le lq.le um _ late)
      (strip_positive high O X Y Q hx hy.le hq.ge um _ late)
  · change edge Y Q k=K.curve s at eq
    apply excludes
    · rw [←eq,edge_observation]; exact add_pos (mul_pos (sub_pos.mpr hk.2) ly) (mul_pos hk.1 lq)
    · rw [←eq,edge_observation,hq,mul_zero,add_zero]; exact mul_pos (sub_pos.mpr hk.2) hy

noncomputable def SiteObservation (K : AnalyticKnot) (a t i : ℝ) : Prop :=
  LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i] ∨ Nonempty (Slide.SourceFan K a i)

theorem localized_sectors_and_sides_at_site (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (observed : SiteObservation K a t i) :
    ∃ r>0, ∃ ε>0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      ∀ l u : ℝ, u<1 → Disjoint
        (stripWithSide X (K.curve E.a) P l u ∪ stripWithSide X (K.curve E.b) Q l u)
        (K.curve '' (Icc (i-r) (i+r) \ Ioo (E.D.cut i).1 (E.D.cut i).2)) := by
  rcases observed with transverse|hasFan
  · exact localized_sectors_and_sides_avoid_transverse_site K span transverse
  obtain ⟨F⟩ := hasFan
  obtain ⟨d,dp,ε,ep,clear⟩ := angular_site_clearance K span F
  refine ⟨d,dp,ε,ep,?_⟩
  intro E loc
  obtain ⟨_,v,hv,w,hw,hit⟩ := loc.active.2
  refine ⟨v,hv,w,hw,hit,?_⟩
  have bound := loc.bracket.2.1.le
  rcases E with ⟨base,L,R,b,p,q,D,anchor,times,ev,iso,cross⟩
  dsimp only at *
  obtain rfl : base=a := loc.anchor
  exact clear D bound loc.support loc.active.1 b v w hv hw hit

end Trefoil.OneHole.Extraction
