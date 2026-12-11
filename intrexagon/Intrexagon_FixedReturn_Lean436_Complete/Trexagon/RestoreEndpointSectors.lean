import TrexagonCompat
import RestoreTransverseSite
import Mathlib.Analysis.Normed.Module.HahnBanach

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private coordinate_pair from RestoreTransverseSite

private theorem monotone_window (K : AnalyticKnot) (F : Space →L[ℝ] ℝ) {s : ℝ}
    (inc : 0<F (deriv K.curve s)) :
    ∃ r>0, StrictMonoOn (fun x => F (K.curve x)) (Icc (s-r) (s+r)) := by
  have c := (K.analytic.contDiff (n:=1)).continuous
  have dc := (K.analytic.contDiff (n:=1)).continuous_deriv le_rfl
  obtain ⟨r,rp,pos⟩ := Metric.mem_nhds_iff.mp
    (continuousAt_const.eventually_lt (F.continuous.comp dc).continuousAt inc)
  refine ⟨r,rp,strictMonoOn_of_deriv_pos (convex_Icc ..) (F.continuous.comp c).continuousOn ?_⟩
  intro x hx
  rw [interior_Icc] at hx
  change 0 < deriv (F ∘ K.curve) x
  rw [(F.hasFDerivAt.comp_hasDerivAt x (K.analytic x trivial).differentiableAt.hasDerivAt).deriv]
  apply pos
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hx.1,hx.2]

private theorem strip_above (H : Space →L[ℝ] ℝ) {X A P : Space} {c l u : ℝ}
    (hx : c < H X) (ha : c ≤ H A) (hp : c < H P) (um : u<1) :
    ∀ z∈stripWithSide X A P l u, c<H z := by
  rintro z (moving | ⟨n,hn,rfl⟩)
  swap
  · simp only [edge,map_add,map_smul,smul_eq_mul]
    nlinarith [mul_pos hn.1 (sub_pos.mpr hp),mul_nonneg (sub_nonneg.mpr hn.2.le) (sub_nonneg.mpr ha)]
  obtain ⟨⟨h,y⟩,⟨⟨hh,_⟩,hy⟩,rfl⟩ := moving
  change |y| ≤ h at hy
  have eq : H (Tangle.cornerArc X A P h y) =
      (1-h)*H X+((h-y)/2)*H A+((h+y)/2)*H P := by
    simp [Tangle.cornerArc,max_eq_right hy]; ring
  rw [eq]
  have m : 0≤(h-y)/2 := by linarith [le_abs_self y]
  have n : 0≤(h+y)/2 := by linarith [neg_le_abs y]
  nlinarith [mul_pos (sub_pos.mpr (hh.2.trans_lt um)) (sub_pos.mpr hx),
    mul_nonneg m (sub_nonneg.mpr ha),mul_nonneg n (sub_nonneg.mpr hp.le)]

noncomputable def EndpointHeight (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∃ G : Space →L[ℝ] ℝ, G (K.curve t-K.curve a)<0 ∧ 0<G (deriv K.curve t)

theorem endpointHeight_of_transverse {K : AnalyticKnot} {a t : ℝ}
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) : EndpointHeight K a t := by
  obtain ⟨U,V,ud,uk,vd,vk⟩ := coordinate_pair ind
  exact ⟨V-U,by change V _-U _<0; rw [vd,ud]; norm_num,by change 0<V _-U _; rw [vk,uk]; norm_num⟩

theorem endpointHeight_of_inward_tangent {K : AnalyticKnot} {a t c : ℝ} (neg : c<0)
    (aligned : K.curve t-K.curve a=c • deriv K.curve t) : EndpointHeight K a t := by
  obtain ⟨G,_,value⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (K.regular t))
  have pos : 0<G (deriv K.curve t) := value.symm ▸ norm_pos_iff.mpr (K.regular t)
  exact ⟨G,by rw [aligned,map_smul]; exact mul_neg_of_neg_of_pos neg pos,pos⟩

theorem localized_sectors_and_sides_of_endpoint_height (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (startTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (height : EndpointHeight K a t) :
    ∃ r>0, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∀ v∈Icc (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      ∀ l u : ℝ, u<1 → Disjoint
        (stripWithSide X (K.curve E.a) P l u ∪ stripWithSide X (K.curve E.b) Q l u)
        (K.curve '' (Icc E.a (a+r) ∪ Icc (t-r) E.b)) := by
  obtain ⟨M,N,md,mk,nd,nk⟩ := coordinate_pair startTan
  obtain ⟨G,gneg,gt⟩ := height
  let F := M-N
  have fdir : F (K.curve t)-F (K.curve a)=1 := by
    rw [←map_sub]; change M _-N _=1; rw [md,nd]; ring
  have gdir : G (K.curve t)-G (K.curve a)<0 := by rwa [←map_sub]
  have fa : 0<(-F) (deriv K.curve a) := by change 0< -(M _-N _); rw [mk,nk]; norm_num
  obtain ⟨s,sp,first⟩ := monotone_window K (-F) fa
  obtain ⟨q,qp,last⟩ := monotone_window K G gt
  obtain ⟨z,hz,p⟩ := site.2
  have siteHeight (H : Space →L[ℝ] ℝ) :
      H (K.curve i)=(1-z)*H (K.curve a)+z*H (K.curve t) := by rw [p]; simp [edge]
  have d₁ : F (K.curve a)<F (K.curve i) := by
    rw [siteHeight]; nlinarith [mul_pos hz.1 (show 0<F (K.curve t)-F (K.curve a) by linarith)]
  have d₂ : G (K.curve t)<G (K.curve i) := by
    rw [siteHeight]; nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0<G (K.curve a)-G (K.curve t) by linarith)]
  let room : Set (Space × Space) := {j | F (K.curve a)<F j.1 ∧ F (K.curve a)<F j.2 ∧
    G j.2<G j.1 ∧ G j.2<G (K.curve a)}
  have op : IsOpen room := (isOpen_lt continuous_const (F.continuous.comp continuous_fst)).inter
    ((isOpen_lt continuous_const (F.continuous.comp continuous_snd)).inter
      ((isOpen_lt (G.continuous.comp continuous_snd) (G.continuous.comp continuous_fst)).inter
        (isOpen_lt (G.continuous.comp continuous_snd) continuous_const)))
  have inside : (K.curve i,K.curve t) ∈ room := ⟨d₁,by linarith,d₂,by linarith⟩
  obtain ⟨d,dp,roomNear⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds inside)
  have ck := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨η,ep,close⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x:=t)) d dp
  let r := min s q
  let ε := min r (min d η)
  have rp : 0<r := lt_min sp qp
  have εp : 0<ε := lt_min rp (lt_min dp ep)
  refine ⟨r,rp,ε,εp,?_⟩
  intro E h v hv
  dsimp only
  obtain ⟨_,LP,Pb,bQ,QR,_⟩ := E.times
  have bt : dist E.b t<ε := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h.bracket.1,h.bracket.2.2.2]
  have bnear := close (bt.trans_le ((min_le_right r _).trans (min_le_right d η)))
  have near {x} (hx : x∈E.D.room i) : (x,K.curve E.b) ∈ room := by
    apply roomNear
    exact max_lt ((h.support i hx).trans_le ((min_le_right r _).trans (min_le_left d η))) bnear
  let P := K.curve (E.D.cut i).1
  let Q := K.curve (E.D.cut i).2
  let X := edge P Q v
  have order := E.D.order i h.active.1
  have pair := (order.2.1.trans order.2.2.1).le
  have insideArc := E.D.localArc i h.active.1
  obtain ⟨fp,_,gp,_⟩ := near (insideArc ⟨_,⟨le_rfl,pair⟩,rfl⟩)
  obtain ⟨fq,_,gq,_⟩ := near (insideArc ⟨_,⟨pair,le_rfl⟩,rfl⟩)
  obtain ⟨fx,fb,gx,ga⟩ := near (E.D.localEdge i h.active.1 ⟨_,hv,rfl⟩)
  change F (K.curve a) < F X at fx
  change G (K.curve E.b) < G X at gx
  change F (K.curve a) < F P at fp
  change F (K.curve a) < F Q at fq
  change G (K.curve E.b) < G P at gp
  change G (K.curve E.b) < G Q at gq
  have aeq := congrArg K.curve h.anchor
  intro l u um
  apply Set.disjoint_left.mpr
  rintro _ part ⟨y,hy,rfl⟩
  have sep : F (K.curve a)<F (K.curve y) ∧ G (K.curve E.b)<G (K.curve y) := by
    rcases part with left|right
    · exact ⟨strip_above F fx (by rw [aeq]) fp um _ left,
        strip_above G gx (by rw [aeq]; exact ga.le) gp um _ left⟩
    · exact ⟨strip_above F fx fb.le fq um _ right,strip_above G gx le_rfl gq um _ right⟩
  rcases hy with early|late
  · rw [h.anchor] at early
    have al := first.monotoneOn (show a∈Icc (a-s) (a+s) by constructor <;> linarith)
      (show y∈Icc (a-s) (a+s) by constructor <;> linarith [early.1,early.2,min_le_left s q]) early.1
    change -F (K.curve a) ≤ -F (K.curve y) at al
    linarith [sep.1]
  · have br := bt.trans_le ((min_le_left r (min d η)).trans (min_le_right s q))
    rw [Real.dist_eq,abs_lt] at br
    have vy : y∈Icc (t-q) (t+q) := by constructor <;> linarith [late.1,late.2,br.2,min_le_right s q]
    have vb : E.b∈Icc (t-q) (t+q) := by constructor <;> linarith [br.1,br.2]
    have yl := last.monotoneOn vy vb late.2
    exact (not_le_of_gt sep.2) yl

theorem localized_sectors_and_sides_avoid_endpoints (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (startTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (endTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ r>0, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∀ v∈Icc (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      ∀ l u : ℝ, u<1 → Disjoint
        (stripWithSide X (K.curve E.a) P l u ∪ stripWithSide X (K.curve E.b) Q l u)
        (K.curve '' (Icc E.a (a+r) ∪ Icc (t-r) E.b)) :=
  localized_sectors_and_sides_of_endpoint_height K site startTan (endpointHeight_of_transverse endTan)

theorem localized_sectors_avoid_endpoints (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (startTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (endTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ r>0, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∀ v∈Icc (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      ∀ l u : ℝ, u<1 → Disjoint
        (Tangle.movingStrip X (K.curve E.a) P l u ∪ Tangle.movingStrip X (K.curve E.b) Q l u)
        (K.curve '' (Icc E.a (a+r) ∪ Icc (t-r) E.b)) := by
  obtain ⟨r,rp,ε,ep,avoid⟩ := localized_sectors_and_sides_avoid_endpoints K site startTan endTan
  exact ⟨r,rp,ε,ep,fun E loc v hv l u upper => (avoid E loc v hv l u upper).mono_left
    (union_subset_union subset_union_left subset_union_left)⟩

end Trefoil.OneHole.Extraction
