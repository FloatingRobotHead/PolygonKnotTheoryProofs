import TrexagonCompat
import RestoreSectorLimits
import RestoreSourceParameters
import Trefoil.SmoothingIsotopy

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology

private theorem coordinate_pair {d k : Space} (ind : LinearIndependent ℝ ![d,k]) :
    ∃ M N : Space →L[ℝ] ℝ, M d = 1 ∧ M k = 0 ∧ N d = 0 ∧ N k = 1 := by
  let v : Fin 2 → Space := ![d,k]
  let V := Submodule.span ℝ (range v)
  have coords (i : Fin 2) : ∃ M : Space →L[ℝ] ℝ, ∀ j, M (v j) = if i=j then 1 else 0 := by
    let m : V →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp ind.repr
    obtain ⟨M,hM⟩ := m.exists_extend
    refine ⟨M.toContinuousLinearMap,?_⟩
    intro j
    let x : V := ⟨v j,Submodule.subset_span ⟨j,rfl⟩⟩
    have e := LinearMap.congr_fun hM x
    change M (v j) = _
    change M (v j) = ind.repr x i at e
    rw [e,ind.repr_eq_single j x rfl]
    simp [Finsupp.single_apply,eq_comm]
  obtain ⟨M,hM⟩ := coords 0
  obtain ⟨N,hN⟩ := coords 1
  exact ⟨M,N,by simpa [v] using! hM 0,by simpa [v] using! hM 1,
    by simpa [v] using! hN 0,by simpa [v] using! hN 1⟩

theorem transverse_return_height (K : AnalyticKnot) {a t i : ℝ}
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a, deriv K.curve i]) :
    ∃ H : ℝ → Space →L[ℝ] ℝ, Continuous H ∧ H t (deriv K.curve i)=1 ∧
      ∀ b, H b (K.curve b)=H b (K.curve a) := by
  obtain ⟨M,N,md,mk,nd,nk⟩ := coordinate_pair ind
  let d (b : ℝ) := K.curve b-K.curve a
  have cd : Continuous d := (K.analytic.contDiff (n:=1)).continuous.sub continuous_const
  refine ⟨fun b => M (d b) • N - N (d b) • M,
    ((M.continuous.comp cd).smul continuous_const).sub ((N.continuous.comp cd).smul continuous_const),?_,?_⟩
  · change M (K.curve t-K.curve a)*N (deriv K.curve i)-N (K.curve t-K.curve a)*M (deriv K.curve i)=1
    rw [md,mk,nd,nk]; norm_num
  · intro b
    apply sub_eq_zero.mp
    rw [←map_sub]
    change M (d b)*N (d b)-N (d b)*M (d b)=0
    ring

private theorem transverse_site_window (K : AnalyticKnot) {a t i : ℝ}
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a, deriv K.curve i]) :
    ∃ r>0, ∀ b∈ball t r, ∃ H : Space →L[ℝ] ℝ, H (K.curve b) = H (K.curve a) ∧
      StrictMonoOn (fun s => H (K.curve s)) (Icc (i-r) (i+r)) := by
  obtain ⟨H,cont,atSite,flat⟩ := transverse_return_height K ind
  have ck := K.analytic.contDiff (n:=1)
  have eval : Continuous (fun q : (Space →L[ℝ] ℝ) × Space => q.1 q.2) :=
    isBoundedBilinearMap_apply.continuous
  have pos : 0<H t (deriv K.curve i) := by rw [atSite]; exact zero_lt_one
  have c : Continuous (fun q : ℝ × ℝ => H q.1 (deriv K.curve q.2)) :=
    eval.comp ((cont.comp continuous_fst).prodMk ((ck.continuous_deriv le_rfl).comp continuous_snd))
  obtain ⟨η,ep,positive⟩ := Metric.mem_nhds_iff.mp (continuousAt_const.eventually_lt (c.continuousAt (x:=(t,i))) pos)
  refine ⟨η/2,half_pos ep,?_⟩
  intro b hb
  refine ⟨H b,flat b,strictMonoOn_of_deriv_pos (convex_Icc ..) ((H b).continuous.comp ck.continuous).continuousOn ?_⟩
  intro s hs
  rw [interior_Icc] at hs
  change 0 < deriv ((H b) ∘ K.curve) s
  rw [((H b).hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt).deriv]
  apply positive (show (b,s)∈ball (t,i) η from ?_)
  change max (dist b t) (dist s i)<η
  refine max_lt (hb.trans (show η/2 < η by linarith)) ?_
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hs.1,hs.2]

noncomputable def stripWithSide (X A P : Space) (l u : ℝ) : Set Space :=
  Tangle.movingStrip X A P l u ∪ edge A P '' Ioo 0 1

private theorem moving_heights (H : Space →L[ℝ] ℝ) {X A P : Space} {p q l u : ℝ}
    (ax : H A = H X) (lo : p < H X) (hi : H X < q) (hp : H P ∈ Icc p q) (um : u < 1) :
    ∀ z∈stripWithSide X A P l u, H z ∈ Ioo p q := by
  rintro z (moving | ⟨n,hn,rfl⟩)
  swap
  · have eq : H (edge A P n) = (1-n)*H X+n*H P := by simp [edge,ax]
    rw [eq]
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hn.2) (sub_pos.mpr lo),mul_nonneg hn.1.le (sub_nonneg.mpr hp.1)]
    · nlinarith [mul_pos (sub_pos.mpr hn.2) (sub_pos.mpr hi),mul_nonneg hn.1.le (sub_nonneg.mpr hp.2)]
  obtain ⟨⟨h,y⟩,⟨⟨hh,_⟩,hy⟩,rfl⟩ := moving
  change |y| ≤ h at hy
  change H (Tangle.cornerArc X A P h y) ∈ Ioo p q
  let n := (h+y)/2
  have nt : 0 ≤ n := by dsimp [n]; linarith [neg_le_abs y]
  have ns : n<1 := by dsimp [n]; linarith [le_abs_self y,hh.2]
  have eq : H (Tangle.cornerArc X A P h y) = (1-n)*H X+n*H P := by
    simp [Tangle.cornerArc,max_eq_right hy,ax,n]; ring
  rw [eq]
  constructor
  · nlinarith [mul_pos (sub_pos.mpr ns) (sub_pos.mpr lo),mul_nonneg nt (sub_nonneg.mpr hp.1)]
  · nlinarith [mul_pos (sub_pos.mpr ns) (sub_pos.mpr hi),mul_nonneg nt (sub_nonneg.mpr hp.2)]

theorem localized_sectors_and_sides_avoid_transverse_site (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i]) :
    ∃ r>0, ∃ ε>0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      ∀ l u : ℝ, u<1 → Disjoint
        (stripWithSide X (K.curve E.a) P l u ∪ stripWithSide X (K.curve E.b) Q l u)
        (K.curve '' (Icc (i-r) (i+r) \ Ioo (E.D.cut i).1 (E.D.cut i).2)) := by
  obtain ⟨r,rp,windows⟩ := transverse_site_window K ind
  obtain ⟨η,ep,close⟩ := localized_cut_parameters_near K span rp
  refine ⟨r,rp,min r η,lt_min rp ep,?_⟩
  intro E h
  obtain ⟨_,_,Pb,bQ,QR,_⟩ := E.times
  have atb : E.b∈ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.bracket.1,h.bracket.2.2.2,E.times.2.1,min_le_left r η]
  obtain ⟨H,flat,mono⟩ := windows E.b atb
  have flat' : H (K.curve E.b) = H (K.curve E.a) := by rw [h.anchor]; exact flat
  obtain ⟨_,li,ir,_⟩ := E.D.order i h.active.1
  let P := K.curve (E.D.cut i).1
  let Q := K.curve (E.D.cut i).2
  obtain ⟨_,v,hv,w,hw,hit⟩ := h.active.2
  let X := edge P Q v
  have meet : X = edge (K.curve E.a) (K.curve E.b) w := hit
  refine ⟨v,hv,w,hw,meet,?_⟩
  have anchor := h.anchor
  subst a
  have cutLocal : ∀ x ∈ Icc (E.D.cut i).1 (E.D.cut i).2, dist x i < r := by
    exact close E.D h.bracket.2.1.le (fun j => (h.support j).trans (ball_subset_ball (min_le_right ..))) i h.active.1
  have member {x} (hx : dist x i<r) : x∈Icc (i-r) (i+r) := by
    rw [Real.dist_eq,abs_lt] at hx
    constructor <;> linarith [hx.1,hx.2]
  have lp := member (cutLocal _ ⟨le_rfl,(li.trans ir).le⟩)
  have rq := member (cutLocal _ ⟨(li.trans ir).le,le_rfl⟩)
  have sorted : H P < H Q := mono lp rq (li.trans ir)
  have xheight : H X = (1-v)*H P + v*H Q := by simp [X,edge]
  have heights : H P < H X ∧ H X < H Q := by
    rw [xheight]
    constructor
    · nlinarith [mul_pos hv.1 (sub_pos.mpr sorted)]
    · nlinarith [mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr sorted)]
  have ax : H (K.curve E.a) = H X := by rw [meet]; simp [edge,flat']; ring
  intro l u um
  apply Set.disjoint_left.mpr
  rintro _ part ⟨s,⟨loc,tail⟩,rfl⟩
  have between : H (K.curve s) ∈ Ioo (H P) (H Q) := by
    rcases part with left|right
    · exact moving_heights H ax heights.1 heights.2 ⟨le_rfl,sorted.le⟩ um _ left
    · exact moving_heights H (flat'.trans ax) heights.1 heights.2 ⟨sorted.le,le_rfl⟩ um _ right
  rcases le_or_gt s (E.D.cut i).1 with hs|hs
  · exact (not_le_of_gt between.1) (mono.monotoneOn loc lp hs)
  · have rs := le_of_not_gt (fun lt => tail ⟨hs,lt⟩)
    exact (not_le_of_gt between.2) (mono.monotoneOn rq loc rs)

theorem localized_sectors_avoid_transverse_site (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i]) :
    ∃ r>0, ∃ ε>0, ∀ (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      X = edge (K.curve E.a) (K.curve E.b) w ∧
      ∀ l u : ℝ, u<1 → Disjoint
        (Tangle.movingStrip X (K.curve E.a) P l u ∪ Tangle.movingStrip X (K.curve E.b) Q l u)
        (K.curve '' (Icc (i-r) (i+r) \ Ioo (E.D.cut i).1 (E.D.cut i).2)) := by
  obtain ⟨r,rp,ε,ep,avoid⟩ := localized_sectors_and_sides_avoid_transverse_site K span ind
  refine ⟨r,rp,ε,ep,?_⟩
  intro E loc
  obtain ⟨v,hv,w,hw,hit,clear⟩ := avoid E loc
  exact ⟨v,hv,w,hw,hit,fun l u upper => (clear l u upper).mono_left
    (union_subset_union subset_union_left subset_union_left)⟩

end Trefoil.OneHole.Extraction
