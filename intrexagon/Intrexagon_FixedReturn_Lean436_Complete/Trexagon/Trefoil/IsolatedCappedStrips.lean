import TrexagonCompat
import Trefoil.TerminalCapClearance

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
open private stripWithSide_in_sector from RestoreSingleContact
open private coordinate_pair from RestoreTransverseSite
open private monotone_window strip_above from RestoreEndpointSectors

private theorem initial_sectors_clear (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t) (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a]) :
    ∃ s>0, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∀ v∈Icc (0:ℝ) 1, ∀ l u : ℝ, u<1 →
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      Disjoint (stripWithSide X (K.curve E.a) P l u ∪ stripWithSide X (K.curve E.b) Q l u)
        (K.curve '' Icc E.a (a+s)) := by
  obtain ⟨M,N,md,mk,nd,nk⟩ := coordinate_pair ind
  let F := M-N
  have direction : F (K.curve t)-F (K.curve a)=1 := by
    rw [←map_sub]; change M _-N _=1; rw [md,nd]; ring
  have inc : 0<(-F) (deriv K.curve a) := by change 0< -(M _-N _); rw [mk,nk]; norm_num
  obtain ⟨s,sp,first⟩ := monotone_window K (-F) inc
  obtain ⟨z,hz,hit⟩ := site.2
  have fi : F (K.curve a)<F (K.curve i) := by
    rw [hit]; simp only [edge,map_add,map_smul,smul_eq_mul]; nlinarith [mul_pos hz.1 (show 0<F (K.curve t)-F (K.curve a) by linarith)]
  have ft : F (K.curve a)<F (K.curve t) := by linarith
  have c := (K.analytic.contDiff (n:=1)).continuous
  have near : ∀ᶠ p : Space × ℝ in 𝓝 (K.curve i,t), F (K.curve a)<F p.1 ∧ F (K.curve a)<F (K.curve p.2) :=
    (continuousAt_const.eventually_lt ((F.continuous.comp continuous_fst).continuousAt (x:=(K.curve i,t))) fi).and
      (continuousAt_const.eventually_lt (((F.continuous.comp c).comp continuous_snd).continuousAt (x:=(K.curve i,t))) ft)
  obtain ⟨ε,ep,safe⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨s,sp,ε,ep,?_⟩
  intro E loc v hv l u um
  dsimp only
  have bd : dist E.b t<ε := by
    rw [Real.dist_eq,abs_lt]; obtain ⟨_,lp,pb,bq,qr,_⟩ := E.times
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2]
  have good {x} (hx : x∈E.D.room i) := safe
    (show (x,E.b)∈ball (K.curve i,t) ε from max_lt (loc.support i hx) bd)
  have o := E.D.order i loc.active.1
  have lr := (o.2.1.trans o.2.2.1).le
  have left := good (E.D.localArc i loc.active.1 ⟨_,left_mem_Icc.mpr lr,rfl⟩)
  have right := good (E.D.localArc i loc.active.1 ⟨_,right_mem_Icc.mpr lr,rfl⟩)
  have mid := good (E.D.localEdge i loc.active.1 ⟨v,hv,rfl⟩)
  apply Set.disjoint_left.mpr
  rintro _ part ⟨y,hy,rfl⟩
  rw [loc.anchor] at hy
  have less := first.monotoneOn (show a∈Icc (a-s) (a+s) by constructor <;> linarith)
    (show y∈Icc (a-s) (a+s) from ⟨by linarith [hy.1],hy.2⟩) hy.1
  change -F (K.curve a)≤ -F (K.curve y) at less
  apply (not_lt_of_ge (le_of_neg_le_neg less))
  rcases part with early|late
  · exact strip_above F mid.1 (by rw [loc.anchor]) left.1 um _ early
  · exact strip_above F mid.1 mid.2.le right.1 um _ late

theorem sectors_clear_before_terminal_trim (K : AnalyticKnot) {a t i f : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (obs : SiteObservation K a t i) (afterSite : i<f) (before : f<t) :
    ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
      let P := K.curve (E.D.cut i).1
      let Q := K.curve (E.D.cut i).2
      let X := edge P Q v
      X=edge (K.curve E.a) (K.curve E.b) w ∧ ∀ g h : ℝ, h<1 →
        Disjoint (stripWithSide X (K.curve E.a) P g h ∪ stripWithSide X (K.curve E.b) Q g h)
          (K.curve '' Icc E.a (E.D.cut i).1 ∪ K.curve '' Icc (E.D.cut i).2 f) := by
  obtain ⟨s,sp,e,ep,start⟩ := initial_sectors_clear K site ind
  obtain ⟨q,qp,d,dp,mid⟩ := localized_sectors_and_sides_at_site K span obs
  let R := Icc (a+s) f \ Ioo (i-q) (i+q)
  let W := (K.curve '' R)ᶜ
  have openW : IsOpen W := ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image
    (K.analytic.contDiff (n:=1)).continuous).isClosed.isOpen_compl
  have starts : K.curve a∈W := by
    rintro ⟨j,hj,eq⟩
    exact curve_distinct_short K (by linarith [hj.1.1] : a<j) (hj.1.2.trans_lt (before.trans span)) eq
  have stops : K.curve t∈W := by
    rintro ⟨j,hj,eq⟩
    exact (curve_distinct_short K (hj.1.2.trans_lt before) (by linarith [hj.1.1])).symm eq
  have cover : ∀ j∈physicalSites K a t, K.curve j∈W := by
    intro j hj; rw [single j hj]
    rintro ⟨k,hk,eq⟩
    rcases lt_trichotomy k i with lt|eq'|gt
    · exact (curve_distinct_short K lt (by linarith [hk.1.1,site.1.2])).symm eq
    · exact hk.2 (by rw [eq']; constructor <;> linarith)
    · exact curve_distinct_short K gt (by linarith [hk.1.2,site.1.1]) eq
  obtain ⟨c,cp,off⟩ := localized_sectors_avoid_remote_source K site openW starts stops cover
  let ε := min (t-f) (min e (min d c))
  refine ⟨ε,lt_min (sub_pos.mpr before) (lt_min ep (lt_min dp cp)),?_⟩
  intro E loc
  have de : ε≤min d c := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨v,hv,w,hw,hit,localClear⟩ := mid E (loc.mono (de.trans (min_le_left ..)))
  have ini := start E (loc.mono ((min_le_right ..).trans (min_le_left ..))) v (Ioo_subset_Icc_self hv)
  have remote := off E (loc.mono (de.trans (min_le_right ..))) v (Ioo_subset_Icc_self hv)
  have fL : f<E.L := by linarith [min_le_left (t-f) (min e (min d c)),loc.bracket.1]
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  have Lb := E.times.2.1.trans E.times.2.2.1
  refine ⟨v,hv,w,hw,hit,?_⟩
  intro g h um
  apply Set.disjoint_left.mpr
  rintro y hy hy'
  obtain ⟨x,hx,xf,out,rfl⟩ : ∃ x∈Icc E.a E.b, x≤f ∧ x∉Ioo (E.D.cut i).1 (E.D.cut i).2 ∧ K.curve x=y := by
    rcases hy' with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨x,⟨hx.1,hx.2.trans ((li.trans ir).trans (rL.trans Lb)).le⟩,hx.2.trans (li.trans afterSite).le,fun k => not_lt_of_ge hx.2 k.1,rfl⟩
    · exact ⟨x,⟨(al.trans (li.trans ir)).le.trans hx.1,hx.2.trans (fL.trans Lb).le⟩,hx.2,fun k => not_lt_of_ge hx.1 k.2,rfl⟩
  by_cases early : x≤a+s
  · exact Set.disjoint_left.mp (ini g h um) hy ⟨x,⟨hx.1,early⟩,rfl⟩
  by_cases cent : x∈Ioo (i-q) (i+q)
  · exact Set.disjoint_left.mp (localClear g h um) hy ⟨x,⟨Ioo_subset_Icc_self cent,out⟩,rfl⟩
  have inR : x∈R := ⟨⟨(lt_of_not_ge early).le,xf⟩,cent⟩
  apply Set.disjoint_left.mp remote ((union_subset_union (stripWithSide_in_sector um) (stripWithSide_in_sector um)) hy)
  exact ⟨⟨x,hx,rfl⟩,fun bad => bad ⟨x,inR,rfl⟩⟩

end Trefoil.OneHole.Extraction
