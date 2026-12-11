import TrexagonCompat
import RestoreSingleContact

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private coordinate_pair transverse_site_window from RestoreTransverseSite
open private monotone_window from RestoreEndpointSectors

noncomputable def privateSides (K : AnalyticKnot) (a l r b : ℝ) : Set Space :=
  edge (K.curve a) (K.curve l) '' Ioo 0 1 ∪
  edge (K.curve b) (K.curve r) '' Ioo 0 1

private theorem edge_above (H : Space →L[ℝ] ℝ) {A P : Space} {c u : ℝ}
    (ha : c≤H A) (hp : c<H P) (hu : u∈Ioo (0:ℝ) 1) :
    c < H (edge A P u) := by
  simp only [edge,map_add,map_smul,smul_eq_mul]
  nlinarith [mul_nonneg (sub_nonneg.mpr hu.2.le) (sub_nonneg.mpr ha),
    mul_pos hu.1 (sub_pos.mpr hp)]

private theorem edge_between (H : Space →L[ℝ] ℝ) {A P : Space} {p q u : ℝ}
    (ha : H A∈Ioo p q) (hp : H P∈Icc p q) (hu : u∈Ioo (0:ℝ) 1) :
    H (edge A P u)∈Ioo p q := by
  simp only [edge,map_add,map_smul,smul_eq_mul]
  constructor <;>
    nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr ha.1),
      mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr ha.2),
      mul_nonneg hu.1.le (sub_nonneg.mpr hp.1),
      mul_nonneg hu.1.le (sub_nonneg.mpr hp.2)]

theorem localized_private_sides_avoid_endpoints (K : AnalyticKnot) {a t i : ℝ}
    (site : i∈physicalSites K a t)
    (startTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (endTan : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ r>0, ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      Disjoint (privateSides K E.a (E.D.cut i).1 (E.D.cut i).2 E.b)
        (K.curve '' (Icc E.a (a+r) ∪ Icc (t-r) E.b)) := by
  obtain ⟨M,N,md,mk,nd,nk⟩ := coordinate_pair startTan
  obtain ⟨U,V,ud,uk,vd,vk⟩ := coordinate_pair endTan
  let F := M-N
  let G := V-U
  have fdir : F (K.curve t)-F (K.curve a)=1 := by
    rw [←map_sub]; change M _-N _=1; rw [md,nd]; ring
  have gdir : G (K.curve t)-G (K.curve a)=-1 := by
    rw [←map_sub]; change V _-U _= -1; rw [vd,ud]; ring
  have fa : 0<(-F) (deriv K.curve a) := by change 0< -(M _-N _); rw [mk,nk]; norm_num
  have gt : 0<G (deriv K.curve t) := by change 0<V _-U _; rw [vk,uk]; norm_num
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
  refine ⟨r,rp,ε,lt_min rp (lt_min dp ep),?_⟩
  intro E h
  have bt : dist E.b t<ε := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [h.bracket.1,h.bracket.2.2.2,
      E.times.2.1,E.times.2.2.1,E.times.2.2.2.1,E.times.2.2.2.2.1]
  have bnear := close (bt.trans_le ((min_le_right r _).trans (min_le_right d η)))
  have near {x} (hx : x∈E.D.room i) : (x,K.curve E.b) ∈ room := by
    apply roomNear
    exact max_lt ((h.support i hx).trans_le ((min_le_right r _).trans (min_le_left d η))) bnear
  let P := K.curve (E.D.cut i).1
  let Q := K.curve (E.D.cut i).2
  have order := E.D.order i h.active.1
  have pair := (order.2.1.trans order.2.2.1).le
  have insideArc := E.D.localArc i h.active.1
  obtain ⟨fp,fb,gp,ga⟩ := near (insideArc ⟨_,⟨le_rfl,pair⟩,rfl⟩)
  obtain ⟨fq,_,gq,_⟩ := near (insideArc ⟨_,⟨pair,le_rfl⟩,rfl⟩)
  change F (K.curve a)<F P at fp
  change F (K.curve a)<F Q at fq
  change G (K.curve E.b)<G P at gp
  change G (K.curve E.b)<G Q at gq
  apply Set.disjoint_left.mpr
  rintro y part ⟨s',hs',eq⟩
  have sep : F (K.curve a)<F y ∧ G (K.curve E.b)<G y := by
    rcases part with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact ⟨edge_above F (by rw [show E.a=a from h.anchor]) fp hu,
        edge_above G (by rw [show E.a=a from h.anchor]; exact ga.le) gp hu⟩
    · exact ⟨edge_above F fb.le fq hu,edge_above G le_rfl gq hu⟩
  rw [←eq] at sep
  rcases hs' with early|late
  · rw [show E.a=a from h.anchor] at early
    have al := first.monotoneOn (show a∈Icc (a-s) (a+s) by constructor <;> linarith)
      (show s'∈Icc (a-s) (a+s) by constructor <;> linarith [early.1,early.2,min_le_left s q]) early.1
    change -F (K.curve a) ≤ -F (K.curve s') at al
    linarith [sep.1]
  · have br := bt.trans_le ((min_le_left r (min d η)).trans (min_le_right s q))
    rw [Real.dist_eq,abs_lt] at br
    have vy : s'∈Icc (t-q) (t+q) := by constructor <;> linarith [late.1,late.2,br.2,min_le_right s q]
    have vb : E.b∈Icc (t-q) (t+q) := by constructor <;> linarith [br.1,br.2]
    exact (not_le_of_gt sep.2) (last.monotoneOn vy vb late.2)

theorem localized_private_sides_avoid_transverse_site (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (ind : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i]) :
    ∃ r>0, ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      Disjoint (privateSides K E.a (E.D.cut i).1 (E.D.cut i).2 E.b)
        (K.curve '' (Icc (i-r) (i+r) \ Ioo (E.D.cut i).1 (E.D.cut i).2)) := by
  obtain ⟨r,rp,windows⟩ := transverse_site_window K ind
  obtain ⟨η,ep,close⟩ := localized_cut_parameters_near K span rp
  refine ⟨r,rp,min r η,lt_min rp ep,?_⟩
  intro E h
  have atb : E.b∈ball t r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.bracket.1,h.bracket.2.2.2,E.times.2.1,
      E.times.2.2.1,E.times.2.2.2.1,E.times.2.2.2.2.1,min_le_left r η]
  obtain ⟨H,flat,mono⟩ := windows E.b atb
  have flat' : H (K.curve E.b) = H (K.curve E.a) := by rw [show E.a=a from h.anchor]; exact flat
  obtain ⟨_,li,ir,_⟩ := E.D.order i h.active.1
  let P := K.curve (E.D.cut i).1
  let Q := K.curve (E.D.cut i).2
  obtain ⟨_,v,hv,w,hw,hit⟩ := h.active.2
  let X := edge P Q v
  have meet : X = edge (K.curve E.a) (K.curve E.b) w := hit
  have anchor := h.anchor
  subst a
  have cutLocal : ∀ x ∈ Icc (E.D.cut i).1 (E.D.cut i).2, dist x i < r :=
    close E.D h.bracket.2.1.le
      (fun j => (h.support j).trans (ball_subset_ball (min_le_right ..))) i h.active.1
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
  apply Set.disjoint_left.mpr
  rintro y part ⟨s,⟨loc,tail⟩,eq⟩
  have between : H y∈Ioo (H P) (H Q) := by
    rcases part with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact edge_between H (ax ▸ heights) ⟨le_rfl,sorted.le⟩ hu
    · exact edge_between H ((flat'.trans ax) ▸ heights) ⟨sorted.le,le_rfl⟩ hu
  rw [←eq] at between
  rcases le_or_gt s (E.D.cut i).1 with hs|hs
  · exact (not_le_of_gt between.1) (mono.monotoneOn loc lp hs)
  · have rs := le_of_not_gt (fun lt => tail ⟨hs,lt⟩)
    exact (not_le_of_gt between.2) (mono.monotoneOn rq loc rs)

private theorem edge_in_sector (X A P : Space) : edge A P '' Icc (0:ℝ) 1 ⊆ sector X A P := by
  rintro _ ⟨u,hu,rfl⟩
  refine mem_iUnion₂.mpr ⟨1,by norm_num,2*u-1,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
  rw [Tangle.corner_straight X A P (by constructor <;> linarith [hu.1,hu.2])]
  congr 1
  ring

theorem localized_single_private_sides_clear (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t)
    (single : ∀ j∈physicalSites K a t, j=i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε>0, ∀ E : Event K, LocalizedLoss K a t i ε E →
      Disjoint (privateSides K E.a (E.D.cut i).1 (E.D.cut i).2 E.b)
        (K.curve '' Icc E.a (E.D.cut i).1 ∪ K.curve '' Icc (E.D.cut i).2 E.b) := by
  have anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a] := by
    apply linearIndependent_fin2.mpr
    refine ⟨K.regular a,?_⟩
    intro k called
    change k • deriv K.curve a = K.curve t-K.curve a at called
    apply PhysicalWall.exposed_no_tangent_secant exposed
      (curve_distinct_short K (site.1.1.trans site.1.2) span) k
    rw [called]; abel
  obtain ⟨s,sp,e,ep,ends⟩ := localized_private_sides_avoid_endpoints K site anchor moving
  obtain ⟨q,qp,d,dp,mid⟩ := localized_private_sides_avoid_transverse_site K span active
  let R := Icc (a+s) (t-s) \ Ioo (i-q) (i+q)
  let W := (K.curve '' R)ᶜ
  have openW : IsOpen W := ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image
    (K.analytic.contDiff (n:=1)).continuous).isClosed.isOpen_compl
  have starts : K.curve a∈W := by
    rintro ⟨j,hj,eq⟩
    exact curve_distinct_short K (by linarith [hj.1.1] : a<j) (by linarith [hj.1.2]) eq
  have stops : K.curve t∈W := by
    rintro ⟨j,hj,eq⟩
    exact (curve_distinct_short K (by linarith [hj.1.2] : j<t) (by linarith [hj.1.1])).symm eq
  have cover : ∀ j∈physicalSites K a t, K.curve j∈W := by
    intro j hj
    rw [single j hj]
    rintro ⟨k,hk,eq⟩
    rcases lt_trichotomy k i with lt|eq'|gt
    · exact (curve_distinct_short K lt (by linarith [hk.1.1,site.1.2])).symm eq
    · exact hk.2 (by rw [eq']; constructor <;> linarith)
    · exact curve_distinct_short K gt (by linarith [hk.1.2,site.1.1]) eq
  obtain ⟨c,cp,off⟩ := localized_sectors_avoid_remote_source K site openW starts stops cover
  let ε := min d (min e c)
  refine ⟨ε,lt_min dp (lt_min ep cp),?_⟩
  intro E h
  have localClear := mid E (h.mono (min_le_left ..))
  have ends' := ends E (h.mono ((min_le_right ..).trans (min_le_left ..)))
  have off' := off E (h.mono ((min_le_right ..).trans (min_le_right ..)))
    (1/2) (by constructor <;> norm_num)
  let X := edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) (1/2)
  apply Set.disjoint_left.mpr
  rintro y hy source
  obtain ⟨al,li,ir,rL⟩ := E.D.order i h.active.1
  have rb := rL.trans (E.times.2.1.trans E.times.2.2.1)
  obtain ⟨x,hx,out,rfl⟩ : ∃ x∈Icc E.a E.b, x∉Ioo (E.D.cut i).1 (E.D.cut i).2 ∧ K.curve x=y := by
    rcases source with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · exact ⟨x,⟨hx.1,hx.2.trans ((li.trans ir).trans rb).le⟩,
        fun in' => (not_le_of_gt in'.1) hx.2,rfl⟩
    · exact ⟨x,⟨(al.trans (li.trans ir)).le.trans hx.1,hx.2⟩,
        fun in' => (not_le_of_gt in'.2) hx.1,rfl⟩
  by_cases early : x≤a+s
  · exact Set.disjoint_left.mp ends' hy ⟨x,Or.inl ⟨hx.1,early⟩,rfl⟩
  by_cases late : t-s≤x
  · exact Set.disjoint_left.mp ends' hy ⟨x,Or.inr ⟨late,hx.2⟩,rfl⟩
  by_cases cent : x∈Ioo (i-q) (i+q)
  · exact Set.disjoint_left.mp localClear hy ⟨x,⟨Ioo_subset_Icc_self cent,out⟩,rfl⟩
  have inR : x∈R := ⟨⟨(lt_of_not_ge early).le,(lt_of_not_ge late).le⟩,cent⟩
  apply Set.disjoint_left.mp off' _ ⟨⟨x,hx,rfl⟩,fun bad => bad ⟨x,inR,rfl⟩⟩
  exact (union_subset_union ((image_mono Ioo_subset_Icc_self).trans (edge_in_sector X _ _))
    ((image_mono Ioo_subset_Icc_self).trans (edge_in_sector X _ _))) hy

end Trefoil.OneHole.Extraction
