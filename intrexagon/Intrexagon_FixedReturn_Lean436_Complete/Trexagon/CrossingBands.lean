import TrexagonCompat
import Trefoil.LocalCrossingBox
import InscribedTrefoilWithHole

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def chordBand (k : ℝ) (p : Time × Time) : ℝ × ℂ :=
  (p.1, (p.2:ℂ) * crossingStrand k p.1)

private theorem nonvanishing_strand {k : ℝ} (nz : k≠0) (z : Time) : crossingStrand k z≠0 := by
  intro e
  have re := congrArg Complex.re e
  have im := congrArg Complex.im e
  change (1-2*(z:ℝ))/2=0 at re
  change k*(1-(1-2*(z:ℝ))^2)=0 at im
  have zero : 1-2*(z:ℝ)=0 := by linarith
  simp [zero,nz] at im

theorem chordBand_isEmbedding {k : ℝ} (nz : k≠0) : Topology.IsEmbedding (chordBand k) := by
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · unfold chordBand; fun_prop
  · intro x y e
    have a : x.1=y.1 := Subtype.ext (congrArg Prod.fst e)
    have t := congrArg Prod.snd e
    change (x.2:ℂ)*crossingStrand k x.1=(y.2:ℂ)*crossingStrand k y.1 at t
    rw [a] at t
    have eq := mul_right_cancel₀ (nonvanishing_strand nz _) t
    exact Prod.ext a (Subtype.ext (Complex.ofReal_injective eq))

theorem chordBand_short_edges (k m : ℝ) (u : Time) :
    chordBand k (0,u)=chordBand m (0,u) ∧ chordBand k (1,u)=chordBand m (1,u) := by
  constructor <;> norm_num [chordBand,crossingStrand]

private theorem strand_in_disk {k : ℝ} (small : |k| < 1/4) (z : Time) :
    ‖crossingStrand k z‖ < 1 := by
  let x := 1-2*(z:ℝ)
  have xl : -1 ≤ x := by dsimp [x]; linarith [z.property.2]
  have xr : x ≤ 1 := by dsimp [x]; linarith [z.property.1]
  have sq : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr xr) (show 0 ≤ 1+x by linarith)]
  have realBound : |x/2| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨xl,xr⟩) (by norm_num)
  have imagBound : |k*(1-x^2)| ≤ |k| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr sq)]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [sq_nonneg x])
  have bound := Complex.norm_le_abs_re_add_abs_im (crossingStrand k z)
  change ‖crossingStrand k z‖ ≤ |x/2|+|k*(1-x^2)| at bound
  linarith

noncomputable def OrientedBandRails (K : AnalyticKnot) (a l r s : ℝ) (B : Time × Time → Space) : Prop :=
  ∃ fixed returning : Time → ℝ, StrictAnti fixed ∧ StrictMono returning ∧ Continuous fixed ∧ Continuous returning ∧ ∀ z : Time,
    fixed z ∈ Ioo 0 1 ∧ returning z ∈ Ioo 0 1 ∧
    B (z,0) = edge (K.curve l) (K.curve r) (fixed z) ∧
    B (z,1) = edge (K.curve s) (K.curve a) (returning z)

theorem oriented_rails_of_marks (K : AnalyticKnot) (a l r s : ℝ) (box : (ℝ × ℂ) ≃ₜ Space)
    (k v w sh ρ g : ℝ) (hρ : 0 < ρ) (gs : 0 < g)
    (marked : ∀ z : Time,
      let i := v+sh+ρ*(1-2*(z:ℝ))
      let t := (w+ρ*(1-2*(z:ℝ)))/g
      i∈Ioo (0:ℝ) 1 ∧ t∈Ioo (0:ℝ) 1 ∧
      box (z.val,0)=edge (K.curve l) (K.curve r) i ∧
      box (z.val,crossingStrand k z)=edge (K.curve a) (K.curve s) t) :
    OrientedBandRails K a l r s (box ∘ chordBand k) := by
  let u (z : Time) := ρ*(1-2*(z:ℝ))
  have anti : StrictAnti u := by
    intro z z' zz
    exact mul_lt_mul_of_pos_left (by linarith only [show (z:ℝ)<(z':ℝ) from zz]) hρ
  refine ⟨fun z => v+sh+u z,fun z => 1-(w+u z)/g,
    fun _ _ zz => add_lt_add_right (anti zz) _,
    fun _ _ zz => sub_lt_sub_left (div_lt_div_of_pos_right (add_lt_add_right (anti zz) _) gs) _,
    by dsimp [u]; fun_prop,by dsimp [u]; fun_prop,?_⟩
  intro z
  obtain ⟨first,second,fixed,moving⟩ := marked z
  refine ⟨first,⟨by linarith only [second.2],by linarith only [second.1]⟩,?_,?_⟩
  · simpa [chordBand] using! fixed
  · calc
      (box ∘ chordBand (k)) (z,1) = edge (K.curve a) (K.curve s) ((w+u z)/g) :=
        by simpa [chordBand,u] using! moving
      _ = _ := by unfold edge; module

theorem oriented_bands_at_resolved_crossing (K : AnalyticKnot) {a l r b w v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (tr : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (ow : IsOpen W) (contains : edge (K.curve l) (K.curve r) v ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)), height b=0 ∧
    ∀ᶠ s in 𝓝[≠] b,
      Topology.IsEmbedding (box s ∘ chordBand (height s)) ∧
      Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1} ∧
      OrientedBandRails K a l r s (box s ∘ chordBand (height s)) ∧
      ∀ p : Time × Time,
        let y := box s (chordBand (height s) p)
        y∈W ∧ (y ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ p.2=0) ∧
        (y ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ p.2=1) := by
  obtain ⟨box,height,atb,_,_,near,model,ρ,hρ,shift,g,_,gb,marks⟩ := marked_local_chord_box_at K hv hw hit tr ow contains
  refine ⟨box,height,atb,?_⟩
  have absC : Continuous (fun s => |height s|) := height.continuous.abs
  have small : ∀ᶠ s in 𝓝[≠] b, |height s|<1/4 :=
    (absC.continuousAt.eventually_lt_const (by change |height b|<1/4; rw [atb,abs_zero]; norm_num)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ s in 𝓝 b, 0 < g s := g.continuous.continuousAt.eventually
    (isOpen_Ioi.mem_nhds (show g b ∈ Ioi (0:ℝ) by simpa only [gb,mem_Ioi] using! (zero_lt_one : (0:ℝ)<1)))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,model,small,
    marks.filter_mono nhdsWithin_le_nhds,pos.filter_mono nhdsWithin_le_nhds] with s data iso small marked gs
  have nz : height s≠0 := by
    intro zero
    let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
    have vanishes : crossingStrand (height s) mid=0 := by
      rw [zero]; apply Complex.ext <;> norm_num [crossingStrand,mid]
    obtain ⟨F,_,_,mark,_⟩ := iso
    have e := (mark mid).2
    rw [vanishes] at e
    have e' := (mark mid).1
    have impossible := congrArg Prod.snd (e.symm.trans e')
    simp [halfTurn] at impossible
  have rails := oriented_rails_of_marks K a l r s (box s) (height s) v w (shift s) ρ (g s) hρ gs marked
  refine ⟨(box s).isEmbedding.comp (chordBand_isEmbedding nz),iso,rails,?_⟩
  rintro ⟨z,u⟩
  let c := crossingStrand (height s) z
  have unit : ‖(u:ℂ)*c‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
    exact mul_le_one₀ u.property.2 (norm_nonneg _) (strand_in_disk small z).le
  have inside := data.1 (show ((z:ℝ),(u:ℂ)*c) ∈ cylinder from
    ⟨z.property,by simpa using! unit⟩)
  obtain ⟨fixed,moved⟩ := data.2 z _ unit
  refine ⟨inside,fixed.trans ?_,moved.trans ?_⟩
  · change (u:ℂ)*c=0 ↔ u=0
    constructor
    · intro h
      have e := (mul_eq_zero.mp h).resolve_right (nonvanishing_strand nz z)
      exact Subtype.ext (Complex.ofReal_injective e)
    · rintro rfl; simp
  · change (u:ℂ)*c=c ↔ u=1
    constructor
    · intro h
      have e := mul_right_cancel₀ (nonvanishing_strand nz z) (h.trans (one_mul c).symm)
      exact Subtype.ext (Complex.ofReal_injective e)
    · rintro rfl; simp

theorem bands_at_resolved_crossing (K : AnalyticKnot) {a l r b w v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (tr : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a])
    {W : Set Space} (ow : IsOpen W) (contains : edge (K.curve l) (K.curve r) v ∈ W) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)), height b=0 ∧
    ∀ᶠ s in 𝓝[≠] b,
      Topology.IsEmbedding (box s ∘ chordBand (height s)) ∧
      Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1} ∧
      ∀ p : Time × Time,
        let y := box s (chordBand (height s) p)
        y∈W ∧ (y ∈ edge (K.curve l) (K.curve r) '' Icc 0 1 ↔ p.2=0) ∧
        (y ∈ edge (K.curve a) (K.curve s) '' Icc 0 1 ↔ p.2=1) := by
  obtain ⟨box,height,zero,good⟩ := oriented_bands_at_resolved_crossing K hv hw hit tr ow contains
  exact ⟨box,height,zero,good.mono fun s d => ⟨d.1,d.2.1,d.2.2.2⟩⟩

theorem oriented_resolved_family_band {K : AnalyticKnot} {a L R b : ℝ}
    (D : ResolvedSweep K a L R) (ev : b∈D.events) :
    ∃ i ∈ D.sites, b ∈ secantEvents K a (D.cut i).1 (D.cut i).2 L R ∧
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)), height b=0 ∧
      ∀ᶠ s in 𝓝[≠] b,
        Topology.IsEmbedding (box s ∘ chordBand (height s)) ∧
        Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1} ∧
        OrientedBandRails K a (D.cut i).1 (D.cut i).2 s (box s ∘ chordBand (height s)) ∧
        ∀ p : Time × Time, box s (chordBand (height s) p) ∈ D.family s ↔ p.2=0 ∨ p.2=1 := by
  obtain ⟨i,hi,hb,v,hv,w,hw,hit⟩ := mem_iUnion₂.mp ev
  let X := edge (K.curve (D.cut i).1) (K.curve (D.cut i).2) v
  let S := K.curve '' Icc a (D.cut i).1 ∪ K.curve '' Icc (D.cut i).2 R
  let W := D.room i ∩ Sᶜ
  have con := (K.analytic.contDiff (n:=1)).continuous
  have ow : IsOpen W := (D.openRoom i).inter
    (((isCompact_Icc.image con).union (isCompact_Icc.image con)).isClosed.isOpen_compl)
  have here : X∈W := ⟨D.localEdge i hi ⟨v,Ioo_subset_Icc_self hv,rfl⟩,
    Set.disjoint_left.mp (D.clear i hi) ⟨v,hv,rfl⟩⟩
  have free (t : ℝ) (tR : t≤R) : Disjoint W (D.remainder t i) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨room,out⟩ (⟨s,hs,rfl⟩|others)
    · apply out
      rcases le_or_gt s (D.cut i).1 with h|h
      · exact Or.inl ⟨s,⟨hs.1.1,h⟩,rfl⟩
      · exact Or.inr ⟨s,⟨le_of_not_gt (fun k => hs.2 i hi ⟨h,k⟩),hs.1.2.trans tR⟩,rfl⟩
    · obtain ⟨j,hj,n⟩ := mem_iUnion₂.mp others
      obtain ⟨diff,h⟩ := mem_iUnion.mp n
      exact Set.disjoint_left.mp (D.apart hj hi diff) (D.localEdge j hj h) room
  obtain ⟨box,height,atb,B⟩ := oriented_bands_at_resolved_crossing K hv hw hit
    (D.transverse i hi b ⟨hb,v,hv,w,hw,hit⟩) ow here
  refine ⟨i,hi,⟨hb,v,hv,w,hw,hit⟩,box,height,atb,?_⟩
  have time : ∀ᶠ s in 𝓝[≠] b, s<R := (eventually_lt_nhds
    (D.interiorTimes i hi ⟨hb,v,hv,w,hw,hit⟩).2).filter_mono nhdsWithin_le_nhds
  filter_upwards [B,time] with s band sR
  refine ⟨band.1,band.2.1,band.2.2.1,?_⟩
  intro p
  obtain ⟨inW,first,second⟩ := band.2.2.2 p
  have out := Set.disjoint_left.mp (free s sR.le) inW
  have reverse : returnEdge K a s = edge (K.curve a) (K.curve s) '' Icc 0 1 := by
    ext z; constructor <;> rintro ⟨k,hk,rfl⟩ <;>
      exact ⟨1-k,⟨by linarith [hk.2],by linarith [hk.1]⟩,by unfold edge; module⟩
  rw [←first,←second,←reverse]
  constructor
  · rintro ((source|ret)|cuts)
    · exact (out (Or.inl source)).elim
    · exact Or.inr ret
    · obtain ⟨j,hj,edgeJ⟩ := mem_iUnion₂.mp cuts
      by_cases eq : j=i
      · exact Or.inl (eq ▸ edgeJ)
      · exact (out (Or.inr (mem_iUnion₂.mpr ⟨j,hj,mem_iUnion.mpr ⟨eq,edgeJ⟩⟩))).elim
  · rintro (e|ret)
    · exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,e⟩)
    · exact Or.inl (Or.inr ret)

theorem resolved_family_band {K : AnalyticKnot} {a L R b : ℝ}
    (D : ResolvedSweep K a L R) (ev : b∈D.events) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)), height b=0 ∧
      ∀ᶠ s in 𝓝[≠] b,
        Topology.IsEmbedding (box s ∘ chordBand (height s)) ∧
        Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1} ∧
        ∀ p : Time × Time, box s (chordBand (height s) p) ∈ D.family s ↔ p.2=0 ∨ p.2=1 := by
  obtain ⟨_,_,_,box,height,zero,good⟩ := oriented_resolved_family_band D ev
  exact ⟨box,height,zero,good.mono fun s d => ⟨d.1,d.2.1,d.2.2.2⟩⟩

private theorem normalization_log {k : ℝ} {sgn : Bool} (small : |k|<1/4)
    (iso : Relative 0 (crossingStrand k) 0 (halfTurn sgn) {0,1}) :
    ∃ L : C(Time,ℂ), (∀ z, Complex.exp (L z)*crossingStrand k z=halfTurn sgn z) ∧
      L 0=0 ∧ L 1=0 := by
  have size (z : Time) : ‖halfTurn sgn z‖ = (1:ℝ)/2 := by
    cases sgn <;> simp [halfTurn,norm_mul,Complex.norm_exp]
  have nz (z : Time) : crossingStrand k z≠0 := by
    obtain ⟨F,_,_,mark,_⟩ := iso
    intro vanishes
    have e := (mark z).2
    rw [vanishes] at e
    have impossible := congrArg Prod.snd (e.symm.trans (mark z).1)
    simp [halfTurn] at impossible
  have ed : ∀ z ∈ ({0,1} : Set Time), (0 : C(Time,ℂ)) z=0 ∧ crossingStrand k z=halfTurn sgn z := by
    intro z hz
    obtain ⟨F,_,_,mark,_,fixed⟩ := iso
    have e := (mark z).2
    rw [fixed z hz] at e
    exact ⟨rfl,congrArg Prod.snd e⟩
  obtain ⟨L,moves,zero⟩ := (relative_iff_log 0 (crossingStrand k) 0 (halfTurn sgn) {0,1}
    (by intro z; norm_num [max_lt_iff,size,strand_in_disk small]) nz ed).mp iso
  exact ⟨L,by simpa using! moves,zero 0 (by simp),zero 1 (by simp)⟩

theorem actual_band_full_twist {k m : ℝ} (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1}) :
    ∃ L : C(Time,ℂ), L 0=0 ∧ L 1=2 * Real.pi * Complex.I ∧
      ∀ z u : Time, Complex.exp (L z)*(chordBand k (z,u)).2=(chordBand m (z,u)).2 := by
  obtain ⟨A,ae,a0,a1⟩ := normalization_log sk lo
  obtain ⟨B,be,b0,b1⟩ := normalization_log sm hi
  obtain ⟨C,c0,c1,ce,_⟩ := resolutions_differ_by_one
  refine ⟨C+A-B,?_,?_,?_⟩
  · simp [c0,a0,b0]
  · simp [c1,a1,b1]
  intro z u
  change Complex.exp ((C z+A z)-B z)*((u:ℂ)*crossingStrand k z) = (u:ℂ)*crossingStrand m z
  rw [Complex.exp_sub,Complex.exp_add]
  field_simp [Complex.exp_ne_zero]
  linear_combination (u:ℂ) * (Complex.exp (C z)*(ae z)+(ce z)-(be z))

theorem oriented_band_pair_at_loss {K : AnalyticKnot} (E : OneHole.Event K) :
    ∃ i ∈ E.D.sites, E.b ∈ secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
    ∃ (left right : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (h : C(ℝ,ℝ)),
      left∈Ioo E.p E.b ∧ right∈Ioo E.b E.q ∧
      IsUnknot (E.D.family left) ∧ ¬IsUnknot (E.D.family right) ∧
      (∀ s ∈ ({left,right}:Set ℝ), Topology.IsEmbedding (box s ∘ chordBand (h s)) ∧
        OrientedBandRails K E.a (E.D.cut i).1 (E.D.cut i).2 s (box s ∘ chordBand (h s)) ∧
        ∀ p : Time × Time, box s (chordBand (h s) p) ∈ E.D.family s ↔ p.2=0 ∨ p.2=1) ∧
      ∃ L : C(Time,ℂ), L 0=0 ∧ L 1=2 * Real.pi * Complex.I ∧
        ∀ z u : Time, Complex.exp (L z)*(chordBand (h left) (z,u)).2=(chordBand (h right) (z,u)).2 := by
  obtain ⟨i,site,event,box,h,zero,good⟩ := oriented_resolved_family_band E.D E.event
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have absC : Continuous (fun s => |h s|) := h.continuous.abs
  have small : ∀ᶠ s in 𝓝 E.b, |h s|<1/4 := absC.continuousAt.eventually_lt_const
    (by change |h E.b|<1/4; rw [zero,abs_zero]; norm_num)
  have lo := good.filter_mono (nhdsWithin_mono _ (show Iio E.b ⊆ {E.b}ᶜ from fun _ ht => ht.ne))
  have hi := good.filter_mono (nhdsWithin_mono _ (show Ioi E.b ⊆ {E.b}ᶜ from fun _ ht => ht.ne'))
  have lt : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds pb).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin)
  have gt : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and ((eventually_lt_nhds bq).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,dx,xx,sx⟩ := (lo.and (lt.and (small.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨y,dy,yy,sy⟩ := (hi.and (gt.and (small.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨i,site,event,x,y,box,h,xx,yy,E.before x xx,E.after y yy,?_,?_⟩
  · intro s hs
    rcases hs with eq|eq
    · subst s; exact ⟨dx.1,dx.2.2⟩
    · obtain rfl : s=y := eq
      exact ⟨dy.1,dy.2.2⟩
  · exact actual_band_full_twist sx sy (by simpa [not_lt_of_ge xx.2.le] using! dx.2.1)
      (by simpa [yy.1] using! dy.2.1)

theorem band_pair_at_loss {K : AnalyticKnot} (E : OneHole.Event K) :
    ∃ (left right : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (h : C(ℝ,ℝ)),
      left∈Ioo E.p E.b ∧ right∈Ioo E.b E.q ∧
      IsUnknot (E.D.family left) ∧ ¬IsUnknot (E.D.family right) ∧
      (∀ s ∈ ({left,right}:Set ℝ), Topology.IsEmbedding (box s ∘ chordBand (h s)) ∧
        ∀ p : Time × Time, box s (chordBand (h s) p) ∈ E.D.family s ↔ p.2=0 ∨ p.2=1) ∧
      ∃ L : C(Time,ℂ), L 0=0 ∧ L 1=2 * Real.pi * Complex.I ∧
        ∀ z u : Time, Complex.exp (L z)*(chordBand (h left) (z,u)).2=(chordBand (h right) (z,u)).2 := by
  obtain ⟨_,_,_,x,y,box,h,xx,yy,u,n,bands,twist⟩ := oriented_band_pair_at_loss E
  exact ⟨x,y,box,h,xx,yy,u,n,fun s hs => ⟨(bands s hs).1,(bands s hs).2.2⟩,twist⟩

end
end Trefoil.Tangle
