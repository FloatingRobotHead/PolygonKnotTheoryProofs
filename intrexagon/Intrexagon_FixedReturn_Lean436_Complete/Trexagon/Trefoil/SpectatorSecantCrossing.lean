import TrexagonCompat
import Trefoil.SpectatorEventOrder

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle Tangle.MarkedCrossingChart
open scoped Topology
noncomputable section
open private triple_independent from Trefoil.TangentRulingJets
open private plane_of_meeting cyclic_volume from Trefoil.SingleOrdinaryCrossing
open private finite_physicalSites from PhysicalEventApproximation

theorem ordinary_spectator_secant_crosses (K : AnalyticKnot) {a t j z : ℝ}
    (hz : z∈Ioo (0:ℝ) 1) (hit : K.curve j=edge (K.curve a) (K.curve t) z)
    (rank : binormalForm (K.curve j-K.curve a) (deriv K.curve j) (deriv K.curve t)≠0)
    {δ : ℝ} (dp : 0<δ) :
    ∃ η>0, ∀ l∈ball j η, ∀ r∈ball j η, l<j → j<r →
      ∃ q∈ball t δ, ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
        edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve q) w := by
  let A := K.curve a
  let J := K.curve j
  let D := K.curve t-A
  let F (p : Space) := A+p 2 • (K.curve (p 0)-A)+(K.curve (p 1)-J)
  let line (s : ℝ) : Space := !₂[t,s,z]
  let p := line j
  have off : J-A=z • D := by unfold J A D; rw [hit]; unfold edge; module
  have source (s : ℝ) : F (line s)=K.curve s := by
    change A+z • D+(K.curve s-J)=K.curve s
    rw [←off]; abel
  let P (k : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) k
  let V (k : Fin 3) := ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv K.curve (p k))).comp (P k)
  have dk (k : Fin 3) : HasStrictFDerivAt (fun x : Space => K.curve (x k)) (V k) p :=
    (((K.analytic (p k) trivial).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt.comp p
      (P k).hasStrictFDerivAt
  let L := (p 2 • V 0 + (P 2).smulRight D) + V 1
  have diff : HasStrictFDerivAt F L p := by
    exact (((P 2).hasStrictFDerivAt.smul ((dk 0).sub_const A)).const_add A).add ((dk 1).sub_const J)
  have nz : binormalForm D (deriv K.curve j) (deriv K.curve t)≠0 := by
    intro h
    apply rank
    change binormalForm (J-A) _ _=0
    rw [cyclic_volume,cyclic_volume,off,map_smul,←cyclic_volume,←cyclic_volume,h,smul_zero]
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    change z • (x 0 • deriv K.curve t)+x 2 • D+x 1 • deriv K.curve j=0 at h
    let g : Fin 3 → ℝ := ![x 2,x 1,z*x 0]
    have coeff := Fintype.linearIndependent_iff.mp (triple_independent nz) g (by
      rw [Fin.sum_univ_three]
      change x 2 • D + x 1 • deriv K.curve j + (z*x 0) • deriv K.curve t=0
      rw [mul_smul]; abel_nf at h ⊢; exact h)
    have zero : x 0=0 := (mul_eq_zero.mp (coeff 2)).resolve_left hz.1.ne'
    ext k; fin_cases k <;> first | exact zero | exact coeff 1 | exact coeff 0
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt F iso.toContinuousLinearMap p := diff
  let e := strict.toOpenPartialHomeomorph F
  have ep : p∈e.source := strict.mem_toOpenPartialHomeomorph_source
  have fp : e p=J := source j
  have ej : J∈e.target := fp ▸ e.map_source ep
  have inv : e.symm J=p := fp ▸ e.left_inv ep
  have cinv := e.symm.continuousAt ej
  have ct : ContinuousAt (fun x => e.symm x 0) J := (P 0).continuous.continuousAt.comp cinv
  have cw : ContinuousAt (fun x => e.symm x 2) J := (P 2).continuous.continuousAt.comp cinv
  have region : ∀ᶠ x in 𝓝 J, x∈e.target ∧ e.symm x 0∈ball t δ ∧ e.symm x 2∈Ioo (0:ℝ) 1 := by
    apply Filter.Eventually.and (e.open_target.mem_nhds ej)
    exact (ct.eventually (isOpen_ball.mem_nhds (by change e.symm J 0∈_; rw [inv]; exact mem_ball_self dp))).and
      (cw.eventually (isOpen_Ioo.mem_nhds (by change e.symm J 2∈_; rw [inv]; exact hz)))
  obtain ⟨d,hd,room⟩ := Metric.mem_nhds_iff.mp region
  have cline : Continuous line := by
    have coords : Continuous (fun s : ℝ => ![t,s,z]) := by
      apply continuous_pi
      intro k; fin_cases k <;> first | exact continuous_const | exact continuous_id
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp coords
  have cK := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨η,ηp,near⟩ := Metric.mem_nhds_iff.mp
    ((cline.continuousAt (x:=j)).eventually (p:=fun x => x∈e.source) (e.open_source.mem_nhds ep) |>.and
      (cK.continuousAt (x:=j) |>.eventually (p:=fun x => x∈ball J d) (ball_mem_nhds J hd)))
  refine ⟨η,ηp,?_⟩
  intro l hl r hr lj jr
  let S := edge (K.curve l) (K.curve r)
  have on (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : S u∈ball J d :=
    convex_ball J d (near hl).2 (near hr).2 (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel ..)
  have val {s : ℝ} (hs : s∈ball j η) : e.symm (K.curve s) 1=s := by
    rw [←source s]; exact congrArg (fun x : Space => x 1) (e.left_inv (near hs).1)
  let obs (u : ℝ) := e.symm (S u) 1
  have cs : Continuous S := by unfold S edge; fun_prop
  have cobs : ContinuousOn obs (Icc 0 1) :=
    (P 1).continuous.comp_continuousOn (e.continuousOn_symm.comp cs.continuousOn (fun u hu => (room (on u hu)).1))
  have left : obs 0=l := by simpa [obs,S,edge] using! val hl
  have right : obs 1=r := by simpa [obs,S,edge] using! val hr
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc zero_le_one cobs (show j∈Icc (obs 0) (obs 1) by
    rw [left,right]; exact ⟨lj.le,jr.le⟩)
  have interior : v∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hv.1 (fun h => lj.ne (left.symm.trans (h.symm ▸ eq))),
    lt_of_le_of_ne hv.2 (fun h => jr.ne ((h ▸ eq).symm.trans right))⟩
  let u := e.symm (S v)
  obtain ⟨target,timing,fraction⟩ := room (on v hv)
  refine ⟨u 0,timing,v,interior,u 2,fraction,?_⟩
  have eqF : F u=S v := e.right_inv target
  have mark : u 1=j := eq
  change S v=_
  rw [←eqF]
  change A+u 2 • (K.curve (u 0)-A)+(K.curve (u 1)-J)=_
  rw [mark]; unfold J A edge; module

private theorem ordinary_cut_window (K : AnalyticKnot) {a t j z : ℝ}
    (hz : z∈Ioo (0:ℝ) 1) (hit : K.curve j=edge (K.curve a) (K.curve t) z)
    (rank : binormalForm (K.curve j-K.curve a) (deriv K.curve j) (deriv K.curve t)≠0) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ η>0, ∀ l∈ball j η, ∀ r∈ball j η, l<j → j<r →
      ∃ q∈ball t d, secantEvents K a l r (t-d) (t+d)={q} ∧
        ∀ b∈ball t d, (0<spectatorSideProduct (K.curve a) (K.curve b) (K.curve j)
          (K.curve l) (K.curve r) ↔ 0<(b-t)*(b-q)) := by
  obtain ⟨h,hp,order⟩ := spectator_side_iff_time_order K hit rank
  filter_upwards [(eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with d dh dp
  obtain ⟨η,ηp,cross⟩ := ordinary_spectator_secant_crosses K hz hit rank dp
  refine ⟨min η h,lt_min ηp hp,?_⟩
  intro l hl r hr lj jr
  obtain ⟨q,hq,v,hv,w,hw,meet⟩ := cross l (ball_subset_ball (min_le_left ..) hl)
    r (ball_subset_ball (min_le_left ..) hr) lj jr
  have sub : ball t d⊆ball t h := ball_subset_ball dh.le
  have big {s : ℝ} (hs : s∈Icc (t-d) (t+d)) : s∈ball t h := by
    rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2]
  have win : q∈Icc (t-d) (t+d) := by
    have bounds := abs_lt.mp (show |q-t|<d from hq)
    constructor <;> linarith [bounds.1,bounds.2]
  have query := order l (ball_subset_ball (min_le_right ..) hl)
    r (ball_subset_ball (min_le_right ..) hr) (lj.trans jr)
  let side (b : ℝ) := spectatorSideProduct (K.curve a) (K.curve b) (K.curve j) (K.curve l) (K.curve r)
  have test (b) (hb : b∈ball t h) := query b hb q (sub hq) (plane_of_meeting hw.1.ne' meet)
  have uq : ¬0<side q := by
    simpa only [sub_self,mul_zero,lt_self_iff_false,iff_false,side] using! test q (sub hq)
  refine ⟨q,hq,?_,fun b hb => test b (sub hb)⟩
  ext s
  constructor
  · rintro ⟨bounds,v',_,w',hw',meet'⟩
    have same (b) (hb : b∈ball t h) := query b hb s (big bounds) (plane_of_meeting hw'.1.ne' meet')
    have us : ¬0<side s := by
      simpa only [sub_self,mul_zero,lt_self_iff_false,iff_false,side] using! same s (big bounds)
    have forward : ¬0<(s-t)*(s-q) := fun pos => us ((test s (big bounds)).mpr pos)
    have back : ¬0<(q-t)*(q-s) := fun pos => uq ((same q (sub hq)).mpr pos)
    exact mem_singleton_iff.mpr (by by_contra ne; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)])
  · rintro rfl
    exact ⟨win,v,hv,w,hw,meet⟩

theorem nondevelopable_spectator_crossing_times (K : AnalyticKnot) {a t : ℝ}
    (turn : t<a+1) (R : FullLineTracking K a t) (rank : rulingDet K R.endpoint a≠0) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ ε>0, ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E →
      ∃ q : ℝ → ℝ, q i=E.b ∧ ∀ j∈E.D.sites,
        let l := (E.D.cut j).1
        let r := (E.D.cut j).2
        q j∈ball t d ∧ secantEvents K E.a l r (t-d) (t+d)={q j} ∧
          ∀ b∈ball t d, (0<spectatorSideProduct (K.curve E.a) (K.curve b) (K.curve j)
            (K.curve l) (K.curve r) ↔ 0<(b-t)*(b-q j)) := by
  classical
  let S := physicalSites K a t
  have fin := finite_physicalSites K a t
  have window j (hj : j∈S) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ η>0, ∀ l∈ball j η, ∀ r∈ball j η, l<j → j<r →
      ∃ q∈ball t d, secantEvents K a l r (t-d) (t+d)={q} ∧ ∀ b∈ball t d,
        (0<spectatorSideProduct (K.curve a) (K.curve b) (K.curve j) (K.curve l) (K.curve r) ↔
        0<(b-t)*(b-q)) := by
    obtain ⟨z,hz,hit⟩ := hj.2
    obtain ⟨P⟩ := R.hit hit
    exact ordinary_cut_window K hz hit (P.ordinary_of_nondevelopable hz.1.ne' hz.2.ne rank)
  filter_upwards [fin.eventually_all.mpr window,self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with d all dp
  have short (j : ℝ) (hj : j∈S) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (i : ℝ) (E : CrossingWindow K),
      LocalizedLoss K a t i ε E →
      let l := (E.D.cut j).1
      let r := (E.D.cut j).2
      ∃ q∈ball t d, secantEvents K a l r (t-d) (t+d)={q} ∧ ∀ b∈ball t d,
        (0<spectatorSideProduct (K.curve a) (K.curve b) (K.curve j) (K.curve l) (K.curve r) ↔
        0<(b-t)*(b-q)) := by
    obtain ⟨η,ηp,localCut⟩ := all j hj
    obtain ⟨κ,κp,cut⟩ := localized_cut_parameters_near K turn ηp
    have near : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε<κ := (eventually_lt_nhds κp).filter_mono nhdsWithin_le_nhds
    apply near.mono
    intro ε εκ
    have every (i : ℝ) (E : CrossingWindow K) (loc : LocalizedLoss K a t i ε E) :=
      let site := (loc.sites j).mpr hj
      let l := (E.D.cut j).1
      let r := (E.D.cut j).2
      have ord := E.D.order j site
      have applyCut : ∀ {L R : ℝ} (D : ResolvedSweep K E.a L R), L≤t →
          (∀ k, D.room k⊆ball (K.curve k) κ) → ∀ k∈D.sites,
          ∀ x∈Icc (D.cut k).1 (D.cut k).2, dist x k<η := loc.anchor.symm ▸ cut
      have small := applyCut E.D loc.bracket.2.1.le
        (fun k => (loc.support k).trans (ball_subset_ball εκ.le)) j site
      have lr := ord.2.1.trans ord.2.2.1
      localCut l (small l (left_mem_Icc.mpr lr.le)) r (small r (right_mem_Icc.mpr lr.le)) ord.2.1 ord.2.2.1
    exact every
  obtain ⟨ε,⟨good,ed⟩,ep⟩ := (((fin.eventually_all.mpr short).and
    ((eventually_lt_nhds dp).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨ε,ep,?_⟩
  intro i E loc
  have get (j : ℝ) (hj : j∈E.D.sites) := good j ((loc.sites j).mp hj) i E loc
  let q (j : ℝ) := if hj : j∈E.D.sites then (get j hj).choose else t
  have result (j : ℝ) (hj : j∈E.D.sites) := (get j hj).choose_spec
  have within {b : ℝ} (hb : b∈Icc E.L E.R) : b∈Icc (t-d) (t+d) := by
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2,hb.1,hb.2]
  have active := loc.active.2
  have seen : E.b∈secantEvents K a (E.D.cut i).1 (E.D.cut i).2 (t-d) (t+d) := by
    rw [←loc.anchor]; exact ⟨within active.1,active.2⟩
  rw [(result i loc.active.1).2.1] at seen
  refine ⟨q,by simpa [q,loc.active.1] using! (mem_singleton_iff.mp seen).symm,?_⟩
  intro j hj
  simpa only [q,dif_pos hj,loc.anchor] using! result j hj

theorem nondevelopable_marked_cut_of_crossing_order (K : AnalyticKnot)
    (knotted : ¬IsUnknot (range K.curve)) {a t : ℝ} (turn : t<a+1)
    (R : FullLineTracking K a t) (rank : rulingDet K R.endpoint a≠0) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∃ ε>0,
      ∀ (i : ℝ) (E : CrossingWindow K), LocalizedLoss K a t i ε E → Slide.SourceFan K E.a E.b →
      ∃ (C : MarkedCrossingChart E) (q : ℝ → ℝ), q i=E.b ∧
        (∀ j∈E.D.sites, secantEvents K E.a (E.D.cut j).1 (E.D.cut j).2 (t-d) (t+d)={q j}) ∧
        ((∀ j∈E.D.sites.erase C.i, 0<(E.b-t)*(E.b-q j)) →
          ConnectorClearance C E.b → ∀ᶠ s in 𝓝 E.b, ConnectorClearance C s →
          MarkedPrivateRealization C s ρ) := by
  filter_upwards [nondevelopable_spectator_crossing_times K turn R rank] with d times
  obtain ⟨η,ηp,roots⟩ := times
  filter_upwards [nondevelopable_marked_cut_of_side_products K knotted turn R rank] with ρ cuts
  obtain ⟨κ,κp,cut⟩ := cuts
  refine ⟨min η κ,lt_min ηp κp,?_⟩
  intro i E loc fan
  obtain ⟨q,active,spec⟩ := roots i E (loc.mono (min_le_left ..))
  obtain ⟨C,realize⟩ := cut i E (loc.mono (min_le_right ..)) fan
  have close := (spec i loc.active.1).1
  rw [active] at close
  refine ⟨C,q,active,fun j hj => (spec j hj).2.1,fun order => realize ?_⟩
  intro j hj
  exact ((spec j (Finset.mem_of_mem_erase hj)).2.2 E.b close).mpr (order j hj)

end
end Trefoil.OneHole.Extraction
