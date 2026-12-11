import TrexagonCompat
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

namespace Trefoil.DirectSectors
open Set Filter
open scoped Topology
noncomputable section

private theorem dense_compl_finite {T : Set ℝ} (hT : T.Finite) : Dense Tᶜ := by
  induction T, hT using Set.Finite.induction_on with
  | empty => simp
  | @insert i S _ _ ih =>
    rw [Set.insert_eq, Set.compl_union]
    exact (dense_compl_singleton i).inter_of_isOpen_left ih isOpen_compl_singleton

theorem outer_closed {a c : ℝ} {f g : ℝ → ℝ} (hac : a < c)
    (hf : Continuous f) (hg : Continuous g)
    (finite : {s ∈ Ioo a c | f s = 0 ∨ g s = 0}.Finite)
    (mixed : ∀ s ∈ Ioo a c, ¬(f s < 0 ∧ 0 < g s ∨ 0 < f s ∧ g s < 0))
    (positive : ∀ s ∈ Ioo a c, ¬(0 < f s ∧ 0 < g s)) :
    ∀ s ∈ Icc a c, f s ≤ 0 ∧ g s ≤ 0 := by
  let T := {s ∈ Ioo a c | f s = 0 ∨ g s = 0}
  let C := {s : ℝ | f s ≤ 0} ∩ {s : ℝ | g s ≤ 0}
  have hC : IsClosed C := (isClosed_le hf continuous_const).inter (isClosed_le hg continuous_const)
  have sub : Ioo a c ∩ Tᶜ ⊆ C := by
    rintro s ⟨hs, hn⟩
    have nzf : f s ≠ 0 := fun e => hn ⟨hs, Or.inl e⟩
    have nzg : g s ≠ 0 := fun e => hn ⟨hs, Or.inr e⟩
    rcases lt_or_gt_of_ne nzf with lf|pf <;> rcases lt_or_gt_of_ne nzg with lg|pg
    · exact ⟨lf.le, lg.le⟩
    · exact False.elim (mixed s hs (Or.inl ⟨lf,pg⟩))
    · exact False.elim (mixed s hs (Or.inr ⟨pf,lg⟩))
    · exact False.elim (positive s hs ⟨pf,pg⟩)
  have interiorSub : Ioo a c ⊆ C :=
    ((dense_compl_finite finite).open_subset_closure_inter isOpen_Ioo).trans (hC.closure_subset_iff.mpr sub)
  rw [← closure_Ioo hac.ne]
  exact hC.closure_subset_iff.mpr interiorSub

theorem outer_axis_impossible {a d b c s v w : ℝ} {Y Z : ℝ → ℝ}
    (hs : s ∈ Ioo a d) (hbc : b < c)
    (dy : HasDerivAt Y v s) (dz : HasDerivAt Z w s) (hv : v ≠ 0)
    (sector :
      (∀ u ∈ Ioo a d, Z u-b*Y u ≤ 0 ∧ Z u-c*Y u ≤ 0) ∨
      (∀ u ∈ Ioo a d, 0 ≤ Z u-b*Y u ∧ 0 ≤ Z u-c*Y u)) :
    ¬(Y s = 0 ∧ Z s = 0) := by
  rintro ⟨y0,z0⟩
  have extremum (i : ℝ) (bound :
      (∀ u ∈ Ioo a d, Z u-i*Y u ≤ 0) ∨ (∀ u ∈ Ioo a d, 0 ≤ Z u-i*Y u)) :
      w - i*v = 0 := by
    let f (u : ℝ) := Z u-i*Y u
    have at0 : f s = 0 := by simp [f,y0,z0]
    have df : HasDerivAt f (w-i*v) s := dz.sub (dy.const_mul i)
    rcases bound with max|min
    · have ex : IsLocalMax f s := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        simpa only [at0] using! (show f u ≤ 0 from max u hu)
      exact ex.hasDerivAt_eq_zero df
    · have ex : IsLocalMin f s := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
        simpa only [at0] using! (show 0 ≤ f u from min u hu)
      exact ex.hasDerivAt_eq_zero df
  have eb := extremum b (sector.imp (fun h u hu => (h u hu).1) (fun h u hu => (h u hu).1))
  have ec := extremum c (sector.imp (fun h u hu => (h u hu).2) (fun h u hu => (h u hu).2))
  apply hv
  exact (mul_eq_zero.mp (show (c-b)*v = 0 by nlinarith only [eb,ec])).resolve_left (sub_ne_zero.mpr hbc.ne')

theorem middle_axis_slope {a d s b c x v : ℝ} {Y Z : ℝ → ℝ}
    (hs : s ∈ Ioo a d) (y0 : Y s = 0) (z0 : Z s = 0)
    (dy : HasDerivAt Y v s) (dz : HasDerivAt Z (x*v) s) (hv : v ≠ 0)
    (wedge : ∀ u ∈ Ioo a d, 0 < Y u → b*Y u ≤ Z u ∧ Z u ≤ c*Y u) :
    x ∈ Icc b c := by
  let p (r : ℝ) := s+v*r
  have dp : HasDerivAt p v 0 := by
    simpa [p] using! ((hasDerivAt_id (0:ℝ)).const_mul v).const_add s
  have dyp : HasDerivAt (Y ∘ p) (v*v) 0 := (show HasDerivAt Y v (p 0) by simpa [p] using! dy).comp 0 dp
  have dzp : HasDerivAt (Z ∘ p) ((x*v)*v) 0 := (show HasDerivAt Z (x*v) (p 0) by simpa [p] using! dz).comp 0 dp
  have limY : Tendsto (fun r : ℝ => r⁻¹*Y (p r)) (𝓝[>] 0) (𝓝 (v*v)) := by
    simpa [p, Function.comp_def, y0] using! dyp.tendsto_slope_zero_right
  have limZ : Tendsto (fun r : ℝ => r⁻¹*Z (p r)) (𝓝[>] 0) (𝓝 ((x*v)*v)) := by
    simpa [p, Function.comp_def, z0] using! dzp.tendsto_slope_zero_right
  have vv : 0 < v*v := mul_self_pos.mpr hv
  have inside : ∀ᶠ r in 𝓝[>] (0:ℝ), p r ∈ Ioo a d :=
    (dp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_Ioo.mem_nhds (by simpa [p] using! hs))
  have eventual : ∀ᶠ r in 𝓝[>] (0:ℝ),
      b*(r⁻¹*Y (p r)) ≤ r⁻¹*Z (p r) ∧ r⁻¹*Z (p r) ≤ c*(r⁻¹*Y (p r)) := by
    filter_upwards [self_mem_nhdsWithin, inside, limY.eventually ((isOpen_Ioi (a := (0:ℝ))).mem_nhds vv)] with r hr hin hY
    have rp : 0 < r := hr
    have yp : 0 < Y (p r) := pos_of_mul_pos_right hY (inv_pos.mpr rp).le
    obtain ⟨lo,hi⟩ := wedge _ hin yp
    constructor
    · simpa only [mul_left_comm b] using! mul_le_mul_of_nonneg_left lo (inv_pos.mpr rp).le
    · simpa only [mul_left_comm c] using! mul_le_mul_of_nonneg_left hi (inv_pos.mpr rp).le
  have lo := le_of_tendsto_of_tendsto (tendsto_const_nhds.mul limY) limZ (eventual.mono (fun _ h => h.1))
  have hi := le_of_tendsto_of_tendsto limZ (tendsto_const_nhds.mul limY) (eventual.mono (fun _ h => h.2))
  exact ⟨(mul_le_mul_iff_of_pos_right vv).mp (by simpa [mul_assoc] using! lo),
         (mul_le_mul_iff_of_pos_right vv).mp (by simpa [mul_assoc] using! hi)⟩

theorem middle_full_sector {a d b c : ℝ} {Y Z : ℝ → ℝ}
    (cy : Continuous Y) (cz : Continuous Z)
    (seed : ∃ s ∈ Ioo a d, 0 < Y s)
    (noAxis : ∀ s ∈ Ioo a d, ¬(Y s=0 ∧ Z s=0))
    (wedge : ∀ s ∈ Ioo a d, 0 < Y s → b*Y s ≤ Z s ∧ Z s ≤ c*Y s) :
    ∀ s ∈ Ioo a d, 0 < Y s ∧ b*Y s ≤ Z s ∧ Z s ≤ c*Y s := by
  let W := {s : ℝ | 0 ≤ Y s} ∩ ({s : ℝ | b*Y s ≤ Z s} ∩ {s : ℝ | Z s ≤ c*Y s})
  let N := {s : ℝ | Y s ≤ 0}
  have wc : IsClosed W := (isClosed_le continuous_const cy).inter
    ((isClosed_le (continuous_const.mul cy) cz).inter (isClosed_le cz (continuous_const.mul cy)))
  have nc : IsClosed N := isClosed_le cy continuous_const
  have cover : Ioo a d ⊆ W ∪ N := by
    intro s hs
    by_cases yp : 0 < Y s
    · exact Or.inl ⟨yp.le,wedge _ hs yp⟩
    · exact Or.inr (le_of_not_gt yp)
  have separate : Ioo a d ∩ (W ∩ N) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro s ⟨hs,⟨yn,lo,hi⟩,ny⟩
    have y0 : Y s=0 := le_antisymm ny yn
    apply noAxis _ hs ⟨y0,?_⟩
    exact le_antisymm (by simpa [y0] using! hi) (by simpa [y0] using! lo)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ioo W N wc nc cover separate with all|all
  · intro s hs
    obtain ⟨yn,lo,hi⟩ := all hs
    have yp : 0 < Y s := by
      apply lt_of_le_of_ne yn
      intro e
      have y0 := e.symm
      exact noAxis _ hs ⟨y0,le_antisymm (by simpa [y0] using! hi) (by simpa [y0] using! lo)⟩
    exact ⟨yp,lo,hi⟩
  · obtain ⟨s,hs,yp⟩ := seed
    exact False.elim ((not_lt_of_ge (all hs)) yp)

theorem slope_between_of_opposite {y z b c : ℝ} (bc : b < c)
    (mixed : z-b*y < 0 ∧ 0 < z-c*y ∨ 0 < z-b*y ∧ z-c*y < 0) :
    y ≠ 0 ∧ b < z/y ∧ z/y < c := by
  rcases mixed with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · have yp : y < 0 := by
      by_contra! bad
      linarith [mul_le_mul_of_nonneg_right bc.le bad]
    exact ⟨yp.ne,(lt_div_iff_of_neg yp).mpr (by linarith),
      (div_lt_iff_of_neg yp).mpr (by linarith)⟩
  · have yp : 0 < y := by
      by_contra! bad
      linarith [mul_le_mul_of_nonpos_right bc.le bad]
    exact ⟨yp.ne',(lt_div_iff₀ yp).mpr (by linarith),
      (div_lt_iff₀ yp).mpr (by linarith)⟩

theorem middle_seed {Y : ℝ → ℝ} {a d v : ℝ} (ad : a < d) (y0 : Y a=0)
    (dy : HasDerivAt Y v a) (vp : 0 < v) : ∃ s ∈ Ioo a d, 0 < Y s := by
  have lim : Tendsto (fun r : ℝ => r⁻¹*Y (a+r)) (𝓝[>] 0) (𝓝 v) := by
    simpa [y0] using! dy.tendsto_slope_zero_right
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), r < d-a :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds (sub_pos.mpr ad))
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r := self_mem_nhdsWithin
  obtain ⟨r,hr,hsmall,hp⟩ := (pos.and (small.and
    (lim.eventually ((isOpen_Ioi (a := (0:ℝ))).mem_nhds vp)))).exists
  have rp : 0 < r := hr
  exact ⟨a+r,⟨by linarith,by linarith⟩,pos_of_mul_pos_right hp (inv_pos.mpr rp).le⟩

theorem no_middle_colored_station {X : ℝ → ℝ} {color : ℝ → Bool} {S : Set ℝ}
    {C B s : ℝ} (cs : C < s) (sb : s < B) (hC : C ∈ S) (hB : B ∈ S) (hs : s ∈ S)
    (between : X s ∈ Icc (X B) (X C)) (inj : InjOn X S)
    (order : ∀ i ∈ S, ∀ j ∈ S, color i=color j → X i<X j → i<j) : False := by
  have bs : X B < X s := lt_of_le_of_ne between.1 (fun eq => sb.ne' (inj hB hs eq))
  have sc : X s < X C := lt_of_le_of_ne between.2 (fun eq => cs.ne' (inj hs hC eq))
  by_cases p : color B = color s
  · exact sb.asymm (order _ hB _ hs p bs)
  by_cases q : color s = color C
  · exact cs.asymm (order _ hs _ hC q sc)
  have same : color B = color C := by
    cases e₁ : color B <;> cases e₂ : color s <;> cases e₃ : color C <;> simp_all
  exact (cs.trans sb).asymm (order _ hB _ hC same (bs.trans sc))

def physicalParameters (X Y Z : ℝ → ℝ) (a d : ℝ) :=
  {s ∈ Ioo a d | Y s = 0 ∧ Z s = 0 ∧ X s ∈ Ioo 0 1}

structure SectorConclusion (X Y Z : ℝ → ℝ) (a C B d : ℝ) : Prop where
  early : ∀ s ∈ Icc a C, Z s-X B*Y s ≤ 0 ∧ Z s-X C*Y s ≤ 0
  late : ∀ s ∈ Icc B d, 0 ≤ Z s-X B*Y s ∧ 0 ≤ Z s-X C*Y s
  middle : ∀ s ∈ Ioo C B, 0 < Y s ∧ X B*Y s ≤ Z s ∧ Z s ≤ X C*Y s
  axis : ∀ s ∈ Icc a d, (Y s=0 ∧ Z s=0) ↔ s=a ∨ s=C ∨ s=B ∨ s=d

theorem finite_bounding_planes {Y Z : ℝ → ℝ} {a d B C b c v w : ℝ}
    (ay : AnalyticOnNhd ℝ Y univ) (az : AnalyticOnNhd ℝ Z univ) (bc : b < c)
    (vc : v≠0) (vb : w≠0)
    (dyc : HasDerivAt Y v C) (dzc : HasDerivAt Z (c*v) C)
    (dyb : HasDerivAt Y w B) (dzb : HasDerivAt Z (b*w) B) :
    {s∈Icc a d | Z s-b*Y s=0 ∨ Z s-c*Y s=0}.Finite := by
  have one (i j t speed : ℝ) (ne : j≠i) (nz : speed≠0)
      (dy : HasDerivAt Y speed t) (dz : HasDerivAt Z (j*speed) t) :
      {s∈Icc a d | Z s-i*Y s=0}.Finite := by
    let f := fun s => Z s-i*Y s
    have af : AnalyticOnNhd ℝ f univ := fun s hs => (az s hs).sub (analyticAt_const.mul (ay s hs))
    have df : HasDerivAt f (j*speed-i*speed) t := dz.sub (dy.const_mul i)
    by_contra many
    have infi : {s∈Icc a d | f s=0}.Infinite := many
    obtain ⟨z, _, hz⟩ := infi.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ hs => hs.1)
    have frequentlyZero : ∃ᶠ s in 𝓝[≠] z, f s=0 :=
      (frequently_mem_iff_neBot.mpr hz).mono (fun _ hs => hs.2)
    have ident := af.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ z) frequentlyZero
    have zero : f = fun _ => 0 := funext (fun s => ident (mem_univ s))
    have van : j*speed-i*speed=0 := by simpa [zero] using! df.deriv.symm
    apply (mul_ne_zero (sub_ne_zero.mpr ne) nz)
    rwa [sub_mul]
  exact ((one b c C v bc.ne' vc dyc dzc).union (one c b B w bc.ne vb dyb dzb)).subset
    (fun _ ⟨h,e⟩ => e.imp (fun f => ⟨h,f⟩) (fun g => ⟨h,g⟩))

theorem sectors_of_sampling_exclusions
    {X Y Z : ℝ → ℝ} {color : ℝ → Bool} {a C B d : ℝ}
    (aC : a<C) (CB : C<B) (Bd : B<d)
    (b0 : 0<X B) (bc : X B<X C) (c1 : X C<1)
    (ay : AnalyticOnNhd ℝ Y univ) (az : AnalyticOnNhd ℝ Z univ)
    (marked : ∀ s, s=a ∨ s=C ∨ s=B ∨ s=d → Y s=0 ∧ Z s=0)
    (tangent : ∀ s ∈ Ioo a d, Y s=0 → Z s=0 →
      ∃ v : ℝ, v≠0 ∧ HasDerivAt Y v s ∧ HasDerivAt Z (X s*v) s)
    (initial : ∃ v : ℝ, 0<v ∧ HasDerivAt Y v C)
    (inj : InjOn X (physicalParameters X Y Z a d))
    (order : ∀ i ∈ physicalParameters X Y Z a d, ∀ j ∈ physicalParameters X Y Z a d,
      color i=color j → X i<X j → i<j)
    (outerSlope : ∀ s, s∈Ioo a C ∨ s∈Ioo B d → Y s≠0 → ¬(X B<Z s/Y s ∧ Z s/Y s<X C))
    (earlyTop : ∀ s ∈ Ioo a C, ¬(0<Z s-X B*Y s ∧ 0<Z s-X C*Y s))
    (lateBottom : ∀ s ∈ Ioo B d, ¬(Z s-X B*Y s<0 ∧ Z s-X C*Y s<0))
    (middleSlope : ∀ s ∈ Ioo C B, 0<Y s → X B ≤ Z s/Y s ∧ Z s/Y s ≤ X C) :
    SectorConclusion X Y Z a C B d := by
  have cy : Continuous Y := continuous_iff_continuousAt.mpr (fun s => (ay s trivial).continuousAt)
  have cz : Continuous Z := continuous_iff_continuousAt.mpr (fun s => (az s trivial).continuousAt)
  obtain ⟨yc,zc⟩ := marked C (Or.inr (Or.inl rfl))
  obtain ⟨yb,zb⟩ := marked B (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨v,vc,dyc,dzc⟩ := tangent C ⟨aC,CB.trans Bd⟩ yc zc
  obtain ⟨w,vb,dyb,dzb⟩ := tangent B ⟨aC.trans CB,Bd⟩ yb zb
  have finite := finite_bounding_planes (a:=a) (d:=d) ay az bc vc vb dyc dzc dyb dzb
  let f := fun s => Z s-X B*Y s
  let g := fun s => Z s-X C*Y s
  have cf : Continuous f := cz.sub (continuous_const.mul cy)
  have cg : Continuous g := cz.sub (continuous_const.mul cy)
  have nm (s : ℝ) (hs : s∈Ioo a C ∨ s∈Ioo B d) :
      ¬(f s<0 ∧ 0<g s ∨ 0<f s ∧ g s<0) := by
    intro mixed
    obtain ⟨nz,between⟩ := slope_between_of_opposite bc mixed
    exact outerSlope _ hs nz between
  have early : ∀ s ∈ Icc a C, f s≤0 ∧ g s≤0 :=
    outer_closed aC cf cg (finite.subset (fun s ⟨h,e⟩ => ⟨⟨h.1.le,(h.2.trans (CB.trans Bd)).le⟩,e⟩))
      (fun s hs => nm s (Or.inl hs)) earlyTop
  have lateNeg : ∀ s ∈ Icc B d, -f s≤0 ∧ -g s≤0 := by
    apply outer_closed Bd cf.neg cg.neg
    · apply finite.subset
      rintro s ⟨h,e⟩
      exact ⟨⟨((aC.trans CB).trans h.1).le,h.2.le⟩,by change -f s=0 ∨ -g s=0 at e; simpa only [neg_eq_zero] using! e⟩
    · intro s hs opp
      apply nm s (Or.inr hs)
      rcases opp with ⟨u,v⟩|⟨u,v⟩
      · exact Or.inr ⟨neg_lt_zero.mp u,neg_pos.mp v⟩
      · exact Or.inl ⟨neg_pos.mp u,neg_lt_zero.mp v⟩
    · intro s hs pair
      exact lateBottom _ hs ⟨neg_pos.mp pair.1,neg_pos.mp pair.2⟩
  have late (s : ℝ) (hs : s ∈ Icc B d) : 0≤f s ∧ 0≤g s := by
    simpa using! lateNeg s hs
  have wedge (s : ℝ) (hs : s ∈ Ioo C B) (yp : 0<Y s) :=
    And.intro ((le_div_iff₀ yp).mp (middleSlope s hs yp).1)
      ((div_le_iff₀ yp).mp (middleSlope s hs yp).2)
  have axisless : ∀ s ∈ Ioo C B, ¬(Y s=0 ∧ Z s=0) := by
    rintro s hs ⟨hy,hz⟩
    have ad : s∈Ioo a d := ⟨aC.trans hs.1,hs.2.trans Bd⟩
    obtain ⟨v,hv,dy,dz⟩ := tangent s ad hy hz
    have between := middle_axis_slope hs hy hz dy dz hv wedge
    have cmark := marked C (Or.inr (Or.inl rfl))
    have bmark := marked B (Or.inr (Or.inr (Or.inl rfl)))
    apply no_middle_colored_station (X:=X) (color:=color) hs.1 hs.2 _ _ _ between inj order
    · exact ⟨⟨aC,CB.trans Bd⟩,cmark.1,cmark.2,b0.trans bc,c1⟩
    · exact ⟨⟨aC.trans CB,Bd⟩,bmark.1,bmark.2,b0,bc.trans c1⟩
    · exact ⟨ad,hy,hz,b0.trans_le between.1,between.2.trans_lt c1⟩
  obtain ⟨v,vp,dy⟩ := initial
  have seed := middle_seed CB (marked C (Or.inr (Or.inl rfl))).1 dy vp
  refine ⟨early,late,middle_full_sector cy cz seed axisless wedge,?_⟩
  intro s hs
  refine ⟨fun hit => ?_,marked s⟩
  rcases eq_or_lt_of_le hs.1 with e|as
  · exact Or.inl e.symm
  rcases eq_or_lt_of_le hs.2 with e|sd
  · exact Or.inr (Or.inr (Or.inr e))
  obtain ⟨v,hv,dy,dz⟩ := tangent s ⟨as,sd⟩ hit.1 hit.2
  rcases lt_trichotomy s C with h|e|h
  · exact False.elim ((outer_axis_impossible ⟨as,h⟩ bc dy dz hv (Or.inl
      (fun u hu => early u (Ioo_subset_Icc_self hu)))) hit)
  · exact Or.inr (Or.inl e)
  rcases lt_trichotomy s B with h'|e|h'
  · exact False.elim (axisless _ ⟨h,h'⟩ hit)
  · exact Or.inr (Or.inr (Or.inl e))
  · exact False.elim ((outer_axis_impossible ⟨h',sd⟩ bc dy dz hv (Or.inr
      (fun u hu => late u (Ioo_subset_Icc_self hu)))) hit)

end
end Trefoil.DirectSectors
