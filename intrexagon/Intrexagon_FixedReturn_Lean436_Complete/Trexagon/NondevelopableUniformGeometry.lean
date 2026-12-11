import TrexagonCompat
import NondevelopableBoxIntervals
import NondevelopableChordSections
import NondevelopableExteriorIncidence
import NondevelopablePhysicalCollar
import NondevelopableFiniteGluing
import NondevelopableExteriorTransport

namespace Trefoil.Nondevelopable
open Set Filter Metric GraphMetric CylinderGluing IntervalPartition OneHole.Extraction
open scoped Topology NNReal
open private finite_physicalSites from PhysicalEventApproximation
open private coord_axes from RulingWallFrame
open private affine_mem from NondevelopableWallMetric
noncomputable section

private theorem gap_separated {n : ℕ} {a b : ℝ} (left right : Fin n → ℝ)
    (width : ∀ j, left j<right j) (ordered : ∀ i j, i<j → right i<left j)
    (i : Fin (n+1)) (j : Fin n) :
    gapEnd b left i≤left j ∨ right j≤gapStart a right i := by
  by_cases ji : j.val < i.val
  · have ip : 0 < i.val := by omega
    let k : Fin n := ⟨i.val-1,by omega⟩
    have jk : j≤k := by change j.val ≤ i.val-1; omega
    right
    simp only [gapStart,dif_pos ip]
    change right j≤right k
    rcases lt_or_eq_of_le jk with lt|same
    · exact ((ordered j k lt).trans (width k)).le
    · exact same ▸ le_rfl
  · have ii : i.val < n := by omega
    let k : Fin n := ⟨i.val,ii⟩
    have kj : k≤j := by change i.val ≤ j.val; omega
    left
    simp only [gapEnd,dif_pos ii]
    change left k≤left j
    rcases lt_or_eq_of_le kj with lt|same
    · exact ((width k).trans (ordered k j lt)).le
    · exact same ▸ le_rfl

namespace WallData
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

structure OrderedSites where
  n : ℕ
  m : ℕ
  source : Fin n ≃ Site (K:=K) (a:=a) (d:=d)
  returned : Fin m ≃ Site (K:=K) (a:=a) (d:=d)
  source_order : StrictMono (fun i => (source i).val)
  return_order : StrictMono (fun i => F.x (returned i).val)

theorem ordered_sites : Nonempty F.OrderedSites := by
  classical
  let S := Site (K:=K) (a:=a) (d:=d)
  letI : Finite S := finite_physicalSites K a d
  letI : Fintype S := Fintype.ofFinite S
  let n := Fintype.card S
  let source : Fin n ≃o S := Fintype.orderIsoFinOfCardEq S rfl
  have source_order : StrictMono (fun i => (source i).val) := source.strictMono
  obtain ⟨m,sites,ranges,ordered⟩ := F.enumerate_sites
  let returned (i : Fin m) : S := ⟨sites i,by rw [←ranges]; exact mem_range_self i⟩
  have injective : Function.Injective returned := by
    intro i j same
    exact ordered.injective (congrArg (fun x : S => F.x x.val) same)
  have surjective : Function.Surjective returned := by
    intro j
    have member : j.val∈range sites := by rw [ranges]; exact j.property
    obtain ⟨i,hi⟩ := member
    exact ⟨i,Subtype.ext hi⟩
  exact ⟨⟨n,m,source.toEquiv,Equiv.ofBijective returned ⟨injective,surjective⟩,
    source_order,ordered⟩⟩

end WallData

namespace WallData.SimultaneousBoxes
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

noncomputable def sourceLeft (i : Fin E.n) : ℝ := (B.data (E.source i)).model.source 0
noncomputable def sourceRight (i : Fin E.n) : ℝ := (B.data (E.source i)).model.source 1
noncomputable def returnLeft (i : Fin E.m) : ℝ := F.x (E.returned i).val-(B.data (E.returned i)).radius
noncomputable def returnRight (i : Fin E.m) : ℝ := F.x (E.returned i).val+(B.data (E.returned i)).radius

noncomputable def sourceIntervals (h : ℝ) (i : Fin (E.n+1)) : ℝ×ℝ :=
  (gapStart a (B.sourceRight E) i,gapEnd (d+h) (B.sourceLeft E) i)

noncomputable def returnIntervals (i : Fin (E.m+1)) : ℝ×ℝ :=
  (gapStart 0 (B.returnRight E) i,gapEnd 1 (B.returnLeft E) i)

abbrev ExteriorIndex := Fin (E.n+1) ⊕ Fin (E.m+1)

noncomputable def baseExterior (i : ExteriorIndex E) (s : Time) : Space :=
  F.exteriorPiece (B.sourceIntervals E 0) (B.returnIntervals E) i s

noncomputable def resolution (bits : WallData.Site (K:=K) (a:=a) (d:=d) → Bool) : Set Space :=
  assembledTrace (B.baseExterior E) (fun j => (B.data j).model.box)
    (fun _ => 0) (fun _ => 1)
    (fun j => elbow ((B.data j).model.first 0) 0 ((B.data j).model.first 1))
    (fun j => elbow 0 (turnMark (bits j)) 0)

theorem source_holes (ab : a<d) :
    (∀ i, a<B.sourceLeft E i) ∧
    (∀ i, B.sourceLeft E i<B.sourceRight E i) ∧
    (∀ i, B.sourceRight E i<d) ∧
    (∀ i j, i<j → B.sourceRight E i<B.sourceLeft E j) := by
  refine ⟨fun i => (B.source_interval_bounds (E.source i)).1,
    fun i => (B.source_interval_bounds (E.source i)).2.1,
    fun i => (B.source_interval_bounds (E.source i)).2.2,?_⟩
  intro i j order
  exact B.source_intervals_ordered (E.source_order order)

theorem return_holes :
    (∀ i, 0<B.returnLeft E i) ∧
    (∀ i, B.returnLeft E i<B.returnRight E i) ∧
    (∀ i, B.returnRight E i<1) ∧
    (∀ i j, i<j → B.returnRight E i<B.returnLeft E j) := by
  refine ⟨fun i => (B.return_interval_bounds (E.returned i)).1,
    fun i => (B.return_interval_bounds (E.returned i)).2.1,
    fun i => (B.return_interval_bounds (E.returned i)).2.2,?_⟩
  intro i j order
  exact B.return_intervals_ordered (E.return_order order)

theorem source_interval_properties (ab : a<d) :
    (∀ i, (B.sourceIntervals E 0 i).1<(B.sourceIntervals E 0 i).2) ∧
    (∀ i, a≤(B.sourceIntervals E 0 i).1 ∧ (B.sourceIntervals E 0 i).2≤d) ∧
    Pairwise (fun i j => Disjoint
      (Icc (B.sourceIntervals E 0 i).1 (B.sourceIntervals E 0 i).2)
      (Icc (B.sourceIntervals E 0 j).1 (B.sourceIntervals E 0 j).2)) := by
  obtain ⟨lo,width,hi,ordered⟩ := B.source_holes E ab
  have bounds := gap_bounds (B.sourceLeft E) (B.sourceRight E) ab lo width hi ordered
  refine ⟨fun i => ?_,fun i => ?_,?_⟩
  · simpa [sourceIntervals] using! (bounds i).2.1
  · simpa [sourceIntervals] using! And.intro (bounds i).1 (bounds i).2.2
  · simpa [sourceIntervals] using!
      gap_intervals_disjoint (a:=a) (b:=d) (B.sourceLeft E) (B.sourceRight E) width ordered

theorem return_interval_properties :
    (∀ i, (B.returnIntervals E i).1<(B.returnIntervals E i).2) ∧
    (∀ i, 0≤(B.returnIntervals E i).1 ∧ (B.returnIntervals E i).2≤1) ∧
    Pairwise (fun i j => Disjoint
      (Icc (B.returnIntervals E i).1 (B.returnIntervals E i).2)
      (Icc (B.returnIntervals E j).1 (B.returnIntervals E j).2)) := by
  obtain ⟨lo,width,hi,ordered⟩ := B.return_holes E
  have bounds := gap_bounds (B.returnLeft E) (B.returnRight E) zero_lt_one lo width hi ordered
  exact ⟨fun i => (bounds i).2.1,fun i => ⟨(bounds i).1,(bounds i).2.2⟩,
    gap_intervals_disjoint (a:=0) (b:=1) (B.returnLeft E) (B.returnRight E) width ordered⟩

theorem baseExterior_edgeMetric (ab : a<d) : EdgeMetric (B.baseExterior E) := by
  obtain ⟨so,si,sa⟩ := B.source_interval_properties E ab
  obtain ⟨ro,ri,ra⟩ := B.return_interval_properties E
  exact F.exterior_edgeMetric (B.sourceIntervals E 0) (B.returnIntervals E) so si sa ro ri ra

theorem source_intervals_remove_sites : ∀ i,
    Disjoint (Icc (B.sourceIntervals E 0 i).1 (B.sourceIntervals E 0 i).2)
      (physicalSites K a d) := by
  intro i
  apply disjoint_left.mpr
  intro s parameter hit
  let j : WallData.Site (K:=K) (a:=a) (d:=d) := ⟨s,hit⟩
  let k := E.source.symm j
  have center : s∈Ioo (B.sourceLeft E k) (B.sourceRight E k) := by
    change s∈Ioo ((B.data (E.source k)).model.source 0) ((B.data (E.source k)).model.source 1)
    rw [show E.source k=j from E.source.apply_symm_apply j]
    exact ⟨(B.exhaustive j).2.1,(B.exhaustive j).2.2.1⟩
  have holes := B.source_holes E (hit.1.1.trans hit.1.2)
  exact gap_misses_hole (B.sourceLeft E) (B.sourceRight E) holes.2.1 holes.2.2.2
    i k (by simpa [sourceIntervals] using! parameter) center

theorem source_witness (short : U<L+1)
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) {s : ℝ} (hs : s∈Icc L U)
    (inside : K.curve s∈F.solidBox (B.data j)) :
    ∃ v : Time, (B.data j).model.source v=s := by
  have trace : K.curve s∈(K.curve '' Icc L U)∩F.solidBox (B.data j) :=
    ⟨mem_image_of_mem _ hs,inside⟩
  unfold WallData.solidBox at trace
  rw [(B.exhaustive j).2.2.2.2.2.2] at trace
  obtain ⟨v,eq⟩ := trace
  refine ⟨v,source_injective_on_short_interval K short
    (Ioo_subset_Icc_self ((B.exhaustive j).2.2.2.1 v)) hs ?_⟩
  exact ((B.data j).model.source_eq v).symm.trans eq

theorem source_parameter_of_solid (short : U<L+1)
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) {s : ℝ} (hs : s∈Icc L U)
    (inside : K.curve s∈F.solidBox (B.data j)) :
    s∈Icc ((B.data j).model.source 0) ((B.data j).model.source 1) := by
  obtain ⟨v,rfl⟩ := B.source_witness short j hs inside
  rw [←(B.exhaustive j).2.2.2.2.1]
  exact mem_range_self v

noncomputable def shear (_B : F.SimultaneousBoxes L U O) (j : WallData.Site (K:=K) (a:=a) (d:=d)) : ℝ :=
  (1-deriv (F.toRulingFrame.site 0) j.val)/F.speed j.val

noncomputable def faceFractions (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h : ℝ) : C(Time,ℝ) :=
  F.toRulingFrame.fixedFaceFractions (B.shear j) (F.x j.val) (B.data j).radius (1/2)
    (K.curve a,K.curve (d+h))

noncomputable def faceScreen (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h : ℝ) : C(Time,ℂ) :=
  F.toRulingFrame.fixedFaceScreen (B.shear j) (F.x j.val) (B.data j).radius (1/2)
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (K.curve a,K.curve (d+h))

noncomputable def movingReturnIntervals (h : ℝ) (i : Fin (E.m+1)) : ℝ×ℝ :=
  (gapStart 0 (fun k => B.faceFractions (E.returned k) h 1) i,
    gapEnd 1 (fun k => B.faceFractions (E.returned k) h 0) i)

noncomputable def movingExterior (h : ℝ) (i : ExteriorIndex E) (s : Time) : Space :=
  Sum.elim (fun i => sourceEdge K (B.sourceIntervals E h i) s)
    (fun i => lineEdge
      (edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h i).1)
      (edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h i).2) s) i

theorem shortcutDenominator_zero (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    F.toRulingFrame.chordDenominator (B.shear j) (K.curve a,K.curve (d+0))=1 := by
  rw [F.toRulingFrame.chordDenominator_eq,add_zero]
  exact F.toRulingFrame.longitudinal_axis (B.shear j)

theorem faceFractions_continuous (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    Continuous (B.faceFractions j) := by
  apply (F.toRulingFrame.fixedFaceFractions_continuous (B.shear j) (F.x j.val)
    (B.data j).radius (c:=1/2) (by norm_num)).comp
  exact continuous_const.prodMk
    ((K.analytic.contDiff (n:=1)).continuous.comp (continuous_const.add continuous_id))

theorem faceScreen_continuous (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    Continuous (B.faceScreen j) := by
  apply (F.toRulingFrame.fixedFaceScreen_continuous (B.shear j) (F.x j.val)
    (B.data j).radius ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (c:=1/2) (by norm_num)).comp
  exact continuous_const.prodMk
    ((K.analytic.contDiff (n:=1)).continuous.comp (continuous_const.add continuous_id))

theorem faceFractions_zero (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    B.faceFractions j 0=(B.data j).baseFraction := by
  ext v
  change (F.x j.val+(B.data j).radius*(2*(v:ℝ)-1)-
      F.toRulingFrame.longitudinalStation (B.shear j) (K.curve a))/
      max (1/2) (F.toRulingFrame.chordDenominator (B.shear j)
        (K.curve a,K.curve (d+0))) = _
  rw [B.shortcutDenominator_zero]
  norm_num [RulingFrame.longitudinalStation,WallData.ChartedResolution.baseFraction]

theorem faceScreen_zero (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    B.faceScreen j 0=0 := by
  have y : F.toRulingFrame.coord 1 (K.curve d-K.curve a)=0 := by
    simpa using! coord_axes F.toRulingFrame 1 0
  have z : F.toRulingFrame.coord 2 (K.curve d-K.curve a)=0 := by
    simpa using! coord_axes F.toRulingFrame 2 0
  ext v
  simp [faceScreen,RulingFrame.fixedFaceScreen,chordGraph,comparisonScreen,y,z]

theorem faceFractions_strictMono (j : WallData.Site (K:=K) (a:=a) (d:=d)) (h : ℝ) :
    StrictMono (B.faceFractions j h) := by
  intro u v order
  change (F.x j.val+(B.data j).radius*(2*(u:ℝ)-1)-
      F.toRulingFrame.longitudinalStation (B.shear j) (K.curve a))/_ <
    (F.x j.val+(B.data j).radius*(2*(v:ℝ)-1)-
      F.toRulingFrame.longitudinalStation (B.shear j) (K.curve a))/_
  apply div_lt_div_of_pos_right _ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..))
  have uv : (u:ℝ)<v := order
  nlinarith [(B.data j).radius_pos]

theorem faceScreen_mark_eventually : ∀ᶠ h in 𝓝 (0:ℝ),
    ∀ (j : WallData.Site (K:=K) (a:=a) (d:=d)) (v : Time),
      (B.data j).model.box (v.val,B.faceScreen j h v)=
        edge (K.curve a) (K.curve (d+h)) (B.faceFractions j h v) := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  apply Filter.eventually_all.mpr
  intro j
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have dc : Continuous (fun h => F.toRulingFrame.chordDenominator (B.shear j)
      (K.curve a,K.curve (d+h))) := by
    unfold RulingFrame.chordDenominator RulingFrame.longitudinalStation
    fun_prop
  have near : ∀ᶠ h in 𝓝 (0:ℝ), (1/2:ℝ)<F.toRulingFrame.chordDenominator (B.shear j)
      (K.curve a,K.curve (d+h)) :=
    dc.continuousAt.eventually (Ioi_mem_nhds (by
      change (1/2:ℝ)<F.toRulingFrame.chordDenominator (B.shear j) (K.curve a,K.curve (d+0))
      rw [B.shortcutDenominator_zero]; norm_num))
  filter_upwards [near] with h den
  intro v
  rw [(B.data j).chart]
  exact F.toRulingFrame.fixedFaceScreen_mark (B.shear j) (F.x j.val) (B.data j).radius
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (B.data j).radius_pos.ne' (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
    (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero) (by norm_num : (0:ℝ)<1/2)
    (K.curve a,K.curve (d+h)) den v

theorem source_longitudinal_derivative
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) (s : ℝ) :
    deriv (fun u => F.toRulingFrame.site 0 u+B.shear j*F.toRulingFrame.site 1 u) s=
      F.toRulingFrame.longitudinal (B.shear j) (deriv K.curve s) := by
  have first := ((F.toRulingFrame.site_smooth 0).contDiffAt.hasStrictDerivAt_deriv (x:=s) (by norm_num)).hasDerivAt
  have second := ((F.toRulingFrame.site_smooth 1).contDiffAt.hasStrictDerivAt_deriv (x:=s) (by norm_num)).hasDerivAt
  change deriv (F.toRulingFrame.site 0 + fun u => B.shear j*F.toRulingFrame.site 1 u) s = _
  rw [(first.add (second.const_mul (B.shear j))).deriv]
  rw [F.toRulingFrame.site_derivative,F.toRulingFrame.site_derivative]
  rfl

theorem source_longitudinal_positive_in_solid (short : U<L+1)
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) {s : ℝ} (hs : s∈Icc L U)
    (inside : K.curve s∈F.solidBox (B.data j)) :
    0<F.toRulingFrame.longitudinal (B.shear j) (deriv K.curve s) := by
  obtain ⟨v,rfl⟩ := B.source_witness short j hs inside
  rw [←B.source_longitudinal_derivative]
  apply (B.data j).longitudinal_positive
  simpa only [mem_ball,Real.dist_eq] using! (B.data j).model.source_near v

noncomputable def comparisonCoordinates (j : WallData.Site (K:=K) (a:=a) (d:=d)) : Space ≃ₜ (ℝ × ℂ) :=
  F.toRulingFrame.comparisonChart (B.shear j) (F.x j.val) (B.data j).radius
    ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
    (B.data j).radius_pos.ne'
    (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
    (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero)

theorem box_coordinates (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    (B.data j).model.box=(B.comparisonCoordinates j).symm := (B.data j).chart

theorem solid_coordinates (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
    F.solidBox (B.data j)=closedCylinder (B.comparisonCoordinates j).symm 0 1 := by
  unfold WallData.solidBox
  rw [B.box_coordinates]
  rfl

theorem baseExterior_faceMetric (ab : a<d) (short : U<L+1)
    (lower : L≤a) (upper : d≤U) :
    FaceMetric (B.baseExterior E) (fun j => F.solidBox (B.data j)) := by
  classical
  letI : Finite (WallData.Site (K:=K) (a:=a) (d:=d)) := finite_physicalSites K a d
  obtain ⟨so,si,sa⟩ := B.source_interval_properties E ab
  obtain ⟨ro,ri,ra⟩ := B.return_interval_properties E
  obtain ⟨slo,sw,shi,sorder⟩ := B.source_holes E ab
  obtain ⟨rlo,rw,rhi,rorder⟩ := B.return_holes E
  have boxes : (fun j => F.solidBox (B.data j))=
      (fun j => closedCylinder (B.comparisonCoordinates j).symm 0 1) := by
    funext j
    exact B.solid_coordinates j
  rw [boxes]
  change FaceMetric (fun i (s : Time) =>
    F.exteriorPiece (B.sourceIntervals E 0) (B.returnIntervals E) i s) _
  apply F.exterior_comparison_faceMetric (B.sourceIntervals E 0) (B.returnIntervals E)
    so ro (B.shear) (fun j => F.x j.val) (fun j => (B.data j).radius)
    (fun j => (B.data j).scale*F.speed j.val) (fun j => (B.data j).scale*F.endSpeed)
    (fun j => (B.data j).radius_pos)
    (fun j => mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
    (fun j => mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero)
  · intro i j s inside
    have parameter := affine_mem (so i) s
    have in_range : (B.sourceIntervals E 0 i).1+(s:ℝ)*
        ((B.sourceIntervals E 0 i).2-(B.sourceIntervals E 0 i).1)∈Icc L U :=
      ⟨lower.trans ((si i).1.trans parameter.1),
        (parameter.2.trans (si i).2).trans upper⟩
    apply B.source_longitudinal_positive_in_solid short j in_range
    rw [B.solid_coordinates]
    exact inside
  · intro i j s inside
    cases i with
    | inl i =>
      have sep := gap_separated (a:=a) (b:=d) (B.sourceLeft E) (B.sourceRight E)
        sw sorder i (E.source.symm j)
      have left_eq : B.sourceLeft E (E.source.symm j)=(B.data j).model.source 0 :=
        congrArg (fun k => (B.data k).model.source 0) (E.source.apply_symm_apply j)
      have right_eq : B.sourceRight E (E.source.symm j)=(B.data j).model.source 1 :=
        congrArg (fun k => (B.data k).model.source 1) (E.source.apply_symm_apply j)
      rw [left_eq,right_eq] at sep
      have separated : (B.sourceIntervals E 0 i).2≤(B.data j).model.source 0 ∨
          (B.data j).model.source 1≤(B.sourceIntervals E 0 i).1 := by
        simpa only [sourceIntervals,add_zero] using! sep
      have at_zero : (B.comparisonCoordinates j
          (K.curve ((B.data j).model.source 0))).1=0 := by
        rw [←(B.data j).model.source_eq 0,B.box_coordinates,Homeomorph.apply_symm_apply]
        rfl
      have at_one : (B.comparisonCoordinates j
          (K.curve ((B.data j).model.source 1))).1=1 := by
        rw [←(B.data j).model.source_eq 1,B.box_coordinates,Homeomorph.apply_symm_apply]
        rfl
      apply retained_graph_face_incidence K.curve (fun X => (B.comparisonCoordinates j X).1)
        (closedCylinder (B.comparisonCoordinates j).symm 0 1) (so i) separated
        _ at_zero at_one s inside
      intro u hu hit
      apply B.source_parameter_of_solid short j
        ⟨lower.trans ((si i).1.trans hu.1),(hu.2.trans (si i).2).trans upper⟩
      rw [B.solid_coordinates]
      exact hit
    | inr i =>
      have sep := gap_separated (a:=0) (b:=1) (B.returnLeft E) (B.returnRight E)
        rw rorder i (E.returned.symm j)
      have left_eq : B.returnLeft E (E.returned.symm j)=F.x j.val-(B.data j).radius :=
        congrArg (fun k => F.x k.val-(B.data k).radius) (E.returned.apply_symm_apply j)
      have right_eq : B.returnRight E (E.returned.symm j)=F.x j.val+(B.data j).radius :=
        congrArg (fun k => F.x k.val+(B.data k).radius) (E.returned.apply_symm_apply j)
      rw [left_eq,right_eq] at sep
      have separated : (B.returnIntervals E i).2≤F.x j.val-(B.data j).radius ∨
          F.x j.val+(B.data j).radius≤(B.returnIntervals E i).1 := sep
      let G := F.toRulingFrame
      have height (q : ℝ) : (B.comparisonCoordinates j (GraphMetric.returnEdge K (a,d) q)).1=
          ((q-F.x j.val)/(B.data j).radius+1)/2 :=
        G.comparison_return_height ..
      have at_zero : (B.comparisonCoordinates j
          (GraphMetric.returnEdge K (a,d) (F.x j.val-(B.data j).radius))).1=0 := by
        rw [height]
        field_simp [(B.data j).radius_pos.ne'] <;> ring
      have at_one : (B.comparisonCoordinates j
          (GraphMetric.returnEdge K (a,d) (F.x j.val+(B.data j).radius))).1=1 := by
        rw [height]
        field_simp [(B.data j).radius_pos.ne'] <;> ring
      apply retained_graph_face_incidence (GraphMetric.returnEdge K (a,d))
        (fun X => (B.comparisonCoordinates j X).1)
        (closedCylinder (B.comparisonCoordinates j).symm 0 1) (ro i) separated
        _ at_zero at_one s inside
      intro q hq hit
      exact G.comparison_return_parameter (B.shear j) (F.x j.val) (B.data j).radius
        ((B.data j).scale*F.speed j.val) ((B.data j).scale*F.endSpeed)
        (B.data j).radius_pos
        (mul_ne_zero (B.data j).scale_pos.ne' (F.nonzero j.val j.property))
        (mul_ne_zero (B.data j).scale_pos.ne' F.endNonzero) hit

end WallData.SimultaneousBoxes
end
end Trefoil.Nondevelopable
