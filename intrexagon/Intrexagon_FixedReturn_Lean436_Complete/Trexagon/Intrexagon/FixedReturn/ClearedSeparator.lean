import Intrexagon.FixedReturn.ConeComparison
import Intrexagon.FixedReturn.PrescribedSeparator

/-!
# The flat separator for the cleared crossing loops

Translation places the cone vertex at the origin.  The concrete sector height
is then obtained from the two corner rays, and the protected crossing ball
retains exactly those straight rays after the clearing isotopy.
-/

namespace Trefoil.FixedReturn
open Set Metric OneHole OneHole.Extraction
open scoped Topology
open private independent_three from GoodPlaneExtraction
noncomputable section

theorem translate_sweep (F : Space) (S : Set Space) :
    (fun Y => Y-F) '' AlignedCut.sweep F S = radial ((fun Y => Y-F) '' S) := by
  ext Y
  constructor
  · rintro ⟨W,⟨t,ht,Z,hZ,eq⟩,hW⟩
    refine ⟨(t,Z-F),⟨ht,⟨Z,hZ,rfl⟩⟩,?_⟩
    change t • (Z-F) = Y
    rw [←hW,eq]
    module
  · rintro ⟨⟨t,Q⟩,⟨ht,⟨Z,hZ,rfl⟩⟩,eq⟩
    refine ⟨edge F Z t,⟨t,ht,Z,hZ,rfl⟩,?_⟩
    change edge F Z t-F = Y
    rw [←eq]
    unfold edge
    module

/-- The prescribed-cap construction at an arbitrary cone vertex. -/
theorem shared_point_separator_at_vertex
    {S T : Set Space} (late_compact : IsCompact S) (early_compact : IsCompact T)
    {F X : Space} (terminal : F∈S) (late_crossing : X∈S)
    (height : Space →L[ℝ] ℝ) (at_crossing : height (X-F)=1)
    (clear : AlignedCut.sweep F S ∩ T ⊆ {X}) {radius : ℝ} (radius_positive : 0<radius)
    (late_local : ∀Y∈S, dist Y X<radius → Y≠X → height (Y-F)<1)
    (early_local : ∀Y∈T, dist Y X<radius → Y≠X → 1<height (Y-F))
    {κ : ℝ} (positive : 0<κ)
    (outgoing : ∀s∈Ioo (1:ℝ) (1+κ), F+s • (X-F)∈T) :
    ∃ (H : Space ≃ₜ Space) (r : ℝ), 0<r ∧ H F=0 ∧
      MapsTo H (S \ {X}) (ball 0 1) ∧ MapsTo H (T \ {X}) (closedBall 0 1)ᶜ ∧
      ‖H X‖=1 ∧ (∀Y∈ball X r, ‖H Y‖=height (Y-F)) ∧
      ∀Y (c:ℝ), 0<c → H (edge F Y c)=c • H Y := by
  let shift := Homeomorph.subRight F
  have shifted_clear : radial (shift '' S) ∩ (shift '' T) ⊆ {X-F} := by
    change radial ((fun Y => Y-F) '' S) ∩ ((fun Y => Y-F) '' T) ⊆ {X-F}
    rw [←translate_sweep]
    rintro Y ⟨⟨U,hU,eU⟩,⟨V,hV,eV⟩⟩
    have same : U=V := shift.injective (eU.trans eV.symm)
    have atX : U=X := clear ⟨hU,same.symm ▸ hV⟩
    change Y=X-F
    rw [←eU,atX]
  have origin : (0:Space)∈shift '' S := ⟨F,terminal,by simp [shift]⟩
  have crossing : X-F∈shift '' S := ⟨X,late_crossing,rfl⟩
  have local_late : ∀Y∈(shift '' S) ∩ ball (X-F) radius, Y≠X-F → height Y<1 := by
    rintro _ ⟨⟨Y,hY,rfl⟩,near⟩ different
    apply late_local Y hY
    · simpa only [shift,Homeomorph.subRight_apply,mem_ball,dist_sub_right] using near
    · intro same
      apply different
      simp [same,shift]
  have local_early : ∀Y∈(shift '' T) ∩ ball (X-F) radius, Y≠X-F → 1<height Y := by
    rintro _ ⟨⟨Y,hY,rfl⟩,near⟩ different
    apply early_local Y hY
    · simpa only [shift,Homeomorph.subRight_apply,mem_ball,dist_sub_right] using near
    · intro same
      apply different
      simp [same,shift]
  have shifted_outgoing : ∀s∈Ioo (1:ℝ) (1+κ), s • (X-F)∈shift '' T := by
    intro s hs
    refine ⟨F+s • (X-F),outgoing s hs,?_⟩
    change F+s • (X-F)-F=s • (X-F)
    abel
  obtain ⟨H,r,rpos,at0,inside,outside,onSphere,flat,radial_map⟩ :=
    shared_point_separator_from_crossing_geometry
      (late_compact.image shift.continuous) (early_compact.image shift.continuous)
      origin crossing height at_crossing shifted_clear isOpen_ball
      (by simpa using radius_positive) local_late local_early positive shifted_outgoing
  let J := shift.trans H
  have point (Y : Space) : J Y=H (Y-F) := rfl
  refine ⟨J,r,rpos,?_,?_,?_,onSphere,?_,?_⟩
  · simpa only [point,sub_self] using at0
  · intro Y hY
    apply inside
    exact ⟨⟨Y,hY.1,rfl⟩,fun same => hY.2 (shift.injective same)⟩
  · intro Y hY
    apply outside
    exact ⟨⟨Y,hY.1,rfl⟩,fun same => hY.2 (shift.injective same)⟩
  · intro Y hY
    apply flat (Y-F)
    simpa only [mem_ball,dist_sub_right] using hY
  · intro Y c hc
    rw [point,point,show edge F Y c-F=c • (Y-F) by unfold edge; module]
    exact radial_map (Y-F) c hc

private theorem cornerArms_negative (N : Space →L[ℝ] ℝ) (P A C : Space)
    (a_negative : N (A-P)<0) (c_negative : N (C-P)<0) :
    ∀Y∈cornerArms P A C, Y≠P → N (Y-P)<0 := by
  have along (V : Space) (negative : N (V-P)<0) (t : Time)
      (different : edge P V t≠P) : N (edge P V t-P)<0 := by
    have positive : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (by
      intro zero
      apply different
      simp [←zero,edge])
    rw [show edge P V t-P=(t:ℝ) • (V-P) by unfold edge; module, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg positive negative
  rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩) different
  · exact along A a_negative t different
  · exact along C c_negative t different

private theorem cornerArms_positive (N : Space →L[ℝ] ℝ) (P A C : Space)
    (a_positive : 0<N (A-P)) (c_positive : 0<N (C-P)) :
    ∀Y∈cornerArms P A C, Y≠P → 0<N (Y-P) := by
  intro Y hY different
  have negative := cornerArms_negative (-N) P A C (neg_neg_of_pos a_positive)
    (neg_neg_of_pos c_positive) Y hY different
  simpa only [neg_apply, neg_lt_zero] using negative

private theorem early_arm_contains_outgoing_ray
    {A F P : Space} {w : ℝ} (hw : w∈Ioo (0:ℝ) 1)
    (crossing : P=edge A F w) (C : Space) :
    ∃ κ>0, ∀s∈Ioo (1:ℝ) (1+κ), F+s • (P-F)∈cornerArms P A C := by
  let κ := w/(1-w)
  have positive : 0<κ := div_pos hw.1 (sub_pos.mpr hw.2)
  refine ⟨κ,positive,?_⟩
  intro s hs
  let q := (s-1)/κ
  have qpositive : 0<q := div_pos (sub_pos.mpr hs.1) positive
  have qsmall : q<1 := (div_lt_one positive).mpr (by linarith [hs.2])
  have coefficient : q*w=(s-1)*(1-w) := by
    dsimp [q,κ]
    field_simp [hw.1.ne', (sub_pos.mpr hw.2).ne']
  have eq : F+s • (P-F)=edge P A q := by
    apply sub_eq_zero.mp
    calc
      _ = ((s-1)*(1-w)-q*w) • (A-F) := by rw [crossing]; unfold edge; module
      _ = 0 := by rw [coefficient,sub_self,zero_smul]
  exact Or.inl ⟨⟨q,qpositive.le,qsmall.le⟩,eq.symm⟩

/-- Any direction transverse to the anchored plane gives the corner frame. -/
theorem corner_frame_prescribed_direction
    {K : AnalyticKnot} {a l r b w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (V : Space) (transverse : G.normal V≠0)
    (hw : w∈Ioo (0:ℝ) 1) (pa : P=edge (K.curve a) (K.curve b) w) :
    LinearIndependent ℝ ![V,K.curve b-P,K.curve r-P] := by
  have original := cut.corner_frame hw pa
  have pair : LinearIndependent ℝ ![K.curve b-P,K.curve r-P] := by
    apply Fintype.linearIndependent_iff.mpr
    intro z zero i
    have coeff := Fintype.linearIndependent_iff.mp original ![0,z 0,z 1]
      (by simpa [Fin.sum_univ_three,Fin.sum_univ_two] using zero)
    fin_cases i
    · exact coeff 1
    · exact coeff 2
  have onP : G.normal P=G.level := by
    simp [pa,edge,G.left_hit,G.right_hit]
    ring
  exact independent_three transverse
    (by rw [map_sub,G.right_hit,onP,sub_self])
    (by rw [map_sub,cut.hits.2,onP,sub_self]) pair

private theorem sector_separator_prescribed (A L R B P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w) :
    ∃ H : Space →L[ℝ] ℝ, H n=0 ∧ H (B-P)=1 ∧ H (R-P)=1 ∧ H (A-P)<0 ∧ H (L-P)<0 := by
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let H := LinearMap.toContinuousLinearMap (basis.coord 1 + basis.coord 2)
  have bv : (basis : Fin 3 → Space) = ![n,B-P,R-P] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have vals (j : Fin 3) : H (basis j) = (if j=1 then 1 else 0) + (if j=2 then 1 else 0) := by
    simp [H,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have nH : H n=0 := by simpa [bv] using! vals 0
  have bH : H (B-P)=1 := by simpa [bv] using! vals 1
  have rH : H (R-P)=1 := by simpa [bv] using! vals 2
  have aff (U V : Space) (s : ℝ) : H (edge U V s-P)=(1-s)*H (U-P)+s*H (V-P) := by
    rw [show edge U V s-P=(1-s) • (U-P)+s • (V-P) by unfold edge; module]; simp
  have neg {U V : Space} {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (cross : P=edge U V s) (val : H (V-P)=1) :
      H (U-P)<0 := by
    have rel := aff U V s
    rw [←cross,sub_self,map_zero,val,mul_one] at rel
    by_contra! nn
    linarith [mul_nonneg (sub_nonneg.mpr hs.2.le) nn,hs.1]
  have aH := neg hw ret bH
  have lH := neg hv cut rH
  exact ⟨H,nH,bH,rH,aH,lH⟩

/-- The actual attachment and earlier-chord clearance conditions provide a
closed crossing ball missing every remote trace. -/
theorem crossing_ball_of_attachments
    {K : AnalyticKnot} {a l r b v : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    {R J : Set Space} (retained_compact : IsCompact R) (chords_compact : IsCompact J)
    (early_active : R ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve l})
    (late_active : originalArc K r b ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve r})
    (earlier_clear : Disjoint J (triangleDisk P (K.curve b) (K.curve r)))
    (hv : v∈Ioo (0:ℝ) 1) (pl : P=edge (K.curve l) (K.curve r) v) :
    ∃ radius>0, Disjoint (R ∪ J ∪ originalArc K r b) (closedBall P radius) := by
  have distinct : K.curve r≠K.curve l := curve_distinct_short K cut.order.2.1
    (by linarith [cut.order.1,cut.order.2.2.1,cut.order.2.2.2])
  have not_left : P≠K.curve l := by
    intro same
    have rel : P-K.curve l=v • (K.curve r-K.curve l) := by rw [pl]; unfold edge; module
    have zero : v • (K.curve r-K.curve l)=0 := by rw [←rel,same,sub_self]
    exact smul_ne_zero hv.1.ne' (sub_ne_zero.mpr distinct) zero
  have not_right : P≠K.curve r := by
    intro same
    have rel : P-K.curve r=(1-v) • (K.curve l-K.curve r) := by rw [pl]; unfold edge; module
    have zero : (1-v) • (K.curve l-K.curve r)=0 := by rw [←rel,same,sub_self]
    exact smul_ne_zero (sub_pos.mpr hv.2).ne' (sub_ne_zero.mpr distinct.symm) zero
  have active : P∈seg (K.curve l) (K.curve r) := ⟨⟨v,hv.1.le,hv.2.le⟩,pl.symm⟩
  have outside : P∉R∪J∪originalArc K r b := by
    rintro ((early | chord) | late)
    · exact not_left (early_active ⟨early,active⟩)
    · exact Set.disjoint_left.mp earlier_clear chord ⟨(0,0),by simp [edge]⟩
    · exact not_right (late_active ⟨late,active⟩)
  have compact : IsCompact (R∪J∪originalArc K r b) :=
    (retained_compact.union chords_compact).union
      (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous)
  obtain ⟨e,positive,near⟩ := Metric.mem_nhds_iff.mp
    (compact.isClosed.isOpen_compl.mem_nhds outside)
  refine ⟨e/2,half_pos positive,Set.disjoint_left.mpr ?_⟩
  intro Y hY close
  exact near ((mem_closedBall.mp close).trans_lt (half_lt_self positive)) hY

/-- An actual clearing isotopy followed by a prescribed flat radial
separator, with a shell that meets the traces only in the flat crossing
neighborhood.  All local halfspace and outgoing-ray conditions are proved
from the fixed corner arms; they are not inputs to this endpoint. -/
theorem cleared_loop_has_flat_separator
    {K : AnalyticKnot} {a l r b v w radius : ℝ}
    {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (bump : Space) (bump_transverse : G.normal bump≠0)
    {R J : Set Space} (retained_compact : IsCompact R) (chords_compact : IsCompact J)
    (retained : R⊆originalArc K a l)
    (early_active : R ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve l})
    (late_active : originalArc K r b ∩ seg (K.curve l) (K.curve r) ⊆ {K.curve r})
    (earlier_clear : Disjoint J
      (AlignedCut.sweep (K.curve b) (originalArc K r b) ∪ triangleDisk P (K.curve b) (K.curve r)))
    (radius_positive : 0<radius)
    (crossing_clear : Disjoint (R ∪ J ∪ originalArc K r b) (closedBall P radius))
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    ∃ (E : Set Space) (height : Space →L[ℝ] ℝ) (H : Space ≃ₜ Space) (capRadius ε : ℝ),
      AmbientIsotopicFixing
        (cornerProtection P (K.curve a) (K.curve l) (K.curve r) (K.curve b)
          (originalArc K r b) J (closedBall P radius))
        ((R ∪ J) ∪ cornerArms P (K.curve a) (K.curve l)) E ∧ IsCompact E ∧
      0<capRadius ∧ capRadius≤radius ∧ ε∈Ioo (0:ℝ) 1 ∧ height bump=0 ∧ height (P-K.curve b)=1 ∧
      height (K.curve r-K.curve b)=0 ∧ 1<height (K.curve l-K.curve b) ∧
      height (K.curve r-K.curve l)<0 ∧ H (K.curve b)=0 ∧
      MapsTo H ((originalArc K r b ∪ cornerArms P (K.curve b) (K.curve r)) \ {P}) (ball 0 1) ∧
      MapsTo H (E \ {P}) (closedBall 0 1)ᶜ ∧ ‖H P‖=1 ∧
      (∀Y∈ball P capRadius, ‖H Y‖=height (Y-K.curve b)) ∧
      (∀Y (c:ℝ), 0<c → H (edge (K.curve b) Y c)=c • H Y) ∧
      ∀Y∈(originalArc K r b ∪ cornerArms P (K.curve b) (K.curve r)) ∪ E,
        |‖H Y‖-1|<ε → Y∈ball P capRadius := by
  obtain ⟨χ,e,_,_,_,motion,compact,clear⟩ := clear_actual_early_loop cut noHex
    retained_compact chords_compact isClosed_closedBall retained early_active late_active earlier_clear
    (crossing_clear.mono_left (fun Y hY => Or.inl (Or.inl hY))) hv hw pl pa
  let E := contractedEarlyTrace ((1/2:ℝ) • (K.curve a+K.curve l))
    P (K.curve a) (K.curve l) R J χ e
  let L := originalArc K r b ∪ cornerArms P (K.curve b) (K.curve r)
  have Lcompact : IsCompact L :=
    (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
      (cornerArms_compact P (K.curve b) (K.curve r))
  obtain ⟨N,hbump,hF,hD,hA,hC⟩ := sector_separator_prescribed (K.curve a) (K.curve l) (K.curve r)
    (K.curve b) P bump (corner_frame_prescribed_direction cut bump bump_transverse hw pa) hv hw pl pa
  let height : Space →L[ℝ] ℝ := -N
  have height_formula (Y : Space) : height (Y-K.curve b)=1-N (Y-P) := by
    have difference : N (Y-K.curve b)=N (Y-P)-N (K.curve b-P) := by
      rw [←map_sub]
      congr 1
      abel
    change -N (Y-K.curve b)=1-N (Y-P)
    rw [difference,hF]
    ring
  have bump_horizontal : height bump=0 := by simp [height,hbump]
  have at_crossing : height (P-K.curve b)=1 := by simp [height_formula]
  have at_late : height (K.curve r-K.curve b)=0 := by rw [height_formula,hD]; ring
  have at_early : 1<height (K.curve l-K.curve b) := by rw [height_formula]; linarith
  have active_slope : height (K.curve r-K.curve l)<0 := by
    have difference : height (K.curve r-K.curve l)=
        height (K.curve r-K.curve b)-height (K.curve l-K.curve b) := by
      rw [←map_sub]
      congr 1
      abel
    rw [difference,at_late]
    linarith
  have terminal : K.curve b∈L := Or.inr (Or.inl ⟨1,by simp [edge]⟩)
  have crossing : P∈L := Or.inr (Or.inl ⟨0,by simp [edge]⟩)
  have late_local : ∀Y∈L, dist Y P<radius → Y≠P → height (Y-K.curve b)<1 := by
    intro Y hY near different
    rcases hY with on_original | on_arms
    · exact (Set.disjoint_left.mp crossing_clear (Or.inr on_original) near.le).elim
    · have positive := cornerArms_positive N P (K.curve b) (K.curve r)
        (by rw [hF]; norm_num) (by rw [hD]; norm_num) Y on_arms different
      rw [height_formula]
      linarith
  have early_local : ∀Y∈E, dist Y P<radius → Y≠P → 1<height (Y-K.curve b) := by
    intro Y hY near different
    obtain ⟨I,_,_,_,fixes,finish⟩ := motion
    have fixed : I 1 Y=Y := fixes 1 Y (Or.inr near.le)
    have in_image : Y∈(I 1) '' ((R∪J)∪cornerArms P (K.curve a) (K.curve l)) := by
      rw [finish]
      exact hY
    obtain ⟨Z,hZ,image⟩ := in_image
    have same : Z=Y := (I 1).injective (image.trans fixed.symm)
    rw [same] at hZ
    rcases hZ with remote | on_arms
    · exact (Set.disjoint_left.mp crossing_clear (Or.inl remote) near.le).elim
    · have negative := cornerArms_negative N P (K.curve a) (K.curve l) hA hC Y on_arms different
      rw [height_formula]
      linarith
  obtain ⟨κ,κpos,outgoing⟩ := early_arm_contains_outgoing_ray hw pa (K.curve l)
  have early_outgoing : ∀s∈Ioo (1:ℝ) (1+κ), K.curve b+s • (P-K.curve b)∈E :=
    fun s hs => Or.inr (outgoing s hs)
  obtain ⟨H,flatRadius,flatPositive,atF,inside,outside,onSphere,flatRaw,along⟩ := shared_point_separator_at_vertex
    Lcompact compact terminal crossing height at_crossing clear radius_positive
    late_local early_local κpos early_outgoing
  let capRadius := min flatRadius radius
  have capPositive : 0<capRadius := lt_min flatPositive radius_positive
  have capWithin : capRadius≤radius := min_le_right _ _
  have flat : ∀Y∈ball P capRadius, ‖H Y‖=height (Y-K.curve b) := by
    intro Y hY
    exact flatRaw Y ((mem_ball.mp hY).trans_le (min_le_left _ _))
  obtain ⟨ε,εbounds,shell⟩ := separator_shell_is_local (U:=ball P capRadius) (X:=P)
    Lcompact compact isOpen_ball (by simpa using capPositive) H inside outside
  exact ⟨E,height,H,capRadius,ε,motion,compact,capPositive,capWithin,εbounds,bump_horizontal,at_crossing,
    at_late,at_early,active_slope,atF,inside,outside,
    onSphere,flat,along,shell⟩

end
end Trefoil.FixedReturn
