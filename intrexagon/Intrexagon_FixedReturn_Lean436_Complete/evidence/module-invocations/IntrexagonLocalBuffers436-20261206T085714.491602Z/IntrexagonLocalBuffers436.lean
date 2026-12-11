import IntrexagonSingleCrossing436
import CentralCornerTraces
import FocusCasesEditedClosures
import Trefoil.BufferedPhysicalSmoothing

/-! Geometry of the compact corner buffers in the single edited crossing. -/

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle EndpointBall
open scoped Topology
open private independent_three shift_pair from GoodPlaneExtraction
open private third_point_off_secant from TransferGeometry
open private original_reversed_cut from IntrexagonSingleCrossing436
open private trimmed_sub_triangle from SmoothedDiskPiercing
noncomputable section

theorem OriginalArcCut.corner_frame
    {K : AnalyticKnot} {a l r b w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (hw : w∈Ioo (0:ℝ) 1)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    LinearIndependent ℝ ![deriv K.curve b,K.curve b-P,K.curve r-P] := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
  have onP : G.normal P=G.level := by simp [pa,edge,ga,gb]; ring
  have base := G.noThree b a r gb ga gr
    (curve_distinct_short K (by linarith) short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have shifted := shift_pair hw.2 base
  rw [←pa] at shifted
  exact independent_three (G.transverse b gb)
    (by rw [map_sub,gb,onP,sub_self]) (by rw [map_sub,gr,onP,sub_self]) shifted

private theorem cancel_secant_parameter {A E B : Space} {t c : ℝ}
    (tp : 0<t) (hit : edge A E t=edge A B c) : E=edge A B (c/t) := by
  have rel : t • (E-A) = c • (B-A) := by
    calc
      _ = edge A E t-A := by unfold edge; module
      _ = edge A B c-A := by rw [hit]
      _ = _ := by unfold edge; module
  calc
    E = A + t⁻¹ • (t • (E-A)) := by
      rw [smul_smul,inv_mul_cancel₀ tp.ne',one_smul]; abel
    _ = A + (c/t) • (B-A) := by rw [rel,smul_smul,div_eq_inv_mul]
    _ = _ := by unfold edge; module

/-- Goodness rules out a tangency to the boundary of the corner. Thus even a
closed-segment contact with the closed opposite triangle gives a trefoil. -/
theorem closed_corner_collision_supplies_hexagon
    {K : AnalyticKnot} {a l r b s t v w α β γ : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hs : s∈Icc a l) (ht : t∈Icc (0:ℝ) 1)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (ap : 0≤α) (bp : 0≤β) (gp : 0≤γ) (total : α+β+γ=1)
    (hit : edge (K.curve a) (K.curve s) t=α • P+β • K.curve b+γ • K.curve r) :
    HasTrefoilHexagon K := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
  obtain ⟨H,hB,hR,hA,hL⟩ := sector_separator (K.curve a) (K.curve l) (K.curve r)
    (K.curve b) P (deriv K.curve b) (cut.corner_frame hw pa) hv hw pl pa
  have affineH (X Y : Space) (z : ℝ) :
      H (edge X Y z-P)=(1-z)*H (X-P)+z*H (Y-P) := by
    rw [show edge X Y z-P=(1-z) • (X-P)+z • (Y-P) by unfold edge; module]
    simp
  have value : (1-t)*H (K.curve a-P)+t*H (K.curve s-P)=β+γ := by
    have repr : edge (K.curve a) (K.curve s) t-P =
        β • (K.curve b-P)+γ • (K.curve r-P) := by
      rw [hit,show α=1-β-γ by linarith]; module
    have eq := congrArg H repr
    simpa [affineH,map_add,map_smul,hB,hR] using eq
  have tp : 0<t := lt_of_le_of_ne ht.1 (by
    intro eq
    have zero : t=0 := eq.symm
    rw [zero] at value
    simp only [sub_zero,one_mul,zero_mul,add_zero] at value
    linarith)
  have si : s∈Ioo a l := by
    constructor
    · apply lt_of_le_of_ne hs.1
      intro eq
      have same : s=a := eq.symm
      rw [same] at value
      nlinarith
    · apply lt_of_le_of_ne hs.2
      intro eq
      rw [eq] at value
      have neg : (1-t)*H (K.curve a-P)+t*H (K.curve l-P)<0 :=
        (convex_Iio (0:ℝ)) hA hL (sub_nonneg.mpr ht.2) ht.1 (by ring)
      linarith
  have ea : K.curve s≠K.curve a := curve_distinct_short K si.1 (by linarith [si.2])
  have eb : K.curve s≠K.curve b := (curve_distinct_short K (by linarith [si.2])
    (by linarith [si.1])).symm
  have er : K.curve s≠K.curve r := (curve_distinct_short K (by linarith [si.2])
    (by linarith [si.1])).symm
  have el : K.curve s≠K.curve l := (curve_distinct_short K si.2
    (by linarith [si.1])).symm
  have gpos : 0<γ := lt_of_le_of_ne gp (by
    intro gz
    have gz : γ=0 := gz.symm
    have hline : edge (K.curve a) (K.curve s) t =
        edge (K.curve a) (K.curve b) (α*w+β) := by
      rw [hit,gz,zero_smul,add_zero,pa,show β=1-α by linarith]
      unfold edge; module
    exact third_point_off_secant G ga gb
      (curve_distinct_short K (by linarith) short) ea eb _
      (cancel_secant_parameter tp hline))
  have abpos : 0<α+β := lt_of_le_of_ne (add_nonneg ap bp) (by
    intro eq
    have az : α=0 := by linarith
    have bz : β=0 := by linarith
    have go : γ=1 := by linarith
    have hline : edge (K.curve a) (K.curve s) t =
        edge (K.curve a) (K.curve r) 1 := by simpa [az,bz,go,edge] using hit
    exact third_point_off_secant G ga gr
      (curve_distinct_short K (al.trans lr) (by linarith)) ea er _
      (cancel_secant_parameter tp hline))
  have insideTime : β=0 → t<1 := by
    intro bz
    apply lt_of_le_of_ne ht.2
    intro tone
    have epoint : K.curve s=edge (K.curve l) (K.curve r) (α*v+γ) := by
      have e := hit
      rw [tone,edge] at e
      simp only [sub_self,zero_smul,one_smul,zero_add] at e
      rw [e,bz,zero_smul,add_zero,pl,show γ=1-α by linarith]
      unfold edge; module
    exact third_point_off_secant G gl gr
      (curve_distinct_short K lr (by linarith)) el er _ epoint
  apply corner_incidence_supplies_hexagon cut si hv hw pl pa
  exact Intrexagon.NewConeAlgebra.strict_incidence_of_closed_corner hw ⟨tp,ht.2⟩
    pa ap bp gpos abpos total insideTime hit

/-- No intrexagon implies the entire early original cone misses the closed
late triangle, including its boundary. -/
theorem OriginalArcCut.early_cone_misses_late_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
      (triangleDisk P (K.curve b) (K.curve r)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht,E,⟨s,hs,rfl⟩,eq⟩ ⟨⟨i,j⟩,point⟩
  apply noHex
  apply closed_corner_collision_supplies_hexagon cut hs ht hv hw pl pa
    (mul_nonneg (sub_nonneg.mpr j.property.2) (sub_nonneg.mpr i.property.2))
    (mul_nonneg (sub_nonneg.mpr j.property.2) i.property.1) j.property.1
    (show (1-(j:ℝ))*(1-(i:ℝ))+(1-(j:ℝ))*(i:ℝ)+(j:ℝ)=1 by ring)
  calc
    edge (K.curve a) (K.curve s) t = x := eq.symm
    _ = edge (edge P (K.curve b) i) (K.curve r) j := point.symm
    _ = _ := by unfold edge; module

/-- The source-reversed corner obstruction. -/
theorem OriginalArcCut.late_cone_misses_early_triangle
    {K : AnalyticKnot} {a l r b v w : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w) :
    Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b))
      (triangleDisk P (K.curve a) (K.curve l)) := by
  have noRev : ¬HasTrefoilHexagon (reverseSource K) := fun h => noHex (trexagon_of_reversed_source h)
  have reverse := (original_reversed_cut cut).early_cone_misses_late_triangle noRev
    (show 1-v∈Ioo (0:ℝ) 1 by constructor <;> linarith [hv.1,hv.2])
    (show 1-w∈Ioo (0:ℝ) 1 by constructor <;> linarith [hw.1,hw.2])
    (by simpa only [reverseSource,neg_neg,revEdge] using pl)
    (by simpa only [reverseSource,neg_neg,revEdge] using pa)
  rw [reverse_original_arc] at reverse
  simpa only [reverseSource,neg_neg] using reverse

theorem triangle_weights {P B R x : Space} (hx : x∈triangleDisk P B R) :
    ∃ α β γ : ℝ, 0≤α ∧ 0≤β ∧ 0≤γ ∧ α+β+γ=1 ∧
      x=α • P+β • B+γ • R := by
  obtain ⟨⟨i,j⟩,rfl⟩ := hx
  refine ⟨(1-(j:ℝ))*(1-(i:ℝ)),(1-(j:ℝ))*(i:ℝ),(j:ℝ),
    mul_nonneg (sub_nonneg.mpr j.property.2) (sub_nonneg.mpr i.property.2),
    mul_nonneg (sub_nonneg.mpr j.property.2) i.property.1,j.property.1,by ring,?_⟩
  change edge (edge P B i) R j=_
  unfold edge; module

theorem triangle_mem_of_weights {P B R x : Space} {α β γ : ℝ}
    (ap : 0≤α) (bp : 0≤β) (gp : 0≤γ) (total : α+β+γ=1)
    (eq : x=α • P+β • B+γ • R) : x∈triangleDisk P B R := by
  apply trimmed_sub_triangle P B R 0
  refine ⟨β,γ,bp,gp,add_nonneg bp gp,by linarith,?_⟩
  rw [eq,show α=1-β-γ by linarith]; module

theorem triangle_convex (P B R : Space) : Convex ℝ (triangleDisk P B R) := by
  intro x hx y hy u v hu hv uv
  obtain ⟨α,β,γ,ap,bp,gp,total,xeq⟩ := triangle_weights hx
  obtain ⟨α',β',γ',ap',bp',gp',total',yeq⟩ := triangle_weights hy
  apply triangle_mem_of_weights
    (add_nonneg (mul_nonneg hu ap) (mul_nonneg hv ap'))
    (add_nonneg (mul_nonneg hu bp) (mul_nonneg hv bp'))
    (add_nonneg (mul_nonneg hu gp) (mul_nonneg hv gp'))
    (show (u*α+v*α')+(u*β+v*β')+(u*γ+v*γ')=1 by
      nlinarith [congrArg (fun x : ℝ => u*x) total,congrArg (fun x : ℝ => v*x) total'])
  rw [xeq,yeq]; module

theorem corner_subset_triangle {P B R : Space} {m n : ℝ}
    (hm : m∈Ioo (0:ℝ) 1) (hn : n∈Ioo (0:ℝ) 1) :
    asymmetricCorner P B R m n '' Icc (-1:ℝ) 1 ⊆ triangleDisk P B R := by
  have cv := triangle_convex P B R
  have p : P∈triangleDisk P B R := ⟨(0,0),by simp [edge]⟩
  have b : B∈triangleDisk P B R := ⟨(1,0),by simp [edge]⟩
  have r : R∈triangleDisk P B R := ⟨(0,1),by simp [edge]⟩
  have ed {X Y : Space} (hx : X∈triangleDisk P B R) (hy : Y∈triangleDisk P B R)
      {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : edge X Y t∈triangleDisk P B R :=
    cv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [asymmetricCorner_trace hm hn]
  rintro x ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)
  · exact ed p b ⟨hm.1.le.trans ht.1,ht.2⟩
  · exact ed (ed p b (Ioo_subset_Icc_self hm)) (ed p r (Ioo_subset_Icc_self hn)) ht
  · exact ed p r ⟨hn.1.le.trans ht.1,ht.2⟩

theorem sweep_subset_triangle {P B R : Space} {S : Set Space}
    (sub : S ⊆ triangleDisk P B R) :
    AlignedCut.sweep B S ⊆ triangleDisk P B R := by
  rintro x ⟨t,ht,E,hE,rfl⟩
  exact (triangle_convex P B R) (show B∈triangleDisk P B R from ⟨(1,0),by simp [edge]⟩)
    (sub hE) (sub_nonneg.mpr ht.2) ht.1 (by ring)

private theorem negative_on_corner {P A L : Space} {m n : ℝ}
    (H : Space →L[ℝ] ℝ) (ha : H (A-P)<0) (hl : H (L-P)<0)
    (hm : m∈Ioo (0:ℝ) 1) (hn : n∈Ioo (0:ℝ) 1) :
    ∀ x∈asymmetricCorner P A L m n '' Icc (-1:ℝ) 1, H (x-P)<0 := by
  have ray {X : Space} (hx : H (X-P)<0) {t : ℝ} (ht : 0<t) : H (edge P X t-P)<0 := by
    rw [show edge P X t-P=t • (X-P) by unfold edge; module,map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg ht hx
  have segneg {X Y : Space} (hx : H (X-P)<0) (hy : H (Y-P)<0)
      {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : H (edge X Y t-P)<0 := by
    rw [show edge X Y t-P=(1-t) • (X-P)+t • (Y-P) by unfold edge; module]
    simp only [map_add,map_smul,smul_eq_mul]
    exact (convex_Iio (0:ℝ)) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  rw [asymmetricCorner_trace hm hn]
  rintro x ((⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)|⟨t,ht,rfl⟩)
  · exact ray ha (hm.1.trans_le ht.1)
  · exact segneg (ray ha hm.1) (ray hl hn.1) ht
  · exact ray hl (hn.1.trans_le ht.1)

/-- A closed late triangle and any positively truncated early corner are disjoint. -/
theorem OriginalArcCut.late_triangle_misses_early_corner
    {K : AnalyticKnot} {a l r b v w m n : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (hm : m∈Ioo (0:ℝ) 1) (hn : n∈Ioo (0:ℝ) 1) :
    Disjoint (triangleDisk P (K.curve b) (K.curve r))
      (asymmetricCorner P (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1) := by
  obtain ⟨H,hB,hR,hA,hL⟩ := sector_separator (K.curve a) (K.curve l) (K.curve r)
    (K.curve b) P (deriv K.curve b) (cut.corner_frame hw pa) hv hw pl pa
  apply Set.disjoint_left.mpr
  intro x hx he
  obtain ⟨α,β,γ,ap,bp,gp,total,eq⟩ := triangle_weights hx
  have pos : 0≤H (x-P) := by
    rw [eq,show α=1-β-γ by linarith,
      show (1-β-γ) • P+β • K.curve b+γ • K.curve r-P=
        β • (K.curve b-P)+γ • (K.curve r-P) by module]
    simpa [map_add,map_smul,hB,hR] using add_nonneg bp gp
  exact (not_lt_of_ge pos) (negative_on_corner H hA hL hm hn x he)

private theorem sweep_mono' {A : Space} {S T : Set Space} (sub : S⊆T) :
    AlignedCut.sweep A S⊆AlignedCut.sweep A T := by
  rintro x ⟨t,ht,E,hE,eq⟩
  exact ⟨t,ht,E,sub hE,eq⟩

/-- The single spectator condition in the manuscript supplies both compact
buffer clearances used by the localized sphere construction. -/
theorem OriginalArcCut.buffers_of_spectator_clearance
    {K : AnalyticKnot} {a l r b v w m n m' n' : ℝ} {G : GoodCut K} {P : Space}
    (cut : OriginalArcCut K a l r b G) (noHex : ¬HasTrefoilHexagon K)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (hm : m∈Ioo (0:ℝ) 1) (hn : n∈Ioo (0:ℝ) 1)
    (hm' : m'∈Ioo (0:ℝ) 1) (hn' : n'∈Ioo (0:ℝ) 1)
    {J : Set Space}
    (spectators : Disjoint (AlignedCut.sweep (K.curve b)
      (originalArc K r b ∪ triangleDisk P (K.curve b) (K.curve r))) J) :
    let early := asymmetricCorner P (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1 ∪ J
    let late := asymmetricCorner P (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1
    Disjoint (AlignedCut.sweep (K.curve b) late) (originalArc K a l ∪ early) ∧
      Disjoint (AlignedCut.sweep (K.curve b) (originalArc K r b)) early := by
  dsimp only
  have lateSub := corner_subset_triangle (P:=P) (B:=K.curve b) (R:=K.curve r) hm' hn'
  have sweepSub := sweep_subset_triangle lateSub
  have earlySub := corner_subset_triangle (P:=P) (B:=K.curve a) (R:=K.curve l) hm hn
  have originalSub : originalArc K a l⊆AlignedCut.sweep (K.curve a) (originalArc K a l) := by
    intro x hx; exact ⟨1,by simp,x,hx,by simp⟩
  have lateOriginal := ((cut.early_cone_misses_late_triangle noHex hv hw pl pa).mono_left originalSub).symm
  have corners := cut.late_triangle_misses_early_corner hv hw pl pa hm hn
  have earlyOriginal := cut.late_cone_misses_early_triangle noHex hv hw pl pa
  constructor
  · apply disjoint_union_right.mpr
    refine ⟨lateOriginal.mono_left sweepSub,disjoint_union_right.mpr ⟨corners.mono_left sweepSub,?_⟩⟩
    exact spectators.mono_left (sweep_mono' (fun x hx => Or.inr (lateSub hx)))
  · exact disjoint_union_right.mpr ⟨earlyOriginal.mono_right earlySub,
      spectators.mono_left (sweep_mono' subset_union_left)⟩

/-- The retained earlier chords, after every later cut has been restored. -/
def earlierSpectatorChords {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  ⋃ j ∈ (E.D.earlierSites C.i : Set ℝ), cutEdge K (E.D.cut j)

def originalEarlyCorner {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  asymmetricCorner C.crossingPoint (K.curve E.a) (K.curve (E.D.cut C.i).1)
    (C.radius/C.w) (C.radius/C.v) '' Icc (-1:ℝ) 1

def originalLateCorner {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) : Set Space :=
  asymmetricCorner C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)
    (C.radius/(1-C.w)) (C.radius/(1-C.v)) '' Icc (-1:ℝ) 1

theorem compact_earlierSpectatorChords {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) : IsCompact (earlierSpectatorChords C) := by
  apply (E.D.earlierSites C.i).finite_toSet.isCompact_biUnion
  intro j _
  exact isCompact_Icc.image (show Continuous (edge (K.curve (E.D.cut j).1)
    (K.curve (E.D.cut j).2)) by unfold edge; fun_prop)

theorem compact_original_corners {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow) :
    IsCompact (originalEarlyCorner C) ∧ IsCompact (originalLateCorner C) := by
  constructor <;> apply isCompact_Icc.image <;>
    unfold asymmetricCorner <;> fun_prop

/-- The actual smoothed traces are contained in the original source arcs,
their two geometric corners, and precisely the retained earlier chords. -/
theorem original_corner_trace_inclusions {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (noLater : E.D.laterSites C.i=∅) :
    C.componentTrace E.b false ⊆ originalArc K E.a (E.D.cut C.i).1 ∪
      (originalEarlyCorner C ∪ earlierSpectatorChords C) ∧
    C.componentTrace E.b true ⊆ originalArc K (E.D.cut C.i).2 E.b ∪ originalLateCorner C := by
  constructor
  · rw [C.central_early_corner_trace aff,E.D.editedSource_early_image C.site]
    rintro x ((⟨s,hs,rfl⟩|side)|corner)
    · exact .inl ⟨s,hs.1,rfl⟩
    · exact .inr (.inr side)
    · exact .inr (.inl corner)
  · have Lb := (E.times.2.1.trans E.times.2.2.1).le
    rw [C.central_late_corner_trace aff,E.D.editedSource_late_image C.site Lb,noLater]
    simp only [Finset.coe_empty,mem_empty_iff_false,forall_false_left,implies_true,
      and_true,setOf_mem_eq,iUnion_of_empty,iUnion_empty,union_empty]
    exact subset_rfl

/-- The one spectator-cone condition suffices for the manuscript's single
essential edited crossing, once the later cuts have been restored. -/
theorem hexagon_of_single_edited_crossing
    {K : AnalyticKnot} (E : Event K)
    (C : MarkedCrossingChart E.toCrossingWindow) (fan : Slide.SourceFan K E.a E.b)
    (aff : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    {G : GoodCut K} (cut : OriginalArcCut K E.a (E.D.cut C.i).1 (E.D.cut C.i).2 E.b G)
    (noLater : E.D.laterSites C.i=∅)
    (spectators : Disjoint (AlignedCut.sweep (K.curve E.b)
      (originalArc K (E.D.cut C.i).2 E.b ∪
        triangleDisk C.crossingPoint (K.curve E.b) (K.curve (E.D.cut C.i).2)))
      (earlierSpectatorChords C)) : HasTrefoilHexagon K := by
  by_contra noHex
  obtain ⟨hv,hw,rv,rw,rv',rw'⟩ := C.central_fraction_bounds
  have hm : C.radius/C.w∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hw.1,(div_lt_one hw.1).mpr rw⟩
  have hn : C.radius/C.v∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive hv.1,(div_lt_one hv.1).mpr rv⟩
  have hm' : C.radius/(1-C.w)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hw.2),(div_lt_one (sub_pos.mpr hw.2)).mpr rw'⟩
  have hn' : C.radius/(1-C.v)∈Ioo (0:ℝ) 1 :=
    ⟨div_pos C.positive (sub_pos.mpr hv.2),(div_lt_one (sub_pos.mpr hv.2)).mpr rv'⟩
  obtain ⟨lateClear,earlyClear⟩ := cut.buffers_of_spectator_clearance noHex hv hw rfl C.crossing
    hm hn hm' hn' spectators
  obtain ⟨ce,cl⟩ := compact_original_corners C
  obtain ⟨inEarly,inLate⟩ := original_corner_trace_inclusions C aff noLater
  exact Event.no_crossing_isotopy E (crossing_of_original_arc_buffers C fan aff cut noHex cl
    (ce.union (compact_earlierSpectatorChords C)) lateClear earlyClear inLate inEarly)

end
end Trefoil.OneHole.Extraction
