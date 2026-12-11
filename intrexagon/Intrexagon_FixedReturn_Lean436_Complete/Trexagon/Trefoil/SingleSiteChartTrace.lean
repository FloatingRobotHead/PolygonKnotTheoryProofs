import TrexagonCompat
import MarkedChordFamily
import PhysicalEventApproximation

namespace Trefoil.Tangle.MarkedCrossingChart
open Set OneHole OneHole.Extraction
open scoped Topology

private theorem cutTail_image {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E)
    {m n : ℝ} (hm : 0 ≤ m) (hn : n ≤ 1) :
    E.D.editedSource '' Icc (C.cutTime m) (C.cutTime n) =
      edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) '' Icc m n := by
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  have ord := E.D.order C.i C.site
  have pos : 0 < r-l := sub_pos.mpr (ord.2.1.trans ord.2.2.1)
  ext x
  constructor
  · rintro ⟨s,hs,rfl⟩
    let u := (s-l)/(r-l)
    have hu : u ∈ Icc m n := by
      change l+m*(r-l) ≤ s ∧ s ≤ l+n*(r-l) at hs
      exact ⟨(le_div_iff₀ pos).mpr (by linarith [hs.1]), (div_le_iff₀ pos).mpr (by linarith [hs.2])⟩
    have eq : C.cutTime u = s := by change l+(s-l)/(r-l)*(r-l) = s; field_simp <;> ring
    exact ⟨u,hu,by rw [← eq]; exact (C.cutTime_point ⟨hm.trans hu.1,hu.2.trans hn⟩).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨C.cutTime u,⟨C.cutTime_strict.monotone hu.1,C.cutTime_strict.monotone hu.2⟩,
      C.cutTime_point ⟨hm.trans hu.1,hu.2.trans hn⟩⟩

noncomputable def connectorAlong {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (source : ℝ → Space) (s : ℝ) (late : Bool) : Set Space :=
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let fixed := edge (K.curve l) (K.curve r)
  let returning := edge (K.curve E.a) (K.curve s)
  let f := C.fixedMark s (face late)
  let g := C.returnFoot s late
  ((source '' (if late then Icc r s else Icc E.a l) ∪
      fixed '' (if late then Icc f 1 else Icc 0 f)) ∪
    returning '' (if late then Icc g 1 else Icc 0 g)) ∪ edge (fixed f) (returning g) '' Icc 0 1

noncomputable def sourceWithConnectorAt {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (s : ℝ) (late : Bool) := C.connectorAlong K.curve s late

noncomputable def sourceWithConnector {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) := C.sourceWithConnectorAt E.b

theorem central_attachment_fractions {K : AnalyticKnot} {E : CrossingWindow K} (C : MarkedCrossingChart E) :
    let P := K.curve (E.D.cut C.i).1
    let Q := K.curve (E.D.cut C.i).2
    let A := K.curve E.a
    let B := K.curve E.b
    let X := edge P Q C.v
    (∀ k ∈ ({C.v,C.w,1-C.v,1-C.w} : Set ℝ), C.radius/k ∈ Ioo (0:ℝ) 1) ∧
      edge P Q (C.fixedMark E.b (face false)) = edge X P (C.radius/C.v) ∧
      edge A B (C.returnFoot E.b false) = edge X A (C.radius/C.w) ∧
      edge P Q (C.fixedMark E.b (face true)) = edge X Q (C.radius/(1-C.v)) ∧
      edge A B (C.returnFoot E.b true) = edge X B (C.radius/(1-C.w)) := by
  have minus := C.marks.self_of_nhds (1 : Time)
  have plus := C.marks.self_of_nhds (0 : Time)
  simp only [C.atEvent.2.1,C.atEvent.2.2,add_zero,div_one] at minus plus
  norm_num at minus plus
  have r := C.positive
  have fits {k : ℝ} (h : C.radius < k) : C.radius/k ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos r (r.trans h),(div_lt_one (r.trans h)).mpr h⟩
  have lower (P Q : Space) (v d : ℝ) (nv : v ≠ 0) :
      edge P Q (v-d) = edge (edge P Q v) P (d/v) := by
    calc
      _ = edge P Q ((1-d/v)*v) := by field_simp <;> ring
      _ = _ := by unfold edge; module
  have upper (P Q : Space) (v d : ℝ) (nv : 1-v ≠ 0) :
      edge P Q (v+d) = edge (edge P Q v) Q (d/(1-v)) := by
    calc
      _ = edge P Q (v + d/(1-v)*(1-v)) := by rw [div_mul_cancel₀ _ nv]
      _ = _ := by unfold edge; module
  dsimp only
  constructor
  · intro k hk
    rcases hk with h | h | h | h <;> apply fits <;> change k = _ at h <;>
      linarith [minus.1.1,minus.2.1.1,plus.1.2,plus.2.1.2]
  · simp only [returnFoot,fixedMark,movingMark,face,Bool.false_eq_true,↓reduceIte,
      C.atEvent.2.1,C.atEvent.2.2,add_zero,div_one]
    norm_num
    have ev : 0 < C.v := by linarith [minus.1.1]
    have ew : 0 < C.w := by linarith [minus.2.1.1]
    have ev' : 0 < 1-C.v := by linarith [plus.1.2]
    have ew' : 0 < 1-C.w := by linarith [plus.2.1.2]
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [sub_eq_add_neg] using! lower _ _ _ _ ev.ne'
    · rw [C.crossing]; simpa only [sub_eq_add_neg] using! lower _ _ _ _ ew.ne'
    · exact upper _ _ _ _ ev'.ne'
    · rw [C.crossing]; exact upper _ _ _ _ ew'.ne'

theorem chart_circles_with_affine_center {K : AnalyticKnot} {E : CrossingWindow K}
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E,
      (∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v) ∧ ∀ᶠ s in 𝓝 E.b, ∀ late : Bool,
      range (C.smoothingCircle s late) = C.connectorAlong E.D.editedSource s late ∧
      ∀ u : Time, C.endCap s (face late) u = edge
        (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) (C.fixedMark s (face late)))
        (edge (K.curve E.a) (K.curve s) (C.returnFoot s late)) u.val := by
  obtain ⟨C,aff,center⟩ := marked_crossing_chart_with_affine_slices E F
  refine ⟨C,center,?_⟩
  filter_upwards [C.marks,C.smoothingCircles_trace,eventually_gt_nhds (E.times.2.1.trans E.times.2.2.1)] with s marks traces hs
  intro late
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve s
  let P := K.curve l
  let Q := K.curve r
  let f := C.fixedMark s (face late)
  let g := C.returnFoot s late
  let z := face late
  have ends := marks z
  have hf : f ∈ Ioo (0:ℝ) 1 := ends.1
  have foot (u : Time) : C.endCap s z u = edge (edge P Q f) (edge A B g) u.val := by
    have interp : (u:ℂ) * crossingStrand (C.height s) z =
        (1-u.val) • (0:ℂ) + u.val • crossingStrand (C.height s) z := by simp [Complex.real_smul]
    unfold endCap
    rw [interp,aff,ends.2.2.1,ends.2.2.2]
    rfl
  have cap : range (C.endCap s z) = edge (edge P Q f) (edge A B g) '' Icc 0 1 := by
    ext x; constructor
    · rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,(foot u).symm⟩
    · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,foot ⟨u,hu⟩⟩
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have rb : r ≤ s := (rL.trans hs).le
  have zero : C.cutTime 0 = l := by simp [cutTime,l]
  have one : C.cutTime 1 = r := by simp [cutTime,r]
  refine ⟨?_,foot⟩
  rw [(traces.1 late).2]
  unfold componentTrace connectorAlong
  rw [cap]
  congr 2
  · cases late
    · change E.D.editedSource '' Icc E.a (C.cutTime f) = _
      have lF := C.cutTime_strict.monotone hf.1.le
      rw [zero] at lF
      have cut : E.D.editedSource '' Icc l (C.cutTime f) = edge P Q '' Icc 0 f := by
        simpa only [zero] using! cutTail_image C (m := 0) le_rfl hf.2.le
      rw [← Icc_union_Icc_eq_Icc al.le lF,image_union,cut]
      rfl
    · change E.D.editedSource '' Icc (C.cutTime f) s = _
      have Fr := C.cutTime_strict.monotone hf.2.le
      rw [one] at Fr
      have cut : E.D.editedSource '' Icc (C.cutTime f) r = edge P Q '' Icc f 1 := by
        simpa only [one] using! cutTail_image C hf.1.le (n := 1) le_rfl
      rw [← Icc_union_Icc_eq_Icc Fr rb,image_union,cut,union_comm]
      rfl
  · cases late <;> rfl

theorem chart_circles_with_spectators_near {K : AnalyticKnot} {E : CrossingWindow K}
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, ∀ᶠ s in 𝓝 E.b, ∀ late : Bool,
      range (C.smoothingCircle s late) = C.connectorAlong E.D.editedSource s late ∧
      ∀ u : Time, C.endCap s (face late) u = edge
        (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) (C.fixedMark s (face late)))
        (edge (K.curve E.a) (K.curve s) (C.returnFoot s late)) u.val := by
  obtain ⟨C,_,tr⟩ := chart_circles_with_affine_center F
  exact ⟨C,tr⟩

theorem single_site_chart_circles_near {K : AnalyticKnot} {E : CrossingWindow K} {a t i ε : ℝ}
    (loc : LocalizedLoss K a t i ε E) (single : ∀ j ∈ physicalSites K a t, j = i)
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, C.i = i ∧ ∀ᶠ s in 𝓝 E.b, ∀ late : Bool,
      range (C.smoothingCircle s late) = C.sourceWithConnectorAt s late ∧
      ∀ u : Time, C.endCap s (face late) u = edge
        (edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) (C.fixedMark s (face late)))
        (edge (K.curve E.a) (K.curve s) (C.returnFoot s late)) u.val := by
  obtain ⟨C,near⟩ := chart_circles_with_spectators_near F
  have uniq (j) (hj : j ∈ E.D.sites) := single j ((loc.sites j).mp hj)
  have ci := uniq C.i C.site
  refine ⟨C,ci,?_⟩
  filter_upwards [near] with s traces
  intro late
  obtain ⟨trace,foot⟩ := traces late
  refine ⟨trace.trans ?_,fun u => by simpa only [←ci] using! foot u⟩
  dsimp only [sourceWithConnectorAt,connectorAlong]
  congr 3
  apply image_congr
  intro u hu
  apply E.D.editedSource_retained
  intro j hj
  rw [(uniq j hj).trans ci.symm]
  cases late
  · exact fun inside => not_lt_of_ge hu.2 inside.1
  · exact fun inside => not_lt_of_ge hu.1 inside.2

theorem single_site_chart_circles {K : AnalyticKnot} {E : CrossingWindow K} {a t i ε : ℝ}
    (loc : LocalizedLoss K a t i ε E) (single : ∀ j ∈ physicalSites K a t, j = i)
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E, C.i = i ∧ ∀ late : Bool,
      range (C.smoothingCircle E.b late) = C.sourceWithConnector late ∧
      ∀ u : Time, C.endCap E.b (face late) u = edge
        (edge (K.curve (E.D.cut i).1) (K.curve (E.D.cut i).2) (C.fixedMark E.b (face late)))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b late)) u.val := by
  obtain ⟨C,ci,near⟩ := single_site_chart_circles_near loc single F
  exact ⟨C,ci,near.self_of_nhds⟩

end Trefoil.Tangle.MarkedCrossingChart
