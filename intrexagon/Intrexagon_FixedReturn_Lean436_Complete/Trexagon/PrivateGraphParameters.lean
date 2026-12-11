import TrexagonCompat
import CompactArcInverse
import ReturnAffineMotion
import FiveArcGraphMotion
import CentralCornerTraces

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
open private increasing_interval_image decreasing_interval_image from CentralCornerTraces

noncomputable def privateGraphArc (K : AnalyticKnot) (z : Marks) : Fin 5 → ℝ → Space :=
  ![sourceArcAt K z.1,
    edge (K.curve z.1.1) (K.curve z.1.2),
    sourceArcAt K (z.2.2,z.2.1),
    edge (K.curve z.2.2) (K.curve z.2.1),
    edge (K.curve z.1.1) (K.curve z.2.2)]

noncomputable def privateGraphDisplacement (K : AnalyticKnot) (z p : Marks)
    (i : Fin 5) (u : ℝ) : Space := privateGraphArc K p i u-privateGraphArc K z i u

theorem privateGraphArc_continuous (K : AnalyticKnot) (z : Marks) (i : Fin 5) :
    Continuous (privateGraphArc K z i) := by
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have source (p : ℝ×ℝ) : Continuous (sourceArcAt K p) := by
    unfold sourceArcAt
    fun_prop
  have chord (A B : Space) : Continuous (edge A B) := by
    unfold edge
    fun_prop
  fin_cases i
  · exact source z.1
  · exact chord _ _
  · exact source (z.2.2,z.2.1)
  · exact chord _ _
  · exact chord _ _

theorem privateGraphDisplacement_small (K : AnalyticKnot) (z : Marks)
    (ε : ℝ≥0) (positive : 0<ε) :
    ∀ᶠp in 𝓝 z,∀i : Fin 5,
      LipschitzOnWith ε (privateGraphDisplacement K z p i) (Icc (0:ℝ) 1) ∧
      ∀u∈Icc (0:ℝ) 1,‖privateGraphDisplacement K z p i u‖≤ε := by
  have kc := (K.analytic.contDiff (n:=1)).continuous
  have leftSource := continuous_fst.continuousAt.eventually
    (sourceArcDisplacement_small K z.1 ε positive)
  have rightSource := (continuous_snd.snd.prodMk continuous_snd.fst).continuousAt.eventually
    (sourceArcDisplacement_small K (z.2.2,z.2.1) ε positive)
  have leftChord := ((kc.comp continuous_fst.fst).prodMk
    (kc.comp continuous_fst.snd)).continuousAt.eventually
    (GraphMotion.chordDisplacement_small (K.curve z.1.1) (K.curve z.1.2) ε positive)
  have rightChord := ((kc.comp continuous_snd.snd).prodMk
    (kc.comp continuous_snd.fst)).continuousAt.eventually
    (GraphMotion.chordDisplacement_small (K.curve z.2.2) (K.curve z.2.1) ε positive)
  have returnChord := ((kc.comp continuous_fst.fst).prodMk
    (kc.comp continuous_snd.snd)).continuousAt.eventually
    (GraphMotion.chordDisplacement_small (K.curve z.1.1) (K.curve z.2.2) ε positive)
  filter_upwards [leftSource,leftChord,rightSource,rightChord,returnChord] with p ls lc rs rc bc
  have weaken {f : ℝ → Space}
      (h : LipschitzOnWith ε f (Icc (0:ℝ) 1) ∧ ∀u∈Icc (0:ℝ) 1,‖f u‖<(ε:ℝ)) :
      LipschitzOnWith ε f (Icc (0:ℝ) 1) ∧ ∀u∈Icc (0:ℝ) 1,‖f u‖≤ε :=
    ⟨h.1,fun u hu => (h.2 u hu).le⟩
  intro i
  fin_cases i
  · simpa [privateGraphDisplacement,privateGraphArc,sourceArcDisplacement] using! weaken ls
  · simpa [privateGraphDisplacement,privateGraphArc,GraphMotion.chordDisplacement] using! weaken lc
  · simpa [privateGraphDisplacement,privateGraphArc,sourceArcDisplacement] using! weaken rs
  · simpa [privateGraphDisplacement,privateGraphArc,GraphMotion.chordDisplacement] using! weaken rc
  · simpa [privateGraphDisplacement,privateGraphArc,GraphMotion.chordDisplacement] using! weaken bc

theorem privateGraphDisplacement_vertices (K : AnalyticKnot) (z p : Marks) :
    let d := privateGraphDisplacement K z p
    d 0 0=d 1 0 ∧ d 0 1=d 1 1 ∧ d 2 0=d 3 0 ∧ d 2 1=d 3 1 ∧
    d 0 0=d 4 0 ∧ d 1 0=d 4 0 ∧ d 2 0=d 4 1 ∧ d 3 0=d 4 1 := by
  simp [privateGraphDisplacement,privateGraphArc,sourceArcAt,edge]

theorem sourceArcAt_image (K : AnalyticKnot) {a b : ℝ} (ab : a≤b) :
    sourceArcAt K (a,b) '' Icc (0:ℝ) 1=K.curve '' Icc a b := by
  let f (u : ℝ) := (1-u)*a+u*b
  have mono : Monotone f := by
    intro s t st
    dsimp [f]
    nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr ab)]
  have im := increasing_interval_image f (by dsimp [f];fun_prop) mono (show (0:ℝ)≤1 by norm_num)
  simp only [f,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at im
  change (K.curve ∘ f) '' Icc (0:ℝ) 1=K.curve '' Icc a b
  rw [image_comp,im]

theorem sourceArcAt_reverse_image (K : AnalyticKnot) {a b : ℝ} (ab : a≤b) :
    sourceArcAt K (b,a) '' Icc (0:ℝ) 1=K.curve '' Icc a b := by
  let f (u : ℝ) := (1-u)*b+u*a
  have anti : Antitone f := by
    intro s t st
    dsimp [f]
    nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr ab)]
  have im := decreasing_interval_image f (by dsimp [f];fun_prop) anti (show (0:ℝ)≤1 by norm_num)
  simp only [f,sub_zero,one_mul,zero_mul,add_zero,sub_self,zero_add] at im
  change (K.curve ∘ f) '' Icc (0:ℝ) 1=K.curve '' Icc a b
  rw [image_comp,im]

theorem privateGraphArc_loop_images (K : AnalyticKnot) {z : Marks}
    (al : z.1.1≤z.1.2) (rb : z.2.1≤z.2.2) :
    (privateGraphArc K z 0 '' Icc (0:ℝ) 1 ∪ privateGraphArc K z 1 '' Icc (0:ℝ) 1)=
      closedArc K z.1.1 z.1.2 ∧
    (privateGraphArc K z 2 '' Icc (0:ℝ) 1 ∪ privateGraphArc K z 3 '' Icc (0:ℝ) 1)=
      closedArc K z.2.1 z.2.2 := by
  constructor
  · change sourceArcAt K (z.1.1,z.1.2) '' Icc (0:ℝ) 1 ∪
      edge (K.curve z.1.1) (K.curve z.1.2) '' Icc (0:ℝ) 1=_
    rw [sourceArcAt_image K al,Tangle.reversed_edge_image]
    rfl
  · change sourceArcAt K (z.2.2,z.2.1) '' Icc (0:ℝ) 1 ∪
      edge (K.curve z.2.2) (K.curve z.2.1) '' Icc (0:ℝ) 1=_
    rw [sourceArcAt_reverse_image K rb]
    rfl

end
end Trefoil.OneHole.Extraction
