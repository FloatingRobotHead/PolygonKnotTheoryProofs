import TrexagonCompat
import Trefoil.FanMotion
import Trefoil.AngularObservation
namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology RealInnerProductSpace

structure SourceFan (K : AnalyticKnot) (a b : ℝ) extends Fan where
  l : ℝ
  r : ℝ
  al : a<l
  lb : l<b
  br : b<r
  ra : r<a+1
  origin : O=K.curve a
  tangent : D (deriv K.curve a)=0
  positiveDepth : ∀ s ∈ Ioo a (a+1), 0<D (K.curve s-O)
  ordered : StrictMonoOn (fun s => toFan.angle (K.curve s)) (Icc l r)
  point : ∀ s ∈ Icc l r, V (toFan.angle (K.curve s))=K.curve s-O
  angular : ∀ h ∈ Icc (toFan.angle (K.curve l)) (toFan.angle (K.curve r)), N (V h)=h*D (V h)

theorem sourceFan_exists (K : AnalyticKnot) {a b : ℝ} (ha : a∈Ico 0 1) (hb : b∈Ioo a (a+1))
    (sup : Exposed K a) (jet : oddRadialJet K a b) : Nonempty (SourceFan K a b) := by
  obtain ⟨n,tan,strict⟩ := sup
  let O := K.curve a
  let D := -(innerSL ℝ n)
  have pos (s) (hs : s∈Ioo a (a+1)) : 0<D (K.curve s-O) := by
    change 0 < -⟪n,K.curve s-K.curve a⟫
    rw [inner_sub_right];linarith [strict s (Cap.distinct_anchor K ha hs)]
  obtain ⟨N,l,r,al,lb,br,ra,mono⟩ := angular_window K ha hb D pos jet
  let f (s : ℝ) := N (K.curve s-O)/D (K.curve s-O)
  let X := Icc l r
  have lr := lb.trans br
  have inside {s} (hs : s∈X) : s∈Ioo a (a+1) := ⟨al.trans_le hs.1,hs.2.trans_lt ra⟩
  have cont : ContinuousOn f X := fun s hs => ((radial_analytic K a s N).div
    (radial_analytic K a s D) (pos _ (inside hs)).ne').continuousAt.continuousWithinAt
  have lo := left_mem_Icc.mpr lr.le
  have hi := right_mem_Icc.mpr lr.le
  have gap : f l<f r := mono lo hi lr
  let proj (s : X) : Icc (f l) (f r) := ⟨f s,mono.monotoneOn lo s.property s.property.1,
    mono.monotoneOn s.property hi s.property.2⟩
  have sur : Function.Surjective proj := by
    intro y
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc lr.le cont y.property
    exact ⟨⟨s,hs⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective proj ⟨fun u v h => Subtype.ext (mono.injOn u.property v.property (congrArg Subtype.val h)),sur⟩
  have ce : Continuous e := cont.restrict.subtype_mk _
  let E := ce.homeoOfEquivCompactToT2
  let clip := projIcc (f l) (f r) gap.le
  let inv (h : ℝ) := E.symm (clip h)
  have cinv : Continuous inv := E.symm.continuous.comp (LipschitzWith.projIcc gap.le).continuous
  have C : Continuous K.curve := continuous_iff_continuousAt.mpr fun s => (K.analytic s trivial).continuousAt
  let V : C(ℝ,Space) := ⟨fun h => K.curve (inv h)-O, (C.comp (continuous_subtype_val.comp cinv)).sub continuous_const⟩
  have nonempty : X.Nonempty := ⟨l,lo⟩
  obtain ⟨m,hm,minOn⟩ := isCompact_Icc.exists_isMinOn nonempty (D.continuous.comp (C.sub continuous_const)).continuousOn
  obtain ⟨M,_,maxOn⟩ := isCompact_Icc.exists_isMaxOn nonempty ((C.sub (continuous_const (y := O))).norm).continuousOn
  let F : Fan := ⟨O,D,N,V,D (K.curve m-O),pos _ (inside hm),fun h => minOn (inv h).property,
    ‖K.curve M-O‖,fun h => maxOn (inv h).property⟩
  refine ⟨⟨F,l,r,al,lb,br,ra,rfl,neg_eq_zero.mpr tan,pos,mono,?_,?_⟩⟩
  · intro s hs
    have h : inv (f s)=⟨s,hs⟩ := by
      change E.symm (clip (E ⟨s,hs⟩).val)=_
      rw [show clip (E ⟨s,hs⟩).val=E ⟨s,hs⟩ from projIcc_val _ _,E.symm_apply_apply]
    change K.curve (inv (f s))-O=_
    rw [h]
  · intro h hh
    have eq : f (inv h)=h := (congrArg Subtype.val (E.apply_symm_apply (clip h))).trans
      (congrArg Subtype.val (projIcc_of_mem gap.le hh))
    exact (div_eq_iff (pos _ (inside (inv h).property)).ne').mp eq

end Trefoil.Slide
