import TrexagonCompat
import RegularOrdinarySourceFan

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

theorem Fan.coordinates_analytic (F : Fan) {x : Space}
    (depth : F.D (x-F.O) ≠ 0)
    (generator : AnalyticAt ℝ F.V (F.angle x)) :
    AnalyticAt ℝ F.angle x ∧ AnalyticAt ℝ F.scale x ∧ AnalyticAt ℝ F.err x := by
  have centered : AnalyticAt ℝ (fun y : Space => y-F.O) x :=
    analyticAt_id.sub analyticAt_const
  have num : AnalyticAt ℝ (fun y : Space => F.N (y-F.O)) x :=
    (F.N.analyticAt _).comp centered
  have den : AnalyticAt ℝ (fun y : Space => F.D (y-F.O)) x :=
    (F.D.analyticAt _).comp centered
  have angle : AnalyticAt ℝ F.angle x := num.div den depth
  have ray : AnalyticAt ℝ (fun y : Space => F.V (F.angle y)) x := generator.comp angle
  have scale : AnalyticAt ℝ F.scale x := den.div ((F.D.analyticAt _).comp ray)
    (F.depth_pos (F.angle x)).ne'
  have scale_ne : F.scale x ≠ 0 := div_ne_zero depth (F.depth_pos (F.angle x)).ne'
  exact ⟨angle,scale,((scale.inv scale_ne).smul centered).sub ray⟩

theorem SourceFan.central_ray_coordinates_analytic {K : AnalyticKnot} {a b q : ℝ}
    (F : SourceFan K a b) (ordinary : deriv F.h b ≠ 0) (qn : q ≠ 0) :
    let x := F.O+q • F.V (F.h b)
    AnalyticAt ℝ F.angle x ∧ AnalyticAt ℝ F.scale x ∧ AnalyticAt ℝ F.err x := by
  let c := F.h b
  have interval : c ∈ Icc (F.h F.l) (F.h F.r) := by
    have lr := F.lb.trans F.br
    have mid : b ∈ Icc F.l F.r := ⟨F.lb.le,F.br.le⟩
    exact ⟨F.ordered.monotoneOn (left_mem_Icc.mpr lr.le) mid F.lb.le,
      F.ordered.monotoneOn mid (right_mem_Icc.mpr lr.le) F.br.le⟩
  have valid : F.N (F.V c)=c*F.D (F.V c) := F.angular c interval
  have atRay := F.at_ray qn valid
  apply F.toFan.coordinates_analytic
  · simp only [add_sub_cancel_left,map_smul,smul_eq_mul]
    exact mul_ne_zero qn (F.depth_pos c).ne'
  · rw [atRay.1]
    exact F.analytic_generator ordinary

theorem SourceFan.central_ray_coordinates_lipschitz {K : AnalyticKnot} {a b q : ℝ}
    (F : SourceFan K a b) (ordinary : deriv F.h b ≠ 0) (qn : q ≠ 0) :
    let x := F.O+q • F.V (F.h b)
    ∃ (radius : ℝ) (Ch Ck Ce : ℝ≥0), 0 < radius ∧
      LipschitzOnWith Ch F.angle (ball x radius) ∧
      LipschitzOnWith Ck F.scale (ball x radius) ∧
      LipschitzOnWith Ce F.err (ball x radius) := by
  obtain ⟨angle,scale,error⟩ := F.central_ray_coordinates_analytic ordinary qn
  obtain ⟨Ch,U,hU,hLip⟩ := (angle.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨Ck,V,hV,kLip⟩ := (scale.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨Ce,W,hW,eLip⟩ := (error.contDiffAt (n := 1)).exists_lipschitzOnWith
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (inter_mem hV hW))
  exact ⟨r,Ch,Ck,Ce,hr,hLip.mono (fun _ h => (sub h).1),
    kLip.mono (fun _ h => (sub h).2.1),eLip.mono (fun _ h => (sub h).2.2)⟩

end
end Trefoil.Slide
