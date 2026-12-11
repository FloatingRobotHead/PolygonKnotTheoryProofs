import TrexagonCompat
import MovingFocusReturnedArc
import MovingFocusOppositeSlabs

namespace Trefoil.MovingFocus
open Set
open scoped Topology

theorem cubic_returned_pair_relative_motion {z : ℝ → ℝ} (az : AnalyticAt ℝ z 0)
    (ord : az.order=3) {C c : ℝ} (Cnon : 0≤C) (cpos : 0<c) :
    ∃ e r : ℝ, (e=1 ∨ e= -1) ∧ 0<r ∧
      ∀ κn ∈ Ico c 1, ∀ κp ∈ Ico c 1,
      ∀ sneg spos : ℝ, sneg<0 → 0<spos → |sneg|<r → |spos|<r →
      ∀ Un Up δn δp : ℝ, |Un|≤C*sneg^4 → |Up|≤C*spos^4 → 0≤δn → 0≤δp →
      ∀ pn pp : C(Time,ℂ), ‖pn 0‖≤1 → ‖pn 1‖≤1 → ‖pp 0‖≤1 → ‖pp 1‖≤1 →
      (∀ t : Time, t≠0 → t≠1 → ‖pn t‖<1) →
      (∀ t : Time, t≠0 → t≠1 → ‖pp t‖<1) →
        let Fn := returnedHeight (fun v => e*z v+δn*v) sneg Un κn
        let Fp := returnedHeight (fun v => e*z v+δp*v) spos Up κp
        Fn 2/sneg < Fn 0/sneg ∧ Fn 0/sneg < 0 ∧
          0 < Fp 0/spos ∧ Fp 0/spos < Fp 2/spos ∧
          ∃ M : RelativeSlabMotion (Fn 2/sneg) (Fp 2/spos),
            (∀ t x, x∈pairExterior (Fn 2/sneg) (Fn 0/sneg) (Fp 0/spos) (Fp 2/spos) →
              M.map t x=x) ∧
            (∀ t,
              M.map t (commonHeightArc Fn sneg pn 0)=commonHeightArc Fn sneg pn 0 ∧
              M.map t (commonHeightArc Fn sneg pn 1)=commonHeightArc Fn sneg pn 1 ∧
              M.map t (commonHeightArc Fp spos pp 0)=commonHeightArc Fp spos pp 0 ∧
              M.map t (commonHeightArc Fp spos pp 1)=commonHeightArc Fp spos pp 1) ∧
            M.map 1 '' range (commonHeightArc Fn sneg pn) =
              range (commonHeightReference Fn sneg pn) ∧
            M.map 1 '' range (commonHeightArc Fp spos pp) =
              range (commonHeightReference Fp spos pp) := by
  obtain ⟨e,r,unit,rpos,uniform⟩ := cubic_returned_arcs_uniform_exit az ord Cnon cpos
  refine ⟨e,r,unit,rpos,?_⟩
  intro κn κnmem κp κpmem sneg spos sn sp smalln smallp Un Up δn δp Unbound Upbound
    δnnon δpnon pn pp pnzero pnone ppzero ppone pninside ppinside
  dsimp only
  obtain ⟨contn,monon,positiven⟩ := uniform κn κnmem sneg (abs_pos.mpr sn.ne)
    smalln Un δn Unbound δnnon
  obtain ⟨contp,monop,positivep⟩ := uniform κp κpmem spos (abs_pos.mpr sp.ne')
    smallp Up δp Upbound δpnon
  exact opposite_returned_arcs_relative_motion sn sp contn monon contp monop
    (positiven 0 ⟨le_rfl,by norm_num⟩) (positivep 0 ⟨le_rfl,by norm_num⟩)
    pn pp pnzero pnone ppzero ppone pninside ppinside

end Trefoil.MovingFocus
