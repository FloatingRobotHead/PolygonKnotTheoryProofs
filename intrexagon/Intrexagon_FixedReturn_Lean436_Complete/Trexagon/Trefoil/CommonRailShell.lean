import TrexagonCompat
import Trefoil.SphericalRailMotion

namespace Trefoil.SplitBand
open Set Metric EndpointBall
noncomputable section
open private ball_motion from Trefoil.SphericalRailMotion

theorem common_rail_shell_motion {a b : ℝ} (ap : 0<a) (ab : a<b)
    (n f g : C(Icc a b,Space))
    (norms : ∀ r : Icc a b, ‖n r‖=r.val ∧ ‖f r‖=r.val ∧ ‖g r‖=r.val)
    (apart : ∀ r, f r≠n r ∧ g r≠n r)
    (ends : ∀ r : Icc a b, r.val=a ∨ r.val=b → f r=g r) :
    ∃ J : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => J p.1 p.2) ∧
      Continuous (fun p : Time × Space => (J p.1).symm p.2) ∧ (∀ x, J 0 x=x) ∧
      (∀ x, ‖x‖≤a ∨ b≤‖x‖ → J 1 x=x) ∧
      ∀ r : Icc a b, J 1 (n r)=n r ∧ J 1 (f r)=g r := by
  let clip : C(Radius,Icc a b) := ⟨fun r => projIcc a b ab.le r.val,
    (LipschitzWith.projIcc ab.le).continuous.comp continuous_subtype_val⟩
  let dir (v : C(Icc a b,Space)) (h : ∀ r : Icc a b, ‖v r‖=r.val) : C(Icc a b,UnitDir) :=
    ⟨fun r => ⟨r.val⁻¹ • v r, by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
        abs_of_pos (ap.trans_le r.property.1),h,inv_mul_cancel₀ (ap.trans_le r.property.1).ne']⟩,
      by apply Continuous.subtype_mk; exact ((continuous_subtype_val.inv₀
        (fun r : Icc a b => (ap.trans_le r.property.1).ne')).smul v.continuous)⟩
  let N := dir n (fun r => (norms r).1)
  let F := dir f (fun r => (norms r).2.1)
  let G := dir g (fun r => (norms r).2.2)
  have cancel (r : Icc a b) (x : Space) : r.val • r.val⁻¹ • x=x := by
    rw [smul_smul,mul_inv_cancel₀ (ap.trans_le r.property.1).ne',one_smul]
  obtain ⟨H,_,nh,fix,move,still⟩ := transport_radial_corner_moving_pole
    (N ∘ clip) (F ∘ clip) (G ∘ clip) (N.continuous.comp clip.continuous)
    (F.continuous.comp clip.continuous) (G.continuous.comp clip.continuous)
    (fun r h => (apart _).1 ((smul_right_injective _ (inv_ne_zero (ap.trans_le (clip r).property.1).ne')) h))
    (fun r h => (apart _).2 ((smul_right_injective _ (inv_ne_zero (ap.trans_le (clip r).property.1).ne')) h))
  have outer (x : Space) (outside : ‖x‖≤a ∨ b≤‖x‖) : H x=x := by
    by_cases zero : x=0
    · rw [zero]; exact norm_eq_zero.mp ((nh 0).trans norm_zero)
    let r : Radius := ⟨‖x‖,norm_pos_iff.mpr zero⟩
    have edge : (clip r).val=a ∨ (clip r).val=b := by
      change (projIcc a b ab.le ‖x‖).val=a ∨ _
      rcases outside with low|high
      · exact Or.inl (congrArg Subtype.val (projIcc_of_le_left ab.le low))
      · exact Or.inr (congrArg Subtype.val (projIcc_of_right_le ab.le high))
    have same : F (clip r)=G (clip r) := Subtype.ext (congrArg ((clip r).val⁻¹ • ·) (ends _ edge))
    let u : UnitDir := ⟨‖x‖⁻¹ • x,by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr zero)]⟩
    have eq : r.val • (u:Space)=x := by
      change ‖x‖ • ‖x‖⁻¹ • x=x; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr zero),one_smul]
    simpa only [eq] using! still r same u
  obtain ⟨J,cf,ci,start,stop,_⟩ := ball_motion H nh b (ap.trans ab) (fun x hx => outer x (.inr hx))
  refine ⟨J,cf,ci,start,stop ▸ outer,?_⟩
  intro r
  rw [stop]
  let u : Radius := ⟨r.val,ap.trans_le r.property.1⟩
  have eq : clip u=r := projIcc_val ab.le r
  have h := fix u
  have q := move u
  simp only [Function.comp_apply,eq] at h q
  change H (r.val • r.val⁻¹ • n r)=r.val • r.val⁻¹ • n r at h
  change H (r.val • r.val⁻¹ • f r)=r.val • r.val⁻¹ • g r at q
  simpa only [cancel] using! And.intro h q

end
end Trefoil.SplitBand
