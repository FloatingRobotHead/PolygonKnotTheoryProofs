import TrexagonCompat
import RegularEndpointNormalization
import Trefoil.ContactWinding
import Mathlib.Topology.TietzeExtension

namespace Trefoil.Tangle
open Set
open scoped Topology
noncomputable section

theorem slit_closed_repair {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {C : Set X} (closed : IsClosed C) (f : C(X,ℂ))
    (rotation : ℂ) (rotation_ne : rotation ≠ 0)
    (slit : ∀ v ∈ C, rotation*f v ∈ Complex.slitPlane) :
    ∃ g : C(X,ℂ), (∀ v, g v ≠ 0) ∧ EqOn g f C := by
  let logOn : C(C,ℂ) := ⟨fun v => Complex.log (rotation*f v),
    (continuous_const.mul (f.continuous.comp continuous_subtype_val)).clog
      (fun v => slit v v.property)⟩
  let realPart : C(C,ℝ) := ⟨fun v => (logOn v).re,Complex.continuous_re.comp logOn.continuous⟩
  let imaginaryPart : C(C,ℝ) := ⟨fun v => (logOn v).im,Complex.continuous_im.comp logOn.continuous⟩
  obtain ⟨R,hR⟩ := ContinuousMap.exists_restrict_eq closed realPart
  obtain ⟨I,hI⟩ := ContinuousMap.exists_restrict_eq closed imaginaryPart
  let lift : C(X,ℂ) := ⟨fun v => ⟨R v,I v⟩,by
    change Continuous (Complex.equivRealProdCLM.symm ∘ fun v => (R v,I v))
    exact Complex.equivRealProdCLM.symm.continuous.comp (R.continuous.prodMk I.continuous)⟩
  let g : C(X,ℂ) := ⟨fun v => Complex.exp (lift v)/rotation,by fun_prop⟩
  refine ⟨g,fun v => div_ne_zero (Complex.exp_ne_zero _) rotation_ne,?_⟩
  intro v hv
  have value : lift v=Complex.log (rotation*f v) := by
    apply Complex.ext
    · exact DFunLike.congr_fun hR ⟨v,hv⟩
    · exact DFunLike.congr_fun hI ⟨v,hv⟩
  change Complex.exp (lift v)/rotation=f v
  rw [value,Complex.exp_log (Complex.slitPlane_ne_zero (slit v hv)),mul_div_cancel_left₀ _ rotation_ne]

theorem slit_boundary_pair_motion (p q : C(Time × Time,ℂ))
    (insideP : ∀ v, ‖p v‖ < 1) (insideQ : ∀ v ∈ boxBoundary, ‖q v‖ < 1)
    (rotation : ℂ) (rotation_ne : rotation ≠ 0)
    (slit : ∀ v ∈ boxBoundary, rotation*(q v-p v) ∈ Complex.slitPlane) :
    ∃ Q : C(Time × Time,ℂ), EqOn Q q boxBoundary ∧
      (∀ v, p v ≠ Q v ∧ ‖Q v‖ < 1) ∧
      ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
        (∀ v, (H v).1=v.1) ∧ (∀ z w, H ((0,z),w)=((0,z),w)) ∧
        (∀ t z, H ((t,z),p (0,z))=((t,z),p (t,z)) ∧
          H ((t,z),q (0,z))=((t,z),Q (t,z))) ∧
        (∀ v w, 1 ≤ ‖w‖ → H (v,w)=(v,w)) ∧
        (∀ z, (z=0 ∨ z=1) → (∀ t, p (t,z)=p (0,z) ∧ q (t,z)=q (0,z)) →
          ∀ t w, H ((t,z),w)=((t,z),w)) := by
  have closed : IsClosed boxBoundary :=
    (isClosed_eq continuous_fst continuous_const).union
      ((isClosed_eq continuous_fst continuous_const).union
        ((isClosed_eq continuous_snd continuous_const).union
          (isClosed_eq continuous_snd continuous_const)))
  obtain ⟨g,nonzero,trace⟩ := slit_closed_repair closed (q-p) rotation rotation_ne slit
  exact repaired_pair_motion p q g insideP insideQ nonzero trace

end
end Trefoil.Tangle
