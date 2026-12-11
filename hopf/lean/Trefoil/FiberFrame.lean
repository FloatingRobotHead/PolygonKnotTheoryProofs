import TrexagonCompat
import Trefoil.Cap
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Trefoil.Planar
open Set
noncomputable def side : Space →L[ℝ] ℂ :=
  (EuclideanSpace.proj 1).smulRight (1:ℂ)+(EuclideanSpace.proj 2).smulRight Complex.I
@[simp] theorem side_re (x : Space) : (side x).re=x 1 := by simp [side,Complex.real_smul,Complex.mul_re]
@[simp] theorem side_im (x : Space) : (side x).im=x 2 := by simp [side,Complex.real_smul,Complex.mul_im]
def pack (a : ℝ) (z : ℂ) : Space := !₂[a,z.re,z.im]
@[simp] theorem pack_zero (a : ℝ) (z : ℂ) : pack a z 0=a := rfl
@[simp] theorem pack_one (a : ℝ) (z : ℂ) : pack a z 1=z.re := rfl
@[simp] theorem pack_two (a : ℝ) (z : ℂ) : pack a z 2=z.im := rfl
@[simp] theorem side_pack (a : ℝ) (z : ℂ) : side (pack a z)=z := by apply Complex.ext <;> simp [pack]
@[simp] theorem pack_parts (x : Space) : pack (x 0) (side x)=x := by ext i;fin_cases i <;> simp [pack]
theorem continuous_pack {B : Type*} [TopologicalSpace B] {a : B → ℝ} {z : B → ℂ} (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => pack (a x) (z x)) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi;intro i;fin_cases i
  · exact ha
  · exact Complex.continuous_re.comp hz
  · exact Complex.continuous_im.comp hz

theorem height_shear (B : C(Diagram.Plane,ℝ)) (S : Set Space) :
    AmbientIsotopic S ((fun x : Space => pack (x 0+B (x 1,x 2)) (side x)) '' S) := by
  let f (t : ℝ) (x : Space) := pack (x 0+t*B (x 1,x 2)) (side x)
  have c (r : Time → ℝ) (cr : Continuous r) : Continuous (fun p : Time × Space => f (r p.1) p.2) := by
    apply continuous_pack _ (side.continuous.comp continuous_snd)
    fun_prop
  have cf := c _ continuous_subtype_val
  have ci := c _ continuous_subtype_val.neg
  have undo (t : ℝ) (x : Space) : f (-t) (f t x)=x := by
    simp [f]
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := f t.val,invFun := f (-t.val),left_inv := undo _,right_inv := fun x => by simpa using! undo (-t.val) x
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,ci,fun x => by change f 0 x=x;simp [f],?_⟩
  change f 1 '' S=_;simp [f]

theorem frame_motion (m : C(ℝ,ℂ)) (nz : ∀ s, m s≠0) (S : Set Space) :
    AmbientIsotopic S ((fun x : Space => pack (x 0) (m (x 0)*side x)) '' S) := by
  let g (t : Time) (s : ℝ) := Complex.exp ((t.val:ℂ)*Complex.log (m 0)) * (m (t.val*s)/m 0)
  have nonzero (t s) : g t s≠0 := mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero (nz _) (nz _))
  have cg : Continuous (fun p : Time × Space => g p.1 (p.2 0)) := by dsimp [g];fun_prop (disch := exact nz 0)
  let f (t : Time) (x : Space) := pack (x 0) (g t (x 0)*side x)
  let inv (t : Time) (x : Space) := pack (x 0) ((g t (x 0))⁻¹*side x)
  have cf : Continuous (fun p : Time × Space => f p.1 p.2) := continuous_pack
    ((EuclideanSpace.proj 0).continuous.comp continuous_snd) (cg.mul (side.continuous.comp continuous_snd))
  have ci : Continuous (fun p : Time × Space => inv p.1 p.2) := continuous_pack
    ((EuclideanSpace.proj 0).continuous.comp continuous_snd) ((cg.inv₀ (fun p => nonzero _ _)).mul (side.continuous.comp continuous_snd))
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := f t,invFun := inv t
    left_inv := fun x => by simp [f,inv,←mul_assoc,nonzero]
    right_inv := fun x => by simp [f,inv,←mul_assoc,nonzero]
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,ci,fun x => by change f 0 x=x;simp [f,g,nz],?_⟩
  change f 1 '' S=_
  apply congrArg (fun k : Space → Space => k '' S)
  funext x
  simp [f,g,Complex.exp_log (nz 0),nz,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
end Trefoil.Planar
