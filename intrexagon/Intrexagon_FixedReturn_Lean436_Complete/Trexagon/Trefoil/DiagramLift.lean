import TrexagonCompat
import Trefoil.Ambient
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Trefoil.Diagram
open Set Topology
abbrev Plane := ℝ × ℝ

def planar (x : Space) : Plane := (x 0,x 1)
def liftPoint (p : Plane) (h : ℝ) : Space := !₂[p.1,p.2,h]

private theorem continuous_planar : Continuous planar := by unfold planar; fun_prop

private theorem vertical_motion (L B : C(Plane,ℝ)) (S : Set Space) :
    AmbientIsotopic S ((fun x => liftPoint (planar x) (Real.exp (L (planar x))*x 2+B (planar x))) '' S) := by
  let F (t : Time) (x : Space) := liftPoint (planar x)
    (Real.exp (t.val*L (planar x))*x 2+t.val*B (planar x))
  let G (t : Time) (x : Space) := liftPoint (planar x)
    ((x 2-t.val*B (planar x))/Real.exp (t.val*L (planar x)))
  have ch : Continuous (fun z : Time × Space => planar z.2) := continuous_planar.comp continuous_snd
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k
    fin_cases k <;> simp [F,liftPoint,Function.comp_def] <;> fun_prop
  have cg : Continuous (fun z : Time × Space => G z.1 z.2) := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro k
    fin_cases k <;> simp [G,liftPoint,Function.comp_def] <;> fun_prop (disch := intro; positivity)
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t
    invFun := G t
    left_inv := fun x => by
      ext i; fin_cases i <;> simp [F,G,liftPoint,planar,Real.exp_ne_zero]
    right_inv := fun x => by
      ext i; fin_cases i <;> simp [F,G,liftPoint,planar,Real.exp_ne_zero]
      field_simp [Real.exp_ne_zero] <;> ring
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,cf,cg,?_,?_⟩
  · intro x; change F _ x = x; ext i; fin_cases i <;> simp [F,planar,liftPoint]
  · apply congrArg (fun f : Space → Space => f '' S)
    funext x; change F _ x = _; simp [F]

theorem lift_same_diagram {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (p : C(X,Plane)) (h k : C(X,ℝ)) (sites : Finset Plane)
    (unique : ∀ u v, p u = p v → p u ∉ sites → u = v)
    (cross : ∀ b : (sites : Set Plane), ∃ i j, h i<h j ∧ k i<k j ∧
      ∀ u, p u=b.val → u=i ∨ u=j) :
    AmbientIsotopic (range (fun u => liftPoint (p u) (h u)))
      (range (fun u => liftPoint (p u) (k u))) := by
  classical
  choose lo hi oh ok covers using cross
  let ratio (b : (sites : Set Plane)) := (k (hi b)-k (lo b))/(h (hi b)-h (lo b))
  have pos (b) : 0 < ratio b := div_pos (sub_pos.mpr (ok b)) (sub_pos.mpr (oh b))
  let ell : C((sites : Set Plane),ℝ) := ⟨fun b => Real.log (ratio b),continuous_of_discreteTopology⟩
  obtain ⟨L,hL⟩ := ell.exists_restrict_eq sites.finite_toSet.isClosed
  have scale (b : (sites : Set Plane)) : Real.exp (L b.val) = ratio b := by
    have e := DFunLike.congr_fun hL b
    change L b.val = Real.log (ratio b) at e
    rw [e,Real.exp_log (pos b)]
  let residual : C(X,ℝ) := ⟨fun u => k u-Real.exp (L (p u))*h u,by fun_prop⟩
  let pr : C(X,range p) := ⟨Set.rangeFactorization p,p.continuous.subtype_mk _⟩
  have fact : Function.FactorsThrough residual pr := by
    intro u v eq
    have same : p u=p v := congrArg Subtype.val eq
    by_cases inSites : p u ∈ sites
    · let b : (sites : Set Plane) := ⟨p u,inSites⟩
      have uval : p u = b.val := rfl
      have vval : p v = b.val := same.symm
      have e : k (hi b)-k (lo b) = ratio b*(h (hi b)-h (lo b)) := by
        simp [ratio,(sub_pos.mpr (oh b)).ne']
      change k u-Real.exp (L (p u))*h u=k v-Real.exp (L (p v))*h v
      rw [uval,vval,scale b]
      rcases covers b u uval with U|U <;> rcases covers b v vval with V|V <;> rw [U,V] <;> linarith
    · exact congrArg _ (unique u v same inSites)
  have quot : IsQuotientMap pr := IsQuotientMap.of_surjective_continuous
    (by rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩) pr.continuous
  let res := quot.lift residual fact
  obtain ⟨B,hB⟩ := res.exists_restrict_eq (isCompact_range p.continuous).isClosed
  have values (u : X) : B (p u) = residual u := by
    exact (DFunLike.congr_fun hB (pr u)).trans (DFunLike.congr_fun (quot.lift_comp residual fact) u)
  have iso := vertical_motion L B (range (fun u => liftPoint (p u) (h u)))
  rw [← range_comp] at iso
  convert! iso using 1
  apply congrArg range
  funext u
  simp [Function.comp_def,liftPoint,planar,values,residual]

end Trefoil.Diagram
