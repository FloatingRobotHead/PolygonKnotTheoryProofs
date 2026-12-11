import ClosedVisitModel
import SmoothDeletionDiagram
namespace KnotRemanence.Oriented.PullValue
open Set Filter Topology PolygonRounding
open scoped ContDiff
noncomputable section
variable {I A : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  {P : CyclicPolygon I Point3} {a : I} {N : Point3} {j : Fin 3}

theorem model_of_rounded_cut {B : DiagramData A} (D : PolygonLongCut P a N j)
    (g : P.RegularAxialProjection N j) (hj : N j ≠ 0)
    (M : RoundedClosed P N j a D.cut) (rep : RealizesLongDiagram (D.arc.long D.coneBound) B)
    {K : Curve} (same : SameOrientedType (closedSource 1 0 (framed D M.f)) K) :
    Nonempty (ClosedVisitModel B K) := by
  classical
  obtain ⟨A₀,form,sm,reg,fib,germ⟩ := rounded_flat_cut D M hj
  obtain ⟨_,_,τ,inj,order,pair,sign,complete⟩ := rep
  let F := A₀.curve
  let E := longCutParameters D.arc.radius_gt
  let σ := fun i => (E (τ i)).val
  have sIn (i) : σ i ∈ Ioo (0:ℝ) 1 := (E (τ i)).property
  have sInj : Function.Injective σ := fun _ _ eq => inj (E.injective (Subtype.ext eq))
  have back (i) : E.symm (E (τ i)) = τ i := E.symm_apply_apply _
  have lookup (s t : Ioo (0:ℝ) 1) :
      pullProjection (D.arc.long D.coneBound (E.symm s)) = pullProjection (D.arc.long D.coneBound (E.symm t)) ↔
        pullProjection (F s) = pullProjection (F t) :=
    (D.arc.long_same_projected_pairs D.cone s t).trans (fib s t).symm
  have pairs (i) : pullProjection (F (σ (i,false))) = pullProjection (F (σ (i,true))) := by
    apply (lookup (E (τ (i,false))) (E (τ (i,true)))).mp
    simpa only [back] using pair i
  have atVisit (i : {b : A // B.present b = true}) (e : Bool) :
      ∃ u ∈ P.projectedVisitSet a N, σ (i,e) = u-D.cut := by
    have different := inj.ne (show (i,false) ≠ (i,true) by simp)
    obtain ⟨s,t,hs,ht,es,et⟩ := D.long_collision_visits hj g different (pair i)
    cases e
    · refine ⟨s,hs,?_⟩
      change longCutClock D.arc.radius (τ (i,false)) = _
      rw [←es]; exact longCutParameters_clock _ _
    · refine ⟨t,ht,?_⟩
      change longCutClock D.arc.radius (τ (i,true)) = _
      rw [←et]; exact longCutParameters_clock _ _
  let tan (i) := deriv (pullProjection ∘ F) (σ i)
  have smoothP : ContDiff ℝ ∞ (pullProjection ∘ F) :=
    ((contDiff_pi.mp sm) 0).prodMk ((contDiff_pi.mp sm) 1)
  have localData (i e) :
      D.arc.curve =ᶠ[𝓝 (σ (i,e))] F ∧
      σ (i,e) ∈ Ioo D.arc.radius⁻¹ (1-D.arc.radius⁻¹) := by
    obtain ⟨u,hu,eq⟩ := atVisit i e
    rw [eq]; exact ⟨(germ u hu).symm,D.visits u hu⟩
  have info (i : {b : A // B.present b = true}) :
      pullPlaneDet (tan (i,false)) (tan (i,true)) ≠ 0 ∧
      B.direction i.val = decide (0 < F (σ (i,false)) 2-F (σ (i,true)) 2) ∧
      B.sign i.val = decide (0 < (F (σ (i,false)) 2-F (σ (i,true)) 2) *
        pullPlaneDet (tan (i,false)) (tan (i,true))) := by
    let s := E (τ (i,false))
    let t := E (τ (i,true))
    have st := (fib s t).mp (pairs i)
    have derivs (e : Bool) : HasDerivAt (pullProjection ∘ D.arc.curve) (tan (i,e)) (σ (i,e)) :=
      ((smoothP.differentiable (by simp) _).hasDerivAt).congr_of_eventuallyEq
        ((localData i e).1.fun_comp pullProjection)
    obtain ⟨v,w,hv,hw,hp,hz⟩ := D.arc.long_projected_sign D.cone s t
      (localData i false).2 (localData i true).2 st
      (tan (i,false)) (tan (i,true)) (derivs false).fst (derivs false).snd
      (derivs true).fst (derivs true).snd
    obtain ⟨v',w',hv',hw',tr,dir,sg⟩ := sign i
    have ev : v'=v := hv'.unique (by simpa [s,E] using hv)
    have ew : w'=w := hw'.unique (by simpa [t,E] using hw)
    subst v'; subst w'
    have height (e f : Bool) (hr : pullProjection (D.arc.curve (σ (i,e))) =
        pullProjection (D.arc.curve (σ (i,f)))) :
        D.arc.long D.coneBound (τ (i,e)) 2 < D.arc.long D.coneBound (τ (i,f)) 2 ↔
        F (σ (i,e)) 2 < F (σ (i,f)) 2 := by
      have hh := D.arc.long_same_height_order D.cone (E (τ (i,e))) (E (τ (i,f))) hr
      rw [←(localData i e).1.self_of_nhds,←(localData i f).1.self_of_nhds]
      exact (by simpa only [E,Equiv.symm_apply_apply] using hh)
    have posH := height true false st.symm
    have negH := height false true st
    refine ⟨fun zero => tr (hz.mpr zero),dir.trans (decide_eq_decide.mpr (by simpa only [sub_pos] using posH)),?_⟩
    apply sg.trans (decide_eq_decide.mpr ?_)
    have dn : pullPlaneDet v w < 0 ↔ pullPlaneDet (tan (i,false)) (tan (i,true)) < 0 := by
      rw [lt_iff_le_and_ne,lt_iff_le_and_ne,←not_lt,←not_lt,hp,ne_eq,ne_eq,hz]
    simp only [mul_pos_iff,sub_pos,sub_neg,posH,negH,hp,dn]
  have fzero : F 0 = 0 := A₀.at_zero
  have nonZeroPlane (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : pullProjection (F t) ≠ pullProjection (F 0) := by
    rw [fzero]
    intro eq
    have h₁ := congrArg Prod.fst eq
    have h₂ := congrArg Prod.snd eq
    change F t 0 = 0 at h₁
    change F t 1 = 0 at h₂
    have pos := A₀.offCut t ht
    change 0 < (F t 0)^2+(F t 1)^2 at pos
    simp [h₁,h₂] at pos
  refine ⟨⟨F,?_,sm,reg,σ,fun i => Ioo_subset_Ico_self (sIn i),sInj,
    fun i j => (order i j).trans (longCutClock_strictMono D.arc.radius_gt).lt_iff_lt.symm,
    pairs,fun i => (info i).1,fun i => (info i).2.1,fun i => (info i).2.2,?_,?_,?_⟩⟩
  · intro t; change A₀.curve (t+1) = A₀.curve t
    rw [form]; unfold framed
    rw [← add_assoc, M.periodic]
  · intro s hs t ht ne eq
    have hiS : 0 < s := lt_of_le_of_ne hs.1 (by
      intro h; subst s; exact nonZeroPlane t ⟨lt_of_le_of_ne ht.1 ne,ht.2⟩ eq.symm)
    have hiT : 0 < t := lt_of_le_of_ne ht.1 (by
      intro h; subst t; exact nonZeroPlane s ⟨hiS,hs.2⟩ eq)
    let s' : Ioo (0:ℝ) 1 := ⟨s,hiS,hs.2⟩
    let t' : Ioo (0:ℝ) 1 := ⟨t,hiT,ht.2⟩
    obtain ⟨i,e,h,k⟩ := complete (E.symm s') (E.symm t')
      (E.symm.injective.ne (fun he => ne (congrArg Subtype.val he))) ((lookup s' t').mpr eq)
    exact ⟨i,e,congrArg Subtype.val ((E.apply_symm_apply s').symm.trans (congrArg E h)),
      congrArg Subtype.val ((E.apply_symm_apply t').symm.trans (congrArg E k))⟩
  · intro s hs t ht eq
    by_cases z : s=0
    · subst s; by_contra h; exact nonZeroPlane t ⟨lt_of_le_of_ne ht.1 h,ht.2⟩ (congrArg pullProjection eq.symm)
    · by_cases z' : t=0
      · subst t; exact False.elim (nonZeroPlane s ⟨lt_of_le_of_ne hs.1 (Ne.symm z),hs.2⟩ (congrArg pullProjection eq))
      · exact A₀.injectiveOn ⟨lt_of_le_of_ne hs.1 (Ne.symm z),hs.2⟩
          ⟨lt_of_le_of_ne ht.1 (Ne.symm z'),ht.2⟩ eq
  · simpa [F,form] using same
end
end KnotRemanence.Oriented.PullValue
