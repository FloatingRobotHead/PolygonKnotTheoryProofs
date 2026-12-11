import TrexagonCompat
import FocusPhysicalCrossingReduction
import MovingFocusRelativeBoundary

namespace Trefoil.MovingFocus.PhysicalCrossing
open Set Filter Metric
open scoped Topology
noncomputable section
open private complex_pair_continuous from FocusPhysicalCrossingReduction

theorem relative_symm {p q P Q : C(Time,ℂ)} {ends : Set Time}
    (relative : Tangle.Relative p q P Q ends) : Tangle.Relative P Q p q ends := by
  obtain ⟨H,level,start,moves,rim,faces⟩ := relative
  refine ⟨H.symm,?_,?_,?_,?_,?_⟩
  · intro v
    rw [←level (H.symm v),H.apply_symm_apply]
  · intro z x
    apply H.injective
    rw [H.apply_symm_apply,start]
  · intro z
    constructor
    · rw [←(moves z).1,H.symm_apply_apply]
    · rw [←(moves z).2,H.symm_apply_apply]
  · intro v x hx
    apply H.injective
    rw [H.apply_symm_apply,rim v x hx]
  · intro z hz t x
    apply H.injective
    rw [H.apply_symm_apply,faces z hz t x]

theorem relative_trans {p q P Q U V : C(Time,ℂ)} {ends : Set Time}
    (first : Tangle.Relative p q P Q ends) (second : Tangle.Relative P Q U V ends) :
    Tangle.Relative p q U V ends := by
  obtain ⟨H,hl,hs,hm,hr,hf⟩ := first
  obtain ⟨J,jl,js,jm,jr,jf⟩ := second
  refine ⟨H.trans J,fun v => (jl (H v)).trans (hl v),?_,?_,?_,?_⟩
  · intro z x
    change J (H ((0,z),x))=((0,z),x)
    rw [hs,js]
  · intro z
    constructor
    · change J (H ((1,z),p z))=((1,z),U z)
      rw [(hm z).1,(jm z).1]
    · change J (H ((1,z),q z))=((1,z),V z)
      rw [(hm z).2,(jm z).2]
  · intro v x hx
    change J (H (v,x))=(v,x)
    rw [hr v x hx,jr v x hx]
  · intro z hz t x
    change J (H ((t,z),x))=((t,z),x)
    rw [hf z hz t x,jf z hz t x]

def longitudinalBox (F : Space ≃L[ℝ] CutPoint) (A : Space)
    (a b : ℝ) (ab : a<b) : (ℝ × ℂ) ≃ₜ Space where
  toFun p := A+F.symm (a+(b-a)*p.1,p.2.im,p.2.re)
  invFun q := let v := F (q-A); ((v.1-a)/(b-a),(⟨v.2.2,v.2.1⟩ : ℂ))
  left_inv p := by
    simp only [add_sub_cancel_left,F.apply_symm_apply]
    apply Prod.ext
    · field_simp [(sub_pos.mpr ab).ne'] <;> ring
    · apply Complex.ext <;> rfl
  right_inv q := by
    have eq : (a+(b-a)*((F (q-A)).1-a)/(b-a),(F (q-A)).2.1,(F (q-A)).2.2)=F (q-A) := by
      apply Prod.ext
      · field_simp [(sub_pos.mpr ab).ne'] <;> ring
      · rfl
    have eq' : (a+(b-a)*(((F (q-A)).1-a)/(b-a)),(F (q-A)).2.1,(F (q-A)).2.2)=F (q-A) := by
      simpa only [mul_div_assoc] using! eq
    simp only [eq',F.symm_apply_apply]
    abel
  continuous_toFun := continuous_const.add (F.symm.continuous.comp (by fun_prop))
  continuous_invFun := by
    have c : Continuous (fun q : Space => F (q-A)) := F.continuous.comp (continuous_id.sub continuous_const)
    exact ((c.fst.sub continuous_const).div_const _).prodMk
      (complex_pair_continuous.comp (c.snd.snd.prodMk c.snd.fst))

theorem longitudinalBox_screen (F : Space ≃L[ℝ] CutPoint) (A : Space)
    (a b : ℝ) (ab : a<b) (p : ℝ × ℂ) :
    F (longitudinalBox F A a b ab p-A)=(a+(b-a)*p.1,p.2.im,p.2.re) := by
  change F ((A+F.symm _)-A)=_
  rw [add_sub_cancel_left,F.apply_symm_apply]

def sourceX (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint) (anchor focus : ℝ) : C(ℝ,ℝ) :=
  ⟨originalScreenX K F anchor focus,continuous_iff_continuousAt.mpr
    (fun s => (originalScreenX_analytic K F anchor focus s).continuousAt)⟩

def sourceY (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint) (anchor focus : ℝ) : C(ℝ,ℝ) :=
  ⟨originalScreenY K F anchor focus,continuous_iff_continuousAt.mpr
    (fun s => (originalScreenY_analytic K F anchor focus s).continuousAt)⟩

def sourceZ (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint) (anchor focus : ℝ) : C(ℝ,ℝ) :=
  ⟨originalScreenZ K F anchor focus,continuous_iff_continuousAt.mpr
    (fun s => (originalScreenZ_analytic K F anchor focus s).continuousAt)⟩

theorem longitudinalBox_source (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor focus r : ℝ) (s : C(Time,ℝ))
    (station : ∀ u, sourceX K F anchor focus (s u)=
      (1-(u:ℝ))*sourceX K F anchor focus (-r)+(u:ℝ)*sourceX K F anchor focus r)
    (gap : sourceX K F anchor focus (-r)<sourceX K F anchor focus r)
    (δ : ℝ) (u : Time) :
    longitudinalBox F (K.curve anchor) (sourceX K F anchor focus (-r))
      (sourceX K F anchor focus r) gap
      ((u:ℝ),sourceGraph (sourceY K F anchor focus) (sourceZ K F anchor focus) s δ u)=
        regularizedOriginalPoint K F focus (s u) (δ*plateauTaper (1/4) u) := by
  have screen :
      F (longitudinalBox F (K.curve anchor) (sourceX K F anchor focus (-r))
        (sourceX K F anchor focus r) gap
        ((u:ℝ),sourceGraph (sourceY K F anchor focus) (sourceZ K F anchor focus) s δ u)-K.curve anchor)=
      F (regularizedOriginalPoint K F focus (s u) (δ*plateauTaper (1/4) u)-K.curve anchor) := by
    rw [longitudinalBox_screen,regularizedOriginalPoint_screen]
    apply Prod.ext
    · change sourceX K F anchor focus (-r)+
        (sourceX K F anchor focus r-sourceX K F anchor focus (-r))*(u:ℝ)=sourceX K F anchor focus (s u)
      rw [station]
      ring
    · rfl
  exact sub_left_injective (F.injective screen)

theorem longitudinalBox_chord (K : AnalyticKnot) (F : Space ≃L[ℝ] CutPoint)
    (anchor focus r : ℝ) (s : C(Time,ℝ))
    (station : ∀ u, sourceX K F anchor focus (s u)=
      (1-(u:ℝ))*sourceX K F anchor focus (-r)+(u:ℝ)*sourceX K F anchor focus r)
    (gap : sourceX K F anchor focus (-r)<sourceX K F anchor focus r)
    (outer d z θ : ℝ) (dn : d≠0)
    (pencil : F (K.curve outer-K.curve anchor)=(d,d*θ,d*z)) (u : Time) :
    longitudinalBox F (K.curve anchor) (sourceX K F anchor focus (-r))
      (sourceX K F anchor focus r) gap
      ((u:ℝ),chordGraph (sourceX K F anchor focus) s (fun _ => z) θ u)=
        edge (K.curve anchor) (K.curve outer) (sourceX K F anchor focus (s u)/d) := by
  let X := sourceX K F anchor focus
  have edgeScreen (w : ℝ) : F (edge (K.curve anchor) (K.curve outer) w-K.curve anchor)=
      w • (d,d*θ,d*z) := by
    rw [show edge (K.curve anchor) (K.curve outer) w-K.curve anchor=
      w • (K.curve outer-K.curve anchor) by unfold edge; module,map_smul,pencil]
  have screen :
      F (longitudinalBox F (K.curve anchor) (X (-r)) (X r) gap
        ((u:ℝ),chordGraph X s (fun _ => z) θ u)-K.curve anchor)=
      F (edge (K.curve anchor) (K.curve outer) (X (s u)/d)-K.curve anchor) := by
    rw [longitudinalBox_screen,edgeScreen]
    apply Prod.ext
    · change X (-r)+(X r-X (-r))*(u:ℝ)=(X (s u)/d)*d
      rw [div_mul_cancel₀ _ dn]
      change X (-r)+(X r-X (-r))*(u:ℝ)=X (s u)
      rw [station]
      ring
    · apply Prod.ext <;> change _=(_/d)*_ <;> dsimp [chordGraph] <;> field_simp [dn] <;> ring
  exact sub_left_injective (F.injective screen)

theorem relative_in_physical_box (box : (ℝ × ℂ) ≃ₜ Space)
    (p q P Q : C(Time,ℂ)) (relative : Tangle.Relative p q P Q {0,1}) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun v : Time × Space => H v.1 v.2) ∧
      Continuous (fun v : Time × Space => (H v.1).symm v.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, (box.symm x).1∉Ioo (0:ℝ) 1 ∨ 1≤‖(box.symm x).2‖ → H t x=x) ∧
      (∀ u : Time, H 1 (box ((u:ℝ),p u))=box ((u:ℝ),P u) ∧
        H 1 (box ((u:ℝ),q u))=box ((u:ℝ),Q u)) ∧
      (∀ t, H t (box (0,p 0))=box (0,p 0) ∧ H t (box (1,p 1))=box (1,p 1) ∧
        H t (box (0,q 0))=box (0,q 0) ∧ H t (box (1,q 1))=box (1,q 1)) := by
  obtain ⟨L,level,start,moves,rim,faces⟩ := relative
  obtain ⟨M,agree⟩ := extend_closed_height_motion L level start rim
    (fun t x => ⟨faces 0 (by simp) t x,faces 1 (by simp) t x⟩) (by norm_num : (0:ℝ)<1)
  let H (t : Time) := box.symm.trans ((M.map t).trans box)
  have fixed (t : Time) (x : Space) (outside : (box.symm x).1∉Ioo (0:ℝ) 1 ∨ 1≤‖(box.symm x).2‖) : H t x=x := by
    change box (M.map t (box.symm x))=x
    rw [M.exterior t (box.symm x) outside,box.apply_symm_apply]
  refine ⟨H,box.continuous.comp (M.continuous_map.comp
    (continuous_fst.prodMk (box.symm.continuous.comp continuous_snd))),
    box.continuous.comp (M.continuous_symm.comp
      (continuous_fst.prodMk (box.symm.continuous.comp continuous_snd))),?_,fixed,?_,?_⟩
  · intro x
    change box (M.map 0 (box.symm x))=x
    rw [M.initial,box.apply_symm_apply]
  · intro u
    have pMove := agree 1 u (p u)
    have qMove := agree 1 u (q u)
    rw [(moves u).1] at pMove
    rw [(moves u).2] at qMove
    simp only [slabPoint,sub_zero,one_mul,zero_add] at pMove qMove
    constructor <;> change box (M.map 1 (box.symm (box _)))=_
    · rw [box.symm_apply_apply,pMove]
    · rw [box.symm_apply_apply,qMove]
  · intro t
    refine ⟨fixed t _ (Or.inl ?_),fixed t _ (Or.inl ?_),fixed t _ (Or.inl ?_),fixed t _ (Or.inl ?_)⟩ <;>
      simp only [box.symm_apply_apply,Prod.fst,mem_Ioo,not_and_or,not_lt] <;> norm_num

end
end Trefoil.MovingFocus.PhysicalCrossing
