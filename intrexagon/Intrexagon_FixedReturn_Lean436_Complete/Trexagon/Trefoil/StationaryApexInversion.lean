import TrexagonCompat
import Trefoil.FavorableFocalTemplate
import StationaryInteriorInversions

namespace Trefoil.Cone
open Set
open FocusCases (favorableTemplate favorable_template_certified)
open private sampleL sampleL_point sampleA_point signed sample_order bound_level
  from StationaryConeInversions
noncomputable section

private theorem stationary_favorable_row {K : AnalyticKnot} (P : RailPlacement) (m : Bool) {b : ℝ}
    (hb : b∈Ioo (0:ℝ) 2) {α γ β δ : ℝ}
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α (P.X 0) (P.X 2)) (C : ApexHit K γ (P.X 2))
    (B : LateralHit K β (P.X b) (P.X 2)) (D : LateralHit K δ (P.X 3) (P.X 2))
    (cdir : 0<C.vertical 0) (adir : signed m (A.velocity 0)<0) :
    HasTrefoilHexagon K := by
  let w : Fin 6 → MarkSample K :=
    ![sampleL P m A 12,sampleL P m A (-8),P.sampleA 2 (-15*(2-b)) C,
      P.sampleA 2 (15*(2-b)) C,sampleL P m B 0,sampleL P m D (b-8)]
  have slab : ∀ i, (favorableTemplate b i).1∈Icc (0:ℝ) 3 := by
    intro i; fin_cases i <;> first | exact bound_level hb | norm_num [favorableTemplate]
  have hp : (2:ℝ)∈Icc 0 3 := by constructor <;> norm_num
  have z0 : (0:ℝ)∈Icc 0 3 := by constructor <;> norm_num
  have z3 : (3:ℝ)∈Icc 0 3 := by constructor <;> norm_num
  have pts (i : Fin 6) : (w i).point=flipY m (P.map 2 (favorableTemplate b i)) := by
    fin_cases i
    · have h := sampleL_point P m A 12 hp z0 (by norm_num)
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [favorableTemplate])
    · have h := sampleL_point P m A (-8) hp z0 (by norm_num)
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [favorableTemplate])
    · exact sampleA_point P m C (-15*(2-b)) hp
    · exact sampleA_point P m C (15*(2-b)) hp
    · have h := sampleL_point P m B 0 hp (bound_level hb) hb.2.ne'
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); simp [favorableTemplate])
    · have h := sampleL_point P m D (b-8) hp z3 (by norm_num)
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [favorableTemplate] <;> ring)
  obtain ⟨gp,typed⟩ := favorable_template_certified hb
  obtain ⟨proj,iso⟩ := perspective_type gp P.positive (div_pos (P.slab 2 hp) P.positive)
    (fun i => P.slab _ (slab i))
  obtain ⟨g,hand,target⟩ := flipY_target proj (iso.symm.trans typed) m
  have eq : (fun i => (w i).point)=flipY m ∘ P.map 2 ∘ favorableTemplate b := funext pts
  apply hexagon_of_mark_samples w _ _ (eq.symm ▸ g)
    (show AmbientIsotopic _ (torusTrefoil hand) from by
      change AmbientIsotopic (range (polygonMap (toSpace ∘ (fun i => (w i).point)))) _
      rw [eq]; exact target)
  · have times : (fun i => (w i).time)=![α,α,γ,γ,β,δ] := by funext i; fin_cases i <;> rfl
    have first : (w 0).shift<(w 1).shift := by
      apply sample_order m (P.slab 0 z0) A.transverse
      linarith only [adir]
    have focus : (w 2).shift<(w 3).shift := by
      apply (div_lt_div_iff_of_pos_right cdir).mpr
      apply (div_lt_div_iff_of_pos_right P.positive).mpr
      linarith only [hb.2]
    intro i j lt
    by_cases a : i=0 ∧ j=1
    · obtain ⟨rfl,rfl⟩ := a; exact .inr ⟨rfl,rfl,first⟩
    by_cases c : i=2 ∧ j=3
    · obtain ⟨rfl,rfl⟩ := c; exact .inr ⟨rfl,rfl,focus⟩
    left
    change (fun i => (w i).time) i < (fun i => (w i).time) j
    rw [times]
    fin_cases i <;> fin_cases j <;> first
      | exact False.elim (a ⟨rfl,rfl⟩)
      | exact False.elim (c ⟨rfl,rfl⟩)
      | (norm_num at * <;> linarith only [ac,cb,bd])
  · exact span

theorem stationary_interior_inversion_any {K : AnalyticKnot} {xB xC xD α γ β δ : ℝ}
    (hB : 0<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α 0 xC) (C : ApexHit K γ xC)
    (B : LateralHit K β xB xC) (D : LateralHit K δ xD xC) :
    HasTrefoilHexagon K := by
  rcases lt_or_gt_of_ne C.exits with adverse|favorable
  · exact stationary_interior_inversion hB hBC hCD ac cb bd span A C B D adverse
  obtain ⟨P,b,hb,xb,xc,xd⟩ := RailPlacement.exists_for hB hBC hCD
  subst xB; subst xC; subst xD
  let anchor : LateralHit K α (P.X 0) (P.X 2) := P.zero.symm ▸ A
  let m := decide (0<anchor.velocity 0)
  have neg : signed m (anchor.velocity 0)<0 := by
    rcases lt_or_gt_of_ne anchor.transverse with h|h
    · simp [signed,m,h,not_lt.mpr h.le]
    · simp [signed,m,h]
  exact stationary_favorable_row P m hb ac cb bd span anchor C B D favorable neg

theorem stationary_interior_inversion_lower_any {K : AnalyticKnot} {xB xC xD α γ β δ : ℝ}
    (hB : 0<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α 0 xB) (C : LateralHit K γ xC xB)
    (B : ApexHit K β xB) (D : LateralHit K δ xD xB) : HasTrefoilHexagon K := by
  have A' : LateralHit (reverseCone K xD) (-δ) 0 (xD-xB) := by simpa using! D.reversed xD
  have D' : LateralHit (reverseCone K xD) (-α) xD (xD-xB) := by simpa using! A.reversed xD
  apply reverseCone_trexagon (d:=xD)
  exact stationary_interior_inversion_any (by linarith) (by linarith) (by linarith)
    (neg_lt_neg bd) (neg_lt_neg cb) (neg_lt_neg ac) (by linarith)
    A' (B.reversed xD) (C.reversed xD) D'

end
end Trefoil.Cone
