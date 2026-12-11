import TrexagonCompat
import StationaryConeReference
import ConeSpacingCoordinates
import FocusCasesSampling

namespace Trefoil.FocusCases
open Set Cone

noncomputable section

private noncomputable def signed (m : Bool) (u : ℝ) := if m then -u else u

private theorem sample_order {k v x y : ℝ} (m : Bool) (k0 : 0<k) (v0 : v≠0)
    (direction : 0 < (y-x)*signed m v) :
    (signed m x/k)/v < (signed m y/k)/v := by
  have eq (w : ℝ) : signed m w/k/v = (w*signed m v)/(k*v^2) := by
    cases m <;> simp [signed] <;> field_simp <;> ring
  rw [eq,eq]
  apply (div_lt_div_iff_of_pos_right (mul_pos k0 (sq_pos_of_ne_zero v0))).mpr
  linarith only [direction]

private noncomputable def sampleL {K : AnalyticKnot} (P : RailPlacement) (m : Bool) {p x τ : ℝ}
    (G : LateralHit K τ (P.X x) (P.X p)) (y : ℝ) :=
  FocalSample.lateral G (P.Y x (signed m y))

private noncomputable def sampleF {K : AnalyticKnot} (P : RailPlacement) (p z : ℝ)
    {τ : ℝ} (G : FocalHit K τ (P.X p)) : FocalSample K :=
  .focus G (P.Z p z)

private theorem sampleL_point {K : AnalyticKnot} (P : RailPlacement) (m : Bool)
    {p x τ : ℝ} (G : LateralHit K τ (P.X x) (P.X p)) (y : ℝ)
    (hp : p∈Icc (0:ℝ) 3) (hx : x∈Icc (0:ℝ) 3) (different : p≠x) :
    (sampleL P m G y).point = flipY m (P.map p (x,y,y^2/(p-x))) := by
  change (P.sampleL p x (signed m y) G).point = _
  rw [P.pointL _ hp hx different]
  cases m <;> simp [flipY,signed,RailPlacement.map,perspective] <;> ring

private theorem sampleF_point {K : AnalyticKnot} (P : RailPlacement) (m : Bool)
    {p τ : ℝ} (G : FocalHit K τ (P.X p)) (z : ℝ) (hp : p∈Icc (0:ℝ) 3) :
    (sampleF P p z G).point = flipY m (P.map p (p,0,z)) := by
  have eq : (sampleF P p z G).point = P.map p (p,0,z) := by
    dsimp [sampleF,FocalSample.point,RailPlacement.X,RailPlacement.Z,
      RailPlacement.map,perspective,RailPlacement.den]
    have h := (P.slab p hp).ne'
    simp only [zero_div]; congr 2
    field_simp [P.positive.ne',h] <;> ring
  rw [eq]
  cases m <;> simp [flipY,RailPlacement.map,perspective]

private theorem apply_row {K : AnalyticKnot} (s : Fin 6 → FocalSample K)
    (P : RailPlacement) (p : ℝ) (v : Fin 6 → Point) (m : Bool)
    (model : MatchesCone v) (pIn : p∈Icc (0:ℝ) 3) (vs : ∀ i, (v i).1 ∈ Icc (0:ℝ) 3)
    (points : ∀ i, (s i).point=flipY m (P.map p (v i)))
    {a c b d : ℝ} (ac : a<c) (cb : c<b) (bd : b<d) (span : d<a+1)
    (times : (fun i => (s i).time) = ![a,c,c,b,b,d])
    (q12 : (s 1).power=(s 2).power) (q34 : (s 3).power=(s 4).power)
    (s12 : (s 1).shift<(s 2).shift) (s34 : (s 3).shift<(s 4).shift) :
    HasTrefoilHexagon K := by
  obtain ⟨gp,iso⟩ := perspective_type model.model.1 P.positive
    (div_pos (P.slab p pIn) P.positive) (fun i => P.slab _ (vs i))
  have target := flipY_target gp (iso.symm.trans (matchesCone_is_torus_trefoil model)) m
  obtain ⟨n,knot⟩ := target.2
  have pointEq : (fun i => (s i).point) = flipY m ∘ P.map p ∘ v := funext points
  apply hexagon_of_focal_samples s _ _ (pointEq.symm ▸ target.1)
      (show AmbientIsotopic _ (torusTrefoil n) from by
        change AmbientIsotopic (range (polygonMap (toSpace ∘ (fun i => (s i).point)))) _
        rw [pointEq]; exact knot)
  · intro i j lt
    by_cases same12 : i=1 ∧ j=2
    · obtain ⟨rfl,rfl⟩ := same12
      exact Or.inr ⟨(congrFun times 1).trans (congrFun times 2).symm,q12,s12⟩
    by_cases same34 : i=3 ∧ j=4
    · obtain ⟨rfl,rfl⟩ := same34
      exact Or.inr ⟨(congrFun times 3).trans (congrFun times 4).symm,q34,s34⟩
    left
    change (fun i => (s i).time) i < (fun i => (s i).time) j
    rw [times]
    fin_cases i <;> fin_cases j <;>
      first
      | exact False.elim (same12 ⟨rfl, rfl⟩)
      | exact False.elim (same34 ⟨rfl, rfl⟩)
      | (norm_num at * <;> linarith only [ac, cb, bd])
  · exact (congrFun times 5).symm ▸ (congrFun times 0).symm ▸ span

private theorem bound_level {b : ℝ} (hb : b∈Ioo (0:ℝ) 2) :
    b∈Icc (0:ℝ) 3 := ⟨hb.1.le,by linarith [hb.2]⟩

private theorem row1 {K : AnalyticKnot} (P : RailPlacement) (m : Bool) {b : ℝ}
    (hb : b∈Ioo (0:ℝ) 2) {α γ β δ : ℝ}
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α (P.X 0) (P.X 3))
    (C : LateralHit K γ (P.X 2) (P.X 3))
    (B : LateralHit K β (P.X b) (P.X 3))
    (D : FocalHit K δ (P.X 3))
    (cdir : signed m (C.velocity 0) < 0)
    (bdir : signed m (B.velocity 0) < 0) :
    HasTrefoilHexagon K := by
  let w : Fin 6 → FocalSample K :=
    ![sampleL P m A (0), sampleL P m C (-4), sampleL P m C (-9),
      sampleL P m B (0), sampleL P m B (-4), sampleF P 3 (55) D]
  have slab : ∀ i, (outer₁ b i).1 ∈ Icc (0:ℝ) 3 := by
    intro i; fin_cases i <;> first | exact bound_level hb | norm_num [outer₁]
  have pts (i : Fin 6) : (w i).point=flipY m (P.map 3 (outer₁ b i)) := by
    fin_cases i
    · have h := sampleL_point P m A (0) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₁] <;> ring)
    · have h := sampleL_point P m C (-4) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₁] <;> ring)
    · have h := sampleL_point P m C (-9) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₁] <;> ring)
    · have h := sampleL_point P m B (0) (by constructor <;> norm_num)
        (bound_level hb) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₁] <;> ring)
    · have h := sampleL_point P m B (-4) (by constructor <;> norm_num)
        (bound_level hb) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₁] <;> ring)
    · exact sampleF_point P m D (55) (by constructor <;> norm_num)
  apply apply_row w P 3 (outer₁ b) m ⟨b,hb,Or.inl rfl⟩
    (by constructor <;> norm_num) slab pts ac cb bd span (by funext i; fin_cases i <;> rfl) rfl rfl
  · apply sample_order m (P.slab 2 (by constructor <;> norm_num)) C.transverse
    linarith only [cdir]
  · apply sample_order m (P.slab b (bound_level hb)) B.transverse
    linarith only [bdir]

private theorem row2 {K : AnalyticKnot} (P : RailPlacement) (m : Bool) {b : ℝ}
    (hb : b∈Ioo (0:ℝ) 2) {α γ β δ : ℝ}
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α (P.X 0) (P.X 3))
    (C : LateralHit K γ (P.X 2) (P.X 3))
    (B : LateralHit K β (P.X b) (P.X 3))
    (D : FocalHit K δ (P.X 3))
    (cdir : signed m (C.velocity 0) < 0)
    (bdir : 0 < signed m (B.velocity 0)) :
    HasTrefoilHexagon K := by
  let w : Fin 6 → FocalSample K :=
    ![sampleL P m A (0), sampleL P m C (2), sampleL P m C (-5),
      sampleL P m B (0), sampleL P m B (7), sampleF P 3 (4) D]
  have slab : ∀ i, (outer₂ b i).1 ∈ Icc (0:ℝ) 3 := by
    intro i; fin_cases i <;> first | exact bound_level hb | norm_num [outer₂]
  have pts (i : Fin 6) : (w i).point=flipY m (P.map 3 (outer₂ b i)) := by
    fin_cases i
    · have h := sampleL_point P m A (0) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₂] <;> ring)
    · have h := sampleL_point P m C (2) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₂] <;> ring)
    · have h := sampleL_point P m C (-5) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₂] <;> ring)
    · have h := sampleL_point P m B (0) (by constructor <;> norm_num)
        (bound_level hb) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₂] <;> ring)
    · have h := sampleL_point P m B (7) (by constructor <;> norm_num)
        (bound_level hb) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 3); norm_num [outer₂] <;> ring)
    · exact sampleF_point P m D (4) (by constructor <;> norm_num)
  apply apply_row w P 3 (outer₂ b) m ⟨b,hb,Or.inr (Or.inl rfl)⟩
    (by constructor <;> norm_num) slab pts ac cb bd span (by funext i; fin_cases i <;> rfl) rfl rfl
  · apply sample_order m (P.slab 2 (by constructor <;> norm_num)) C.transverse
    linarith only [cdir]
  · apply sample_order m (P.slab b (bound_level hb)) B.transverse
    linarith only [bdir]

private theorem row3 {K : AnalyticKnot} (P : RailPlacement) (m : Bool) {b : ℝ}
    (hb : b∈Ioo (0:ℝ) 2) {α γ β δ : ℝ}
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α (P.X 0) (P.X 2))
    (C : FocalHit K γ (P.X 2))
    (B : LateralHit K β (P.X b) (P.X 2))
    (D : LateralHit K δ (P.X 3) (P.X 2))
    (cdir : C.vertical 0 < 0)
    (bdir : 0 < signed m (B.velocity 0)) :
    HasTrefoilHexagon K := by
  let w : Fin 6 → FocalSample K :=
    ![sampleL P m A (-12), sampleF P 2 (0) C, sampleF P 2 (-25) C,
      sampleL P m B (12*b-24), sampleL P m B (10-5*b), sampleL P m D (-6)]
  have slab : ∀ i, (Cone.inner b i).1 ∈ Icc (0:ℝ) 3 := by
    intro i; fin_cases i <;> first | exact bound_level hb | norm_num [Cone.inner]
  have pts (i : Fin 6) : (w i).point=flipY m (P.map 2 (Cone.inner b i)) := by
    fin_cases i
    · have h := sampleL_point P m A (-12) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [Cone.inner] <;> field_simp [sub_ne_zero.mpr hb.2.ne'] <;> ring)
    · exact sampleF_point P m C (0) (by constructor <;> norm_num)
    · exact sampleF_point P m C (-25) (by constructor <;> norm_num)
    · have h := sampleL_point P m B (12*b-24) (by constructor <;> norm_num)
        (bound_level hb) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [Cone.inner] <;> field_simp [sub_ne_zero.mpr hb.2.ne'] <;> ring)
    · have h := sampleL_point P m B (10-5*b) (by constructor <;> norm_num)
        (bound_level hb) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [Cone.inner] <;> field_simp [sub_ne_zero.mpr hb.2.ne'] <;> ring)
    · have h := sampleL_point P m D (-6) (by constructor <;> norm_num)
        (by constructor <;> norm_num) (by linarith [hb.2])
      convert! h using 2 <;> first | rfl | (apply congrArg (P.map 2); norm_num [Cone.inner] <;> field_simp [sub_ne_zero.mpr hb.2.ne'] <;> ring)
  apply apply_row w P 2 (Cone.inner b) m ⟨b,hb,Or.inr (Or.inr rfl)⟩
    (by constructor <;> norm_num) slab pts ac cb bd span (by funext i; fin_cases i <;> rfl) rfl rfl
  · change cubeRoot ((0/P.k)/C.vertical 0) < cubeRoot ((-25/P.k)/C.vertical 0)
    apply cubeRoot_strictMono
    simpa using! div_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by norm_num : (-25:ℝ)<0) P.positive) cdir
  · apply sample_order m (P.slab b (bound_level hb)) B.transverse
    apply mul_pos _ bdir
    linarith [hb.2]

theorem focal_endpoint_inversion {K : AnalyticKnot} {xB xC xD α γ β δ : ℝ}
    (hB : 0<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α 0 xD) (C : LateralHit K γ xC xD)
    (B : LateralHit K β xB xD) (D : FocalHit K δ xD) : HasTrefoilHexagon K := by
  obtain ⟨P,b,hb,xb,xc,xd⟩ := RailPlacement.exists_for hB hBC hCD
  subst xB; subst xC; subst xD
  have A' : LateralHit K α (P.X 0) (P.X 3) := P.zero.symm ▸ A
  let m := decide (0<C.velocity 0)
  have neg : signed m (C.velocity 0)<0 := by
    rcases lt_or_gt_of_ne C.transverse with h | h
    · simp [signed, m, h, not_lt.mpr h.le]
    · simp [signed, m, h]
  rcases lt_or_gt_of_ne (show signed m (B.velocity 0) ≠ 0 by
    cases m <;> simpa [signed] using! B.transverse) with hn|hp
  · exact row1 P m hb ac cb bd span A' C B D neg hn
  · exact row2 P m hb ac cb bd span A' C B D neg hp

theorem focal_interior_inversion {K : AnalyticKnot} {xB xC xD α γ β δ : ℝ}
    (hB : 0<xB) (hBC : xB<xC) (hCD : xC<xD)
    (ac : α<γ) (cb : γ<β) (bd : β<δ) (span : δ<α+1)
    (A : LateralHit K α 0 xC) (C : FocalHit K γ xC)
    (B : LateralHit K β xB xC) (D : LateralHit K δ xD xC)
    (adverse : C.vertical 0<0) : HasTrefoilHexagon K := by
  obtain ⟨P,b,hb,xb,xc,xd⟩ := RailPlacement.exists_for hB hBC hCD
  subst xB; subst xC; subst xD
  have A' : LateralHit K α (P.X 0) (P.X 2) := P.zero.symm ▸ A
  let m := decide (B.velocity 0<0)
  have pos : 0<signed m (B.velocity 0) := by
    rcases lt_or_gt_of_ne B.transverse with h | h
    · simp [signed, m, h]
    · simp [signed, m, h, not_lt.mpr h.le]
  exact row3 P m hb ac cb bd span A' C B D adverse pos

end
end Trefoil.FocusCases
