import ActualStrip
namespace KnotRemanence.MarkedPlane
open Set Filter Topology
noncomputable section
abbrev PlaneMap := ProjectionPlane →L[ℝ] ProjectionPlane
private abbrev IdP := ContinuousLinearMap.id ℝ ProjectionPlane

private def row (a b c d : ℝ) : PlaneMap :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  a • x.prod 0 + b • y.prod 0 + c • (0 : ProjectionPlane →L[ℝ] ℝ).prod x +
    d • (0 : ProjectionPlane →L[ℝ] ℝ).prod y

private theorem row_apply (a b c d : ℝ) (v : ProjectionPlane) :
    row a b c d v = (a*v.1+b*v.2,c*v.1+d*v.2) := by
  ext <;> simp [row] <;> ring

private theorem row_cont {α : Type*} [TopologicalSpace α] {a b c d : α → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun t => row (a t) (b t) (c t) (d t)) := by
  unfold row; fun_prop

theorem plane_path_induction_radius (ε : ℝ) (hε : 0<ε) (Good allowed : PlaneMap → Prop)
    (near : ∀ T, allowed T → ‖T-IdP‖<ε → Good T)
    (comp : ∀ A B, Good A → Good B → Good (B.comp A))
    (F G : unitInterval → PlaneMap) (hF : Continuous F) (hG : Continuous G)
    (inv : ∀ t, (F t).comp (G t) = IdP) (inv' : ∀ t, (G t).comp (F t) = IdP)
    (steps : ∀ s t, allowed ((F s).comp (G t))) (start : Good (F 0)) : Good (F 1) := by
  let U : Set unitInterval := {t | Good (F t)}
  have localStep (s : unitInterval) : ∀ᶠ t in 𝓝 s, Good (F t) ↔ Good (F s) := by
    have small (P : unitInterval → PlaneMap) (hp : Continuous P) (hs : P s = IdP) :
        ∀ᶠ t in 𝓝 s, ‖P t - IdP‖ < ε := by
      have con : Continuous (fun t => ‖P t - IdP‖) := (hp.sub continuous_const).norm
      apply con.continuousAt (IsOpen.mem_nhds isOpen_Iio ?_)
      change ‖P s - IdP‖ < ε
      simpa [hs] using hε
    have left := small (fun t => (F t).comp (G s)) (by fun_prop) (inv s)
    have right := small (fun t => (F s).comp (G t)) (by fun_prop) (inv s)
    filter_upwards [left,right] with t l r
    constructor
    · intro z
      have p := comp _ _ z (near _ (steps s t) r)
      simpa only [ContinuousLinearMap.comp_assoc,inv',ContinuousLinearMap.comp_id] using p
    · intro z
      have p := comp _ _ z (near _ (steps t s) l)
      simpa only [ContinuousLinearMap.comp_assoc,inv',ContinuousLinearMap.comp_id] using p
  have closedOpen : IsClopen U := by
    constructor
    · rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro s hs
      filter_upwards [localStep s] with t h
      exact fun ht => hs (h.mp ht)
    · rw [isOpen_iff_mem_nhds]
      intro s hs
      filter_upwards [localStep s] with t h
      exact h.mpr hs
  exact (closedOpen.eq_univ ⟨0,start⟩).symm.subset (mem_univ 1)

abbrev plane_path_induction := plane_path_induction_radius 1 zero_lt_one

private theorem positive_trace (ε : ℝ) (hε : 0<ε) (Good : PlaneMap → Prop)
    (near : ∀ T, ‖T-IdP‖<ε → Good T)
    (comp : ∀ A B, Good A → Good B → Good (B.comp A))
    {a b c d : ℝ} (hp : 0<a*d-b*c) (tr : 0≤a+d) : Good (row a b c d) := by
  let A (t : unitInterval) := 1-(t:ℝ)+(t:ℝ)*a
  let B (t : unitInterval) := (t:ℝ)*b
  let C (t : unitInterval) := (t:ℝ)*c
  let D (t : unitInterval) := 1-(t:ℝ)+(t:ℝ)*d
  let δ (t : unitInterval) := A t*D t-B t*C t
  have positive (t : unitInterval) : 0 < δ t := by
    have eq : δ t = (1-(t:ℝ))^2 + ((t:ℝ)*(1-(t:ℝ)))*(a+d) + (t:ℝ)^2*(a*d-b*c) := by
      unfold δ A B C D; ring
    rw [eq]
    rcases eq_or_lt_of_le t.property.1 with ht|ht
    · simp [←ht]
    · have hmiddle := mul_nonneg (mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)) tr
      positivity
  let F (t : unitInterval) := row (A t) (B t) (C t) (D t)
  let G (t : unitInterval) := row (D t/δ t) (-B t/δ t) (-C t/δ t) (A t/δ t)
  have con : Continuous F := row_cont (by unfold A;fun_prop) (by unfold B;fun_prop)
    (by unfold C;fun_prop) (by unfold D;fun_prop)
  have cδ : Continuous δ := by unfold δ A B C D; fun_prop
  have con' : Continuous G := by
    apply row_cont <;> apply Continuous.div _ cδ (fun t => (positive t).ne') <;> dsimp only [A,B,C,D] <;> fun_prop
  have inv (t : unitInterval) : (F t).comp (G t) = IdP ∧ (G t).comp (F t) = IdP := by
    have ne := (positive t).ne'
    constructor <;> ext x k <;> simp only [ContinuousLinearMap.comp_apply,F,G,row_apply,ContinuousLinearMap.id_apply]
    all_goals field_simp <;> unfold δ at * <;> ring
  have first : F 0 = IdP := by ext v <;> simp [F,A,B,C,D,row_apply]
  have last : F 1 = row a b c d := by simp [F,A,B,C,D]
  rw [←last]
  exact plane_path_induction_radius ε hε Good (fun _ => True) (fun T _ => near T) comp F G con con' (fun t => (inv t).1) (fun t => (inv t).2) (fun _ _ => trivial)
    (first ▸ near IdP (by simpa using hε))

/-- Any property of plane endomorphisms which contains the unit neighborhood
of the identity and is preserved under composition contains every map with
positive determinant. -/
theorem positive_plane_induction_radius (ε : ℝ) (hε : 0<ε) (Good : PlaneMap → Prop)
    (near : ∀ T, ‖T-IdP‖<ε → Good T)
    (comp : ∀ A B, Good A → Good B → Good (B.comp A))
    (T : PlaneMap) (ht : 0 < pullPlaneDet (T (1,0)) (T (0,1))) : Good T := by
  let a := (T (1,0)).1
  let b := (T (0,1)).1
  let c := (T (1,0)).2
  let d := (T (0,1)).2
  have mat : T = row a b c d := by
    apply ContinuousLinearMap.ext; intro v
    have eq : v = v.1 • ((1,0):ProjectionPlane) + v.2 • ((0,1):ProjectionPlane) := by ext <;> simp
    have decomp := congrArg T eq
    rw [map_add,map_smul,map_smul] at decomp
    rw [row_apply,decomp]
    ext <;> simp [a,b,c,d,mul_comm]
  have pos : 0 < a*d-b*c := by simpa [a,b,c,d,pullPlaneDet,mul_comm] using ht
  rw [mat]
  by_cases tr : 0≤a+d
  · exact positive_trace ε hε Good near comp pos tr
  let R := row 0 (-1) 1 0
  have rot : Good R := positive_trace ε hε Good near comp (by norm_num) (by norm_num)
  have neg : Good (row (-a) (-b) (-c) (-d)) :=
    positive_trace ε hε Good near comp (by nlinarith) (by linarith)
  have result := comp _ _ (comp _ _ neg rot) rot
  have final : R.comp (R.comp (row (-a) (-b) (-c) (-d))) = row a b c d := by
    ext v <;> simp [ContinuousLinearMap.comp_apply,R,row_apply]
  rwa [final] at result

abbrev positive_plane_induction := positive_plane_induction_radius 1 zero_lt_one

#print axioms positive_plane_induction
end
end KnotRemanence.MarkedPlane
