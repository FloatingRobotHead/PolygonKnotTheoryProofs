import TrexagonCompat
import MovingFocusCanonicalReference

namespace Trefoil.MovingFocus
open Set
open scoped Topology

noncomputable def commonHeightArc (F : ℝ → ℝ) (s : ℝ) (p : C(Time,ℂ))
    (u : Time) : HeightSpace := (F (2*(u:ℝ))/s,p u)

noncomputable def commonHeightReference (F : ℝ → ℝ) (s : ℝ) (p : C(Time,ℂ))
    (u : Time) : HeightSpace :=
  ((F 0+(F 2-F 0)*(u:ℝ))/s,canonicalReturn (p 0) (p 1) u)

theorem returnedHeight_div_parameter (f : ℝ → ℝ) {s : ℝ} (sn : s≠0)
    (U c x : ℝ) :
    returnedHeight f s U c x/s =
      if x≤1 then (1-(c+(1-c)*x))*U+(c+(1-c)*x)*f s else f (x*s) := by
  unfold returnedHeight
  split_ifs <;> field_simp

noncomputable def reverseTransverse (p : C(Time,ℂ)) : C(Time,ℂ) :=
  ⟨fun u => p (unitInterval.symm u),p.continuous.comp unitInterval.continuous_symm⟩

@[simp] theorem reverseTransverse_zero (p : C(Time,ℂ)) : reverseTransverse p 0=p 1 := by
  simp [reverseTransverse]

@[simp] theorem reverseTransverse_one (p : C(Time,ℂ)) : reverseTransverse p 1=p 0 := by
  simp [reverseTransverse]

theorem canonicalReturn_reverse (p₀ p₁ : ℂ) (u : Time) :
    canonicalReturn p₁ p₀ u = canonicalReturn p₀ p₁ (unitInterval.symm u) := by
  simp only [canonicalReturn,ContinuousMap.coe_mk,unitInterval.coe_symm_eq]
  rw [show (1-(1-(u:ℝ)))=(u:ℝ) by ring]
  rw [show 1-(1-(u:ℝ))*(u:ℝ)=1-(u:ℝ)*(1-(u:ℝ)) by ring]
  rw [add_comm ((1-(u:ℝ)) • p₁) ((u:ℝ) • p₀)]

private theorem reverse_two_mem {x : ℝ} (hx : x∈Icc (0:ℝ) 2) :
    2-x∈Icc (0:ℝ) 2 := by constructor <;> linarith [hx.1,hx.2]

theorem common_height_positive_branch {F : ℝ → ℝ} {s : ℝ} (sp : 0<s)
    (cont : ContinuousOn F (Icc (0:ℝ) 2))
    (mono : StrictMonoOn F (Icc (0:ℝ) 2)) :
    ContinuousOn (fun x => F x/s) (Icc (0:ℝ) 2) ∧
      StrictMonoOn (fun x => F x/s) (Icc (0:ℝ) 2) := by
  refine ⟨cont.div_const s,?_⟩
  intro x hx y hy xy
  exact (div_lt_div_iff_of_pos_right sp).mpr (mono hx hy xy)

theorem common_height_negative_branch {F : ℝ → ℝ} {s : ℝ} (sn : s<0)
    (cont : ContinuousOn F (Icc (0:ℝ) 2))
    (mono : StrictMonoOn F (Icc (0:ℝ) 2)) :
    ContinuousOn (fun x => F (2-x)/s) (Icc (0:ℝ) 2) ∧
      StrictMonoOn (fun x => F (2-x)/s) (Icc (0:ℝ) 2) := by
  refine ⟨(cont.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hx => reverse_two_mem hx)).div_const s,?_⟩
  intro x hx y hy xy
  apply (div_lt_div_right_of_neg sn).mpr
  exact mono (reverse_two_mem hy) (reverse_two_mem hx) (by linarith)

theorem opposite_common_slabs {Fn Fp : ℝ → ℝ} {sneg spos : ℝ}
    (sn : sneg<0) (sp : 0<spos)
    (monon : StrictMonoOn Fn (Icc (0:ℝ) 2))
    (monop : StrictMonoOn Fp (Icc (0:ℝ) 2))
    (positiven : 0<Fn 0) (positivep : 0<Fp 0) :
    Fn 2/sneg < Fn 0/sneg ∧ Fn 0/sneg < 0 ∧
      0 < Fp 0/spos ∧ Fp 0/spos < Fp 2/spos := by
  have endsn := monon (show (0:ℝ)∈Icc (0:ℝ) 2 by norm_num)
    (show (2:ℝ)∈Icc (0:ℝ) 2 by norm_num) (by norm_num : (0:ℝ)<2)
  have endsp := monop (show (0:ℝ)∈Icc (0:ℝ) 2 by norm_num)
    (show (2:ℝ)∈Icc (0:ℝ) 2 by norm_num) (by norm_num : (0:ℝ)<2)
  exact ⟨(div_lt_div_right_of_neg sn).mpr endsn,
    div_neg_of_pos_of_neg positiven sn,div_pos positivep sp,
    (div_lt_div_iff_of_pos_right sp).mpr endsp⟩

theorem opposite_returned_arc_data {Fn Fp : ℝ → ℝ} {sneg spos : ℝ}
    (sn : sneg<0) (sp : 0<spos)
    (contn : ContinuousOn Fn (Icc (0:ℝ) 2))
    (monon : StrictMonoOn Fn (Icc (0:ℝ) 2))
    (contp : ContinuousOn Fp (Icc (0:ℝ) 2))
    (monop : StrictMonoOn Fp (Icc (0:ℝ) 2))
    (pn pp : C(Time,ℂ))
    (zeron : ‖pn 0‖≤1) (onen : ‖pn 1‖≤1)
    (zerop : ‖pp 0‖≤1) (onep : ‖pp 1‖≤1)
    (insiden : ∀ u : Time, u≠0 → u≠1 → ‖pn u‖<1)
    (insidep : ∀ u : Time, u≠0 → u≠1 → ‖pp u‖<1) :
    ∃ A B : ReturnedArcData,
      (∀ u, A.source (Fn 2/sneg) (Fn 0/sneg) u =
        commonHeightArc Fn sneg pn (unitInterval.symm u)) ∧
      (∀ u, A.target (Fn 2/sneg) (Fn 0/sneg) u =
        commonHeightReference Fn sneg pn (unitInterval.symm u)) ∧
      (∀ u, B.source (Fp 0/spos) (Fp 2/spos) u = commonHeightArc Fp spos pp u) ∧
      (∀ u, B.target (Fp 0/spos) (Fp 2/spos) u = commonHeightReference Fp spos pp u) := by
  obtain ⟨cn,mn⟩ := common_height_negative_branch sn contn monon
  obtain ⟨cp,mp⟩ := common_height_positive_branch sp contp monop
  have insideReverse : ∀ u : Time, u≠0 → u≠1 → ‖reverseTransverse pn u‖<1 := by
    intro u u0 u1
    exact insiden _ (fun h => u1 (unitInterval.symm_eq_zero.mp h))
      (fun h => u0 (unitInterval.symm_eq_one.mp h))
  obtain ⟨A,asource,atarget,_,_⟩ := returned_arc_data_of_height cn mn (reverseTransverse pn)
    (by simpa using! onen) (by simpa using! zeron) insideReverse
  obtain ⟨B,bsource,btarget,_,_⟩ := returned_arc_data_of_height cp mp pp zerop onep insidep
  refine ⟨A,B,?_,?_,?_,?_⟩
  · intro u
    have h := asource u
    simp only [sub_zero,sub_self] at h
    rw [h]
    apply Prod.ext
    · change Fn (2-2*(u:ℝ))/sneg = Fn (2*(unitInterval.symm u:ℝ))/sneg
      rw [unitInterval.coe_symm_eq]
      congr 2
      ring
    · rfl
  · intro u
    have h := atarget u
    simp only [sub_zero,sub_self] at h
    rw [h]
    apply Prod.ext
    · change Fn 2/sneg+(Fn 0/sneg-Fn 2/sneg)*(u:ℝ) =
        (Fn 0+(Fn 2-Fn 0)*(unitInterval.symm u:ℝ))/sneg
      rw [unitInterval.coe_symm_eq]
      ring
    · change canonicalReturn (reverseTransverse pn 0) (reverseTransverse pn 1) u = _
      rw [reverseTransverse_zero,reverseTransverse_one]
      exact canonicalReturn_reverse _ _ _
  · exact bsource
  · intro u
    rw [btarget]
    apply Prod.ext
    · change Fp 0/spos+(Fp 2/spos-Fp 0/spos)*(u:ℝ) =
        (Fp 0+(Fp 2-Fp 0)*(u:ℝ))/spos
      ring
    · rfl

private theorem range_after_reverse {X : Type*} (f : Time → X) :
    range (fun u => f (unitInterval.symm u))=range f := by
  exact unitInterval.symm_bijective.surjective.range_comp f

theorem opposite_returned_arcs_relative_motion {Fn Fp : ℝ → ℝ} {sneg spos : ℝ}
    (sn : sneg<0) (sp : 0<spos)
    (contn : ContinuousOn Fn (Icc (0:ℝ) 2))
    (monon : StrictMonoOn Fn (Icc (0:ℝ) 2))
    (contp : ContinuousOn Fp (Icc (0:ℝ) 2))
    (monop : StrictMonoOn Fp (Icc (0:ℝ) 2))
    (positiven : 0<Fn 0) (positivep : 0<Fp 0)
    (pn pp : C(Time,ℂ))
    (zeron : ‖pn 0‖≤1) (onen : ‖pn 1‖≤1)
    (zerop : ‖pp 0‖≤1) (onep : ‖pp 1‖≤1)
    (insiden : ∀ u : Time, u≠0 → u≠1 → ‖pn u‖<1)
    (insidep : ∀ u : Time, u≠0 → u≠1 → ‖pp u‖<1) :
    Fn 2/sneg < Fn 0/sneg ∧ Fn 0/sneg < 0 ∧
      0 < Fp 0/spos ∧ Fp 0/spos < Fp 2/spos ∧
      ∃ M : RelativeSlabMotion (Fn 2/sneg) (Fp 2/spos),
        (∀ t x, x∈pairExterior (Fn 2/sneg) (Fn 0/sneg) (Fp 0/spos) (Fp 2/spos) →
          M.map t x=x) ∧
        (∀ t, M.map t (commonHeightArc Fn sneg pn 0)=commonHeightArc Fn sneg pn 0 ∧
          M.map t (commonHeightArc Fn sneg pn 1)=commonHeightArc Fn sneg pn 1 ∧
          M.map t (commonHeightArc Fp spos pp 0)=commonHeightArc Fp spos pp 0 ∧
          M.map t (commonHeightArc Fp spos pp 1)=commonHeightArc Fp spos pp 1) ∧
        M.map 1 '' range (commonHeightArc Fn sneg pn) =
          range (commonHeightReference Fn sneg pn) ∧
        M.map 1 '' range (commonHeightArc Fp spos pp) =
          range (commonHeightReference Fp spos pp) := by
  obtain ⟨gapn,negative,positive,gapp⟩ :=
    opposite_common_slabs sn sp monon monop positiven positivep
  have apart : Fn 0/sneg ≤ Fp 0/spos := (negative.trans positive).le
  obtain ⟨A,B,asource,atarget,bsource,btarget⟩ := opposite_returned_arc_data sn sp
    contn monon contp monop pn pp zeron onen zerop onep insiden insidep
  obtain ⟨M,fixed,movesn,movesp⟩ := two_return_arcs_relative_motion A B gapn gapp apart
  have asourceRange : range (A.source (Fn 2/sneg) (Fn 0/sneg)) =
      range (commonHeightArc Fn sneg pn) := by
    rw [funext asource]
    exact range_after_reverse _
  have atargetRange : range (A.target (Fn 2/sneg) (Fn 0/sneg)) =
      range (commonHeightReference Fn sneg pn) := by
    rw [funext atarget]
    exact range_after_reverse _
  have bsourceRange := congrArg Set.range (funext bsource)
  have btargetRange := congrArg Set.range (funext btarget)
  rw [asourceRange,atargetRange] at movesn
  rw [bsourceRange,btargetRange] at movesp
  refine ⟨gapn,negative,positive,gapp,M,fixed,?_,movesn,movesp⟩
  intro t
  have boundary (x : ℂ) :
      (Fn 2/sneg,x)∈pairExterior (Fn 2/sneg) (Fn 0/sneg) (Fp 0/spos) (Fp 2/spos) ∧
      (Fn 0/sneg,x)∈pairExterior (Fn 2/sneg) (Fn 0/sneg) (Fp 0/spos) (Fp 2/spos) ∧
      (Fp 0/spos,x)∈pairExterior (Fn 2/sneg) (Fn 0/sneg) (Fp 0/spos) (Fp 2/spos) ∧
      (Fp 2/spos,x)∈pairExterior (Fn 2/sneg) (Fn 0/sneg) (Fp 0/spos) (Fp 2/spos) := by
    refine ⟨Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩,Or.inl ⟨?_,?_⟩⟩
    all_goals intro hit; dsimp only at hit; linarith [hit.1,hit.2]
  constructor
  · simpa [commonHeightArc] using! fixed t _ (boundary (pn 0)).2.1
  constructor
  · simpa [commonHeightArc] using! fixed t _ (boundary (pn 1)).1
  constructor
  · simpa [commonHeightArc] using! fixed t _ (boundary (pp 0)).2.2.1
  · simpa [commonHeightArc] using! fixed t _ (boundary (pp 1)).2.2.2

end Trefoil.MovingFocus
