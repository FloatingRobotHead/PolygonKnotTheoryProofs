import TrexagonCompat
import MarkedChordMovie

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

noncomputable def face (late : Bool) : Time := if late then 0 else 1

noncomputable def endCap (s : ℝ) (z u : Time) := C.box s (z.val,(u:ℂ)*crossingStrand (C.height s) z)

private theorem strand_on_face (k : ℝ) (late : Bool) :
    crossingStrand k (face late) = (if late then (1/2:ℂ) else -(1/2:ℂ)) := by
  cases late <;> apply Complex.ext <;> norm_num [face,crossingStrand]

theorem endCap_injective (s : ℝ) (late : Bool) :
    Function.Injective (C.endCap s (face late)) := by
  intro u t eq
  have e := congrArg Prod.snd ((C.box s).injective eq)
  change (u:ℂ)*crossingStrand _ _=(t:ℂ)*crossingStrand _ _ at e
  rw [strand_on_face] at e
  exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ (by cases late <;> norm_num) e))

theorem endCaps_disjoint (s : ℝ) :
    Disjoint (range (C.endCap s (face false))) (range (C.endCap s (face true))) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨t,e⟩
  have h := congrArg Prod.fst ((C.box s).injective e)
  norm_num [face] at h

theorem endCap_meets_family :
    ∀ᶠ s in 𝓝 E.b, ∀ late : Bool, ∀ u : Time,
      C.endCap s (face late) u∈E.D.family s ↔ u=0 ∨ u=1 := by
  filter_upwards [C.cylinder_trace] with s trace
  intro late u
  let d := crossingStrand (C.height s) (face late)
  have sz : ‖d‖≤1 := by
    dsimp only [d]; rw [strand_on_face]; cases late <;> norm_num [norm_div]
  have nz : d≠0 := by
    dsimp only [d]; rw [strand_on_face]; cases late <;> norm_num
  have sz' : ‖(u:ℂ)*d‖≤1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u.property.1]
    exact mul_le_one₀ u.property.2 (norm_nonneg _) sz
  rw [endCap,trace (face late) _ sz']; change (u:ℂ)*d=0 ∨ (u:ℂ)*d=d ↔ _
  constructor
  · rintro (e|e)
    · exact Or.inl (Subtype.ext (Complex.ofReal_injective ((mul_eq_zero.mp e).resolve_right nz)))
    · exact Or.inr (Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ nz (e.trans (one_mul d).symm))))
  · rintro (rfl|rfl) <;> simp

noncomputable def blend (u v : ℝ) (t : Time) := (1-(t:ℝ))*u+t.val*v

noncomputable def smoothingLeg (s : ℝ) (late : Bool) (j : Fin 3) (u : Time) : Space :=
  ![E.D.editedSource (blend (if late then s else E.a) (C.cutTime (C.fixedMark s (face late))) u),
    C.endCap s (face late) u,
    edge (K.curve E.a) (K.curve s) (blend (C.movingMark s (face late)) (if late then 1 else 0) u)] j

theorem smoothingLeg_continuous :
    ∀ᶠ s in 𝓝 E.b, ∀ late j u,
      ContinuousAt (fun p : ℝ × Time => C.smoothingLeg p.1 late j p.2) (s,u) := by
  have nz : ∀ᶠ s in 𝓝 E.b, C.scale s≠0 := C.scale.continuous.continuousAt.eventually_ne
    (by rw [C.atEvent.2.2]; norm_num)
  filter_upwards [nz] with s pos
  intro late j u
  have kC := (K.analytic.contDiff (n:=1)).continuous
  have cn := E.D.editedSource_continuous
  have cs := C.shift.continuous
  have cg := C.scale.continuous
  have cb := C.forward
  fin_cases j
  · simp only [smoothingLeg,Matrix.cons_val_zero]
    apply cn.continuousAt.comp
    cases late <;> dsimp [blend,cutTime,fixedMark,face] <;> fun_prop
  · change ContinuousAt (fun p : ℝ × Time => C.box p.1
      ((face late).val,(p.2:ℂ)*crossingStrand (C.height p.1) (face late))) (s,u)
    simp_rw [strand_on_face]
    let coords (p : ℝ × Time) : ℝ × (ℝ × ℂ) :=
      (p.1,((face late).val,(p.2:ℂ)*(if late then (1/2:ℂ) else -(1/2:ℂ))))
    have cc : Continuous coords := by dsimp [coords]; fun_prop
    exact cb.continuousAt.comp cc.continuousAt
  · simp only [smoothingLeg,Matrix.cons_val_two]
    cases late <;> dsimp [edge,blend,movingMark,face] <;> fun_prop (disch := exact pos)

theorem smoothingLeg_glue :
    ∀ᶠ s in 𝓝 E.b, ∀ late j, C.smoothingLeg s late j 1=C.smoothingLeg s late (j+1) 0 := by
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  filter_upwards [C.marks,isOpen_Ioo.mem_nhds (show E.b∈Ioo E.L E.R from ⟨Lp.trans pb,bq.trans qR⟩)]
    with s marks hs
  intro late j
  have mark := marks (face late)
  change C.fixedMark s (face late)∈Ioo (0:ℝ) 1 ∧ C.movingMark s (face late)∈Ioo (0:ℝ) 1 ∧ _ at mark
  have ends := E.D.editedSource_endpoints (Ioo_subset_Icc_self hs)
  fin_cases j
  · change E.D.editedSource (blend _ (C.cutTime (C.fixedMark s (face late))) 1)=C.endCap s (face late) 0
    simpa [blend,endCap] using! (C.cutTime_point (Ioo_subset_Icc_self mark.1)).trans mark.2.2.1.symm
  · change C.endCap s (face late) 1=edge (K.curve E.a) (K.curve s) (blend (C.movingMark s (face late)) _ 0)
    simpa [blend,endCap,movingMark] using! mark.2.2.2
  · cases late <;> simp [smoothingLeg,Fin.reduceFinMk,Fin.reduceAdd,blend,ends.1,ends.2,edge]

end
end Trefoil.Tangle.MarkedCrossingChart
