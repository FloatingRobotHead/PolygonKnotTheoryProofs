import TrexagonCompat
import StationaryEndpointPlanes

namespace Trefoil.Cone
open Set Filter
open scoped Topology
noncomputable section

noncomputable def xyDet (L R D : Space) : ℝ :=
  (R 0-L 0)*D 1-(R 1-L 1)*D 0

noncomputable def xyActiveFraction (L R D : Space) : ℝ :=
  (L 1*D 0-L 0*D 1)/xyDet L R D

noncomputable def xyReturnFraction (L R D : Space) : ℝ :=
  ((R 0-L 0)*L 1-(R 1-L 1)*L 0)/xyDet L R D

noncomputable def planeForm (C : Space) : Space →L[ℝ] ℝ :=
  (C 0) • EuclideanSpace.proj 0+(C 1) • EuclideanSpace.proj 1+
    (C 2) • EuclideanSpace.proj 2

theorem planeForm_apply (C X : Space) :
    planeForm C X=C 0*X 0+C 1*X 1+C 2*X 2 := rfl

theorem edge_crossing_of_xy {L R D C : Space}
    (det : xyDet L R D≠0) (vertical : C 2≠0)
    (left : planeForm C L=0) (right : planeForm C R=0)
    (terminal : planeForm C D=0) :
    edge L R (xyActiveFraction L R D)=edge 0 D (xyReturnFraction L R D) := by
  let v := xyActiveFraction L R D
  let w := xyReturnFraction L R D
  have xeq : (edge L R v) 0=(edge 0 D w) 0 := by
    simp only [edge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply,mul_zero,zero_add]
    dsimp [v,w,xyActiveFraction,xyReturnFraction]
    field_simp [det]
    dsimp [xyDet]
    ring
  have yeq : (edge L R v) 1=(edge 0 D w) 1 := by
    simp only [edge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,PiLp.zero_apply,mul_zero,zero_add]
    dsimp [v,w,xyActiveFraction,xyReturnFraction]
    field_simp [det]
    dsimp [xyDet]
    ring
  have first : planeForm C (edge L R v)=0 := by simp [edge,left,right]
  have second : planeForm C (edge 0 D w)=0 := by simp [edge,terminal]
  have zeq : (edge L R v) 2=(edge 0 D w) 2 := by
    rw [planeForm_apply,xeq,yeq] at first
    rw [planeForm_apply] at second
    have eq : C 2*((edge L R v) 2-(edge 0 D w) 2)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left vertical)
  ext j
  fin_cases j
  · exact xeq
  · exact yeq
  · exact zeq

noncomputable def scalePoint (e : ℝ) (X : Space) : Space := !₂[X 0,X 1/e,X 2/e^2]

theorem scalePoint_injective {e : ℝ} (he : e≠0) : Function.Injective (scalePoint e) := by
  intro X Y eq
  ext j
  fin_cases j
  · simpa only [scalePoint] using! congrArg (fun Z : Space => Z 0) eq
  · exact (div_left_inj' he).mp (congrArg (fun Z : Space => Z 1) eq)
  · exact (div_left_inj' (pow_ne_zero 2 he)).mp (congrArg (fun Z : Space => Z 2) eq)

theorem scalePoint_edge (e : ℝ) (X Y : Space) (s : ℝ) :
    scalePoint e (edge X Y s)=edge (scalePoint e X) (scalePoint e Y) s := by
  ext j
  fin_cases j <;> simp [scalePoint,edge,PiLp.add_apply,PiLp.smul_apply] <;> ring

theorem scaledPlane_scalePoint {e : ℝ} (he : e≠0) (C X : Space) :
    planeForm C (scalePoint e X)=scaledPlane e C X/e^2 := by
  simp [planeForm_apply,scalePoint,scaledPlane]
  field_simp <;> ring
theorem ScaledEndpoint.tendsto_scalePoint {f : ℝ → Space} {X Y Z : ℝ}
    (H : ScaledEndpoint f X Y Z) :
    Tendsto (fun e => scalePoint e (f e)) (𝓝[>] 0) (𝓝 !₂[X,Y,Z]) := by
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact H.longitudinal
  · exact H.transverse
  · exact H.vertical

theorem endpoint_crossing_fractions {q V Z : ℝ}
    (hq : q∈Ioo (0:ℝ) 1) (v0 : V≠0) :
    ∀ᶠ p : (Space × Space) × Space in
      𝓝 ((!₂[q,-V,Z],!₂[q,V,Z]),!₂[1,0,Z/q]),
      xyDet p.1.1 p.1.2 p.2≠0 ∧
      xyActiveFraction p.1.1 p.1.2 p.2∈Ioo (0:ℝ) 1 ∧
      xyReturnFraction p.1.1 p.1.2 p.2∈Ioo (0:ℝ) 1 := by
  let p₀ : (Space × Space) × Space := ((!₂[q,-V,Z],!₂[q,V,Z]),!₂[1,0,Z/q])
  have cd : Continuous (fun p : (Space × Space) × Space => xyDet p.1.1 p.1.2 p.2) := by
    unfold xyDet
    fun_prop
  have value : xyDet p₀.1.1 p₀.1.2 p₀.2= -2*V := by simp [p₀,xyDet]; ring
  have dn : xyDet p₀.1.1 p₀.1.2 p₀.2≠0 := by rw [value]; exact mul_ne_zero (by norm_num) v0
  have cv : ContinuousAt (fun p : (Space × Space) × Space => xyActiveFraction p.1.1 p.1.2 p.2) p₀ := by
    unfold xyActiveFraction
    fun_prop (disch := exact dn)
  have cw : ContinuousAt (fun p : (Space × Space) × Space => xyReturnFraction p.1.1 p.1.2 p.2) p₀ := by
    unfold xyReturnFraction
    fun_prop (disch := exact dn)
  have vv : xyActiveFraction p₀.1.1 p₀.1.2 p₀.2=1/2 := by
    simp [xyActiveFraction,value,p₀,xyDet]
    field_simp [v0] <;> ring
  have wv : xyReturnFraction p₀.1.1 p₀.1.2 p₀.2=q := by
    dsimp [xyReturnFraction,p₀,xyDet]
    field_simp [v0] <;> ring
  have vn : xyActiveFraction p₀.1.1 p₀.1.2 p₀.2∈Ioo (0:ℝ) 1 := by rw [vv]; norm_num
  have wn : xyReturnFraction p₀.1.1 p₀.1.2 p₀.2∈Ioo (0:ℝ) 1 := wv ▸ hq
  exact (cd.continuousAt.eventually_ne dn).and
    ((cv.eventually (isOpen_Ioo.mem_nhds vn)).and (cw.eventually (isOpen_Ioo.mem_nhds wn)))

end
end Trefoil.Cone
