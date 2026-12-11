import TreeExteriorSeparation
import DiskExteriorChart
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric Oriented.Progress.ExteriorLayers
noncomputable section

private theorem normPower {x : P} : x∈roundDisk (1,0) 1 ↔ diskPower 1 x ≤ 0 := by
  rw [roundDisk_iff (by norm_num)]
  unfold diskPower; simp

/-- Shift any unused point on the round boundary to the pole, preserving the
disk-power test exactly on the entire plane. -/
theorem move_boundary_pole (v : P) (circle : diskPower 1 v=0) :
    ∃ R : P ≃ₜ P, R v=0 ∧ ∀ x, diskPower 1 (R x)=diskPower 1 x := by
  let a := v.1-1
  let b := v.2
  have unit : a^2+b^2=1 := by unfold diskPower at circle; dsimp [a,b];linarith
  let g (x : P) : P := (1-a*(x.1-1)-b*x.2,b*(x.1-1)-a*x.2)
  let h (x : P) : P := (1-a*(x.1-1)+b*x.2,-b*(x.1-1)-a*x.2)
  have undo (x : P) : h (g x)=x := by
    apply Prod.ext <;> dsimp [h,g] <;> first | linear_combination (x.1-1)*unit | linear_combination x.2*unit
  have reverse (x : P) : g (h x)=x := by
    apply Prod.ext <;> dsimp [h,g] <;> first | linear_combination (x.1-1)*unit | linear_combination x.2*unit
  let R : P ≃ₜ P := ⟨⟨g,h,undo,reverse⟩,by dsimp [g];fun_prop,by dsimp [h];fun_prop⟩
  refine ⟨R,?_,fun x => ?_⟩
  · change g v=0
    apply Prod.ext
    · change 1-a*a-b*b=0; linear_combination -unit
    · change b*a-a*b=0; ring
  · change (1-a*(x.1-1)-b*x.2-1)^2+(b*(x.1-1)-a*x.2)^2-1^2=(x.1-1)^2+x.2^2-1^2
    linear_combination ((x.1-1)^2+x.2^2)*unit

/-- A short transverse from the tree to one excluded point produces a free
boundary pole. The trace A can be the union of two complete drawings. -/
theorem roundNear_avoiding_pole {K U A : Set P} (uo : IsOpen U)
    (nb : ∀ V : Set P, IsOpen V → K ⊆ V → RoundNear K V) (kin : K⊆U)
    (γ : ℝ→P) (c : ContinuousOn γ (Icc 0 1)) (start : γ 0∈K)
    (free : ∀ t∈Ioc 0 1, γ t∉A) (stop : γ 1∉K) :
    ∃ F : P ≃ₜ P, K⊆F ⁻¹' interior (roundDisk (1,0) 1) ∧
      F ⁻¹' roundDisk (1,0) 1⊆U ∧ ∀ x∈A,F x≠0 := by
  let V := U \ {γ 1}
  obtain ⟨F,core,confined⟩ := nb V (uo.sdiff isClosed_singleton)
    (fun x hx => ⟨kin hx,fun eq => stop ((eq : x=γ 1) ▸ hx)⟩)
  let f := fun t => diskPower 1 (F (γ t))
  have cont : ContinuousOn f (Icc 0 1) := by
    have h : Continuous (diskPower 1) := by unfold diskPower;fun_prop
    exact (h.comp F.continuous).comp_continuousOn c
  have neg : f 0<0 := by
    have hin := core start
    change F (γ 0) ∈ interior (roundDisk (1,0) 1) at hin
    have le := normPower.mp (interior_subset hin)
    apply lt_of_le_of_ne le
    intro eq
    obtain ⟨R,zero,same⟩ := move_boundary_pole _ eq
    have disk : R '' roundDisk (1,0) 1=roundDisk (1,0) 1 := by
      rw [R.image_eq_preimage_symm]
      ext x
      simp only [mem_preimage,normPower]
      rw [←same (R.symm x),R.apply_symm_apply]
    have origin : (0:P)∈interior (roundDisk (1,0) 1) := by
      rw [←disk,←R.image_interior,←zero];exact mem_image_of_mem _ hin
    obtain ⟨ε,hε,fit⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp origin)
    let z : P := (-ε/2,0)
    have zfit : z∈ball (0:P) ε := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      change dist (-ε/2) 0 < ε ∧ dist (0:ℝ) 0<ε
      rw [Real.dist_eq,sub_zero,dist_self,show -ε/2= -(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
      constructor <;> linarith
    have bad := normPower.mp (fit zfit)
    change (-ε/2-1)^2+0^2-1^2≤0 at bad
    nlinarith [sq_nonneg ε]
  have pos : 0<f 1 := lt_of_not_ge fun bad => (confined (normPower.mpr bad)).2 rfl
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (by norm_num : (0:ℝ)≤1) cont ⟨neg.le,pos.le⟩
  obtain ⟨R,zero,same⟩ := move_boundary_pole (F (γ t)) eq
  have diff : γ t∉A := free t ⟨lt_of_le_of_ne ht.1 (by intro e;subst t;exact neg.ne eq),ht.2⟩
  have keep : R ⁻¹' roundDisk (1,0) 1 = roundDisk (1,0) 1 := by
    ext x;simp only [mem_preimage,normPower,same]
  refine ⟨F.trans R,?_,?_,?_⟩
  · change K⊆F ⁻¹' (R ⁻¹' interior (roundDisk (1,0) 1))
    rwa [R.preimage_interior,keep]
  · change F ⁻¹' (R ⁻¹' roundDisk (1,0) 1) ⊆ U
    rw [keep];exact confined.trans sdiff_subset
  · intro x hx e
    exact diff ((F.injective (R.injective ((show R (F x)=0 from e).trans zero.symm))) ▸ hx)
end
end KnotRemanence.MarkedPlane
