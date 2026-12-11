import SmoothRelativeCutoff
import SmoothSmallDisplacement
import RelativePlaneGerms
namespace KnotRemanence.MarkedPlane
open Set Filter Topology
open scoped ContDiff NNReal
noncomputable section

def SmoothRelativeGerm (u A : Set ProjectionPlane) (F : ProjectionPlane → ProjectionPlane) : Prop :=
  ∃ H : AmbientIsotopy ProjectionPlane, SmoothEnd H ∧
    (∀ᶠ x in 𝓝 (0:ProjectionPlane), H.homeomorph 1 x=F x) ∧
    ∀ t x, x∉u ∨ x∈A → H.homeomorph t x=x

theorem SmoothRelativeGerm.comp {u A F G} (a : SmoothRelativeGerm u A F) (b : SmoothRelativeGerm u A G)
    (fix : F 0=0) (cont : ContinuousAt F 0) : SmoothRelativeGerm u A (G ∘ F) := by
  obtain ⟨H,hs,matchH,outH⟩ := a
  obtain ⟨J,js,matchJ,outJ⟩ := b
  have tend : Tendsto F (𝓝 0) (𝓝 0) := by simpa [fix] using cont.tendsto
  exact ⟨H.trans J,hs.trans js,by filter_upwards [matchH,tend.eventually matchJ] with x l r using (congrArg (J.homeomorph 1) l).trans r,
    fun t x hx => (congrArg (J.homeomorph t) (outH t x hx)).trans (outJ t x hx)⟩

private theorem threshold : ∃ ε : ℝ≥0, 0<ε ∧ ∀ (F : ProjectionPlane → ProjectionPlane) (T : PlaneMap)
    (u A : Set ProjectionPlane), F 0=0 → HasStrictFDerivAt F T 0 →
    ‖T-ContinuousLinearMap.id ℝ ProjectionPlane‖₊ < ε → (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x) →
    u∈𝓝 0 → (∀ᶠ x in 𝓝 0, x∈A → F x=x) → SmoothRelativeGerm u A F := by
  obtain ⟨ε,ep,small⟩ := exists_smooth_cutoff_threshold
  refine ⟨ε,ep,?_⟩
  intro F T u A fix diff near smooth hu zero
  obtain ⟨b,k,bc,kl,lip,localEq,out⟩ := small F T u A fix diff near smooth hu zero
  obtain ⟨H,hs,act⟩ := smooth_ambient_displacement b bc kl lip
  refine ⟨H,hs,?_,?_⟩
  · filter_upwards [localEq] with x h
    rw [act,h];simp
  · intro t x hx; rw [act,out _ hx];simp

private theorem straighten {u A : Set ProjectionPlane} {F : ProjectionPlane → ProjectionPlane}
    (T : ProjectionPlane ≃L[ℝ] ProjectionPlane) (fix : F 0=0)
    (der : HasStrictFDerivAt F T.toContinuousLinearMap 0) (smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x)
    (hu : u∈𝓝 0) (zero : ∀ᶠ x in 𝓝 0, x∈A → F x=x) (linearFix : ∀ x∈A,T x=x)
    (linear : SmoothRelativeGerm u A T) : SmoothRelativeGerm u A F := by
  obtain ⟨_,ep,small⟩ := threshold
  let g := fun x => T.symm (F x)
  have gf : g 0=0 := by simp [g,fix]
  have gd : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ ProjectionPlane) 0 := by
    apply (T.symm.toContinuousLinearMap.hasStrictFDerivAt.comp 0 der).congr_fderiv
    apply ContinuousLinearMap.ext;intro x;exact T.symm_apply_apply x
  have gs : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ g x :=
    smooth.mono (fun x hx => T.symm.toContinuousLinearMap.contDiff.contDiffAt.comp x hx)
  have fixg : ∀ᶠ x in 𝓝 (0:ProjectionPlane), x∈A → g x=x := zero.mono (fun x hx h => show g x=x from by
    change T.symm (F x)=x
    rw [hx h];exact T.injective ((T.apply_symm_apply _).trans (linearFix _ h).symm))
  have gl := small _ _ _ _ gf gd (by simpa using ep) gs hu fixg
  have total := gl.comp linear gf gd.continuousAt
  convert total using 1
  exact funext fun x => (T.apply_symm_apply (F x)).symm

/-- A smooth orientation-preserving local plane chart fixing the origin has
a global smooth extension as a germ, supported in any chosen neighborhood. -/
theorem smooth_positive_germ {u : Set ProjectionPlane} (hu : u∈𝓝 0)
    (F : ProjectionPlane → ProjectionPlane) (T : ProjectionPlane ≃L[ℝ] ProjectionPlane)
    (fix : F 0=0) (der : HasStrictFDerivAt F T.toContinuousLinearMap 0)
    (smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x)
    (pos : 0<pullPlaneDet (T (1,0)) (T (0,1))) : SmoothRelativeGerm u ∅ F := by
  obtain ⟨ε,ep,small⟩ := threshold
  let Good (P : PlaneMap) := SmoothRelativeGerm u ∅ P
  apply straighten T fix der smooth hu (by simp) (by simp)
  apply positive_plane_induction_radius (ε:ℝ) ep Good _ _ T.toContinuousLinearMap pos
  · intro P hp
    exact small _ _ _ _ (map_zero _) P.hasStrictFDerivAt hp (Eventually.of_forall fun _ => P.contDiff.contDiffAt) hu (by simp)
  · intro P Q hp hq
    exact hp.comp hq (map_zero _) P.continuous.continuousAt

/-- If the given local chart fixes a full horizontal arc through the origin,
one can preserve the entire horizontal axis during the global smooth motion. -/
theorem smooth_axis_germ {u : Set ProjectionPlane} (hu : u∈𝓝 0)
    (F : ProjectionPlane → ProjectionPlane) (T : ProjectionPlane ≃L[ℝ] ProjectionPlane)
    (fix : F 0=0) (der : HasStrictFDerivAt F T.toContinuousLinearMap 0)
    (smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ F x)
    (pos : 0<pullPlaneDet (T (1,0)) (T (0,1)))
    (same : ∀ᶠ x in 𝓝 (0:ProjectionPlane), x.2=0 → F x=x) (first : T (1,0)=(1,0)) :
    SmoothRelativeGerm u {x | x.2=0} F := by
  obtain ⟨ε,ep,small⟩ := threshold
  let axis := {x : ProjectionPlane | x.2=0}
  let b := (T (0,1)).1
  let d := (T (0,1)).2
  have mat : T.toContinuousLinearMap = tri b d := by
    apply ContinuousLinearMap.ext; rintro ⟨a,c⟩
    have decomp : ((a,c):ProjectionPlane)=a • (1,0)+c • (0,1) := by ext <;> simp
    have eq := congrArg T decomp
    rw [map_add,map_smul,map_smul,first] at eq
    change T (a,c)=_
    rw [eq,tri_apply];ext <;> simp [b,d,mul_comm]
  have hd : 0<d := by simpa [d,first,pullPlaneDet] using pos
  have lin (x : ProjectionPlane) (h : x∈axis) : T x=x := by
    change T.toContinuousLinearMap x=x;rw [mat,tri_apply];ext <;> simp [show x.2=0 from h]
  apply straighten T fix der smooth hu same lin
  change SmoothRelativeGerm u axis T.toContinuousLinearMap
  rw [mat]
  apply triangular_germ_induction (ε:ℝ) ep (fun P : PlaneMap => SmoothRelativeGerm u axis P) _ _ b d hd
  · intro P h hp
    exact small _ _ _ _ (map_zero _) P.hasStrictFDerivAt hp (Eventually.of_forall fun _ => P.contDiff.contDiffAt)
      hu (Eventually.of_forall h)
  · intro P Q hp hq;exact hp.comp hq (map_zero _) P.continuous.continuousAt

#print axioms smooth_positive_germ
#print axioms smooth_axis_germ
end
end KnotRemanence.MarkedPlane
