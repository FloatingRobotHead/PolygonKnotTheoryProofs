import ResolvedExteriorHeights
import DiskAlignedAfter
namespace KnotRemanence.Oriented.Progress.ExteriorLayers
open Set Topology PullValue
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private abbrev CircleTime := AddCircle (1:ℝ)

/-- Glue actual resolved corners after an increasing change of source clock.
Only the endpoint values at named visits are tested, while the isotopy compares
the entire knot. The real clock is needed only on [0,1]. -/
theorem compare_reclocked_after_motion {A : Type*} [Fintype A] (L : DescendingOutsideIntervals A)
    (in01 : ∀ j, 0<L.left j ∧ L.right j<1) {V : Set ℝ} (fin : V.Finite) (inside : V ⊆ Ioo (0:ℝ) 1)
    (apart : Disjoint V L.outside) (g : ℝ → ℝ)
    {m n : ℕ} (S : OneHole.PeriodicShadow m) (T : OneHole.PeriodicShadow n)
    (f : ℝ ≃ₜ ℝ) (mono : StrictMono f) (f0 : f 0=0) (f1 : f 1=1)
    (P Q : AmbientIsotopy ProjectionPlane)
    {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane}
    (disk : DiskPeriod L r chart (P.homeomorph 1 ∘ S.curve) (Q.homeomorph 1 ∘ (T.curve ∘ f))) (b : Fin m → Bool) (c : Fin n → Bool)
    (src : ∀ i, S.visit i ∈ V ∪ L.outside) (dst : ∀ j, f.symm (T.visit j) ∈ V ∪ L.outside)
    (sbit : fits S b (siteValue L g)) (tbit : fits T c (siteValue L g ∘ f.symm)) :
    SameOrientedType (closedSource 1 0 (S.lift b)) (closedSource 1 0 (T.lift c)) := by
  classical
  obtain ⟨h,ch,ph,clk,hg⟩ := periodic_height L in01 fin inside apart g
  have eval (t : ℝ) (mem : t ∈ V ∪ L.outside) : h t = siteValue L g t := by
    by_cases ho : t ∈ L.outside
    · simpa [siteValue,ho] using clk _ ho
    · simpa [siteValue,ho] using hg _ (mem.resolve_right ho)
  obtain ⟨e,pos,ev⟩ := clock_of_interval f f.continuous mono f0 f1
  have end0 : f.symm 0=0 := (congrArg f.symm f0).symm.trans (f.symm_apply_apply 0)
  have end1 : f.symm 1=1 := (congrArg f.symm f1).symm.trans (f.symm_apply_apply 1)
  have he : (h ∘ f.symm) 0 = (h ∘ f.symm) 1 := by simp only [Function.comp_apply,end0,end1];simpa using (ph 0).symm
  let K := AddCircle.liftIco 1 0 (h ∘ f.symm)
  let k (t : ℝ) := K (t : CircleTime)
  have ck : Continuous k := (AddCircle.liftIco_zero_continuous he
    (ch.comp f.symm.continuous).continuousOn).comp (AddCircle.continuous_mk' (1:ℝ))
  have pk : Function.Periodic k 1 := fun t => by unfold k;rw [AddCircle.coe_add_period]
  have ek (t : ℝ) (ht : t ∈ Ico 0 1) : k t = h (f.symm t) := AddCircle.liftIco_zero_coe_apply ht
  have fs : fits S b h := by intro i; simp only [eval _ (src _)]; exact sbit i
  have ft : fits T c k := by
    intro i
    simp only [ek _ (T.inPeriod _),eval _ (dst _)]
    exact tbit i
  obtain ⟨U,us⟩ := ambientRelated_symm (canonical_height S b h ch ph fs)
  obtain ⟨M,mc⟩ := compare_after_motion S.smooth.continuous (T.smooth.continuous.comp f.continuous) h ch P Q hr disk clk
  obtain ⟨N,nt⟩ := canonical_height T c k ck pk ft
  refine ⟨e,pos,(U.trans M).trans N,fun x => ?_⟩
  change N.homeomorph 1 (M.homeomorph 1 (U.homeomorph 1 _)) = _
  rw [us]
  change N.homeomorph 1 (M.homeomorph 1 (closedSource 1 0 (fun t => pullPoint (S.curve t).1 (S.curve t).2 (h t)) x)) = closedSource 1 0 (T.lift c) (e x)
  rw [mc]
  apply Eq.trans _ (nt (e x))
  apply congrArg (N.homeomorph 1)
  let u := (AddCircle.equivIco (1:ℝ) 0 x).val
  have hu : u ∈ Ico (0:ℝ) 1 := by simpa [u] using (AddCircle.equivIco (1:ℝ) 0 x).property
  have ex : (u : CircleTime) = x := AddCircle.coe_equivIco
  have hf : f u ∈ Ico (0:ℝ) 1 := ⟨f0 ▸ mono.monotone hu.1,f1 ▸ mono hu.2⟩
  rw [←ex,ev u hu]
  unfold closedSource
  rw [AddCircle.liftIco_zero_coe_apply hu,AddCircle.liftIco_zero_coe_apply hf]
  change pullPoint _ _ (h u) = pullPoint _ _ (k (f u))
  rw [ek (f u) hf,f.symm_apply_apply]
  rfl

/-- Glue actual resolved corners after an increasing change of source clock.
Only the endpoint values at named visits are tested, while the isotopy compares
the entire knot. The real clock is needed only on [0,1]. -/
theorem compare_reclocked {A : Type*} [Fintype A] (L : DescendingOutsideIntervals A)
    (in01 : ∀ j, 0<L.left j ∧ L.right j<1) {V : Set ℝ} (fin : V.Finite) (inside : V ⊆ Ioo (0:ℝ) 1)
    (apart : Disjoint V L.outside) (g : ℝ → ℝ)
    {m n : ℕ} (S : OneHole.PeriodicShadow m) (T : OneHole.PeriodicShadow n)
    (f : ℝ ≃ₜ ℝ) (mono : StrictMono f) (f0 : f 0=0) (f1 : f 1=1)
    {r : ℝ} (hr : 0<r) {chart : ProjectionPlane ≃ₜ ProjectionPlane}
    (disk : DiskPeriod L r chart S.curve (T.curve ∘ f)) (b : Fin m → Bool) (c : Fin n → Bool)
    (src : ∀ i, S.visit i ∈ V ∪ L.outside) (dst : ∀ j, f.symm (T.visit j) ∈ V ∪ L.outside)
    (sbit : fits S b (siteValue L g)) (tbit : fits T c (siteValue L g ∘ f.symm)) :
    SameOrientedType (closedSource 1 0 (S.lift b)) (closedSource 1 0 (T.lift c)) :=
  compare_reclocked_after_motion L in01 fin inside apart g S T f mono f0 f1 (.refl _) (.refl _) hr disk b c src dst sbit tbit

#print axioms compare_reclocked_after_motion
#print axioms compare_reclocked
end
end KnotRemanence.Oriented.Progress.ExteriorLayers
