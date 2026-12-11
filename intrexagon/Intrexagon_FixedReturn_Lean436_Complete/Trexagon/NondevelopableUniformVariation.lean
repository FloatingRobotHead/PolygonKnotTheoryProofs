import TrexagonCompat
import NondevelopableUniformTrace

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Filter Metric GraphMetric CylinderGluing IntervalPartition OneHole.Extraction
open scoped Topology NNReal
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}
variable (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

theorem sourceIntervals_continuous (i : Fin (E.n+1)) :
    Continuous (fun h => B.sourceIntervals E h i) := by
  unfold sourceIntervals gapStart gapEnd
  split_ifs <;> fun_prop

theorem faceFractions_eval_continuous
    (j : WallData.Site (K:=K) (a:=a) (d:=d)) (v : Time) :
    Continuous (fun h => B.faceFractions j h v) :=
  continuous_eval.comp ((B.faceFractions_continuous j).prodMk continuous_const)

theorem movingReturnIntervals_continuous (i : Fin (E.m+1)) :
    Continuous (fun h => B.movingReturnIntervals E h i) := by
  unfold movingReturnIntervals
  apply Continuous.prodMk
  · unfold gapStart
    split_ifs with hi
    · exact B.faceFractions_eval_continuous (E.returned ⟨i.val-1,by omega⟩) 1
    · exact continuous_const
  · unfold gapEnd
    split_ifs with hi
    · exact B.faceFractions_eval_continuous (E.returned ⟨i.val,hi⟩) 0
    · exact continuous_const

theorem movingReturnIntervals_zero : B.movingReturnIntervals E 0=B.returnIntervals E := by
  have left (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
      B.faceFractions j 0 0=F.x j.val-(B.data j).radius := by
    rw [B.faceFractions_zero]
    norm_num [WallData.ChartedResolution.baseFraction]
    ring
  have right (j : WallData.Site (K:=K) (a:=a) (d:=d)) :
      B.faceFractions j 0 1=F.x j.val+(B.data j).radius := by
    rw [B.faceFractions_zero]
    norm_num [WallData.ChartedResolution.baseFraction]
  funext i
  simp only [movingReturnIntervals,returnIntervals,left,right,returnLeft,returnRight]
  rfl

noncomputable def movingReturnStart (h : ℝ) (i : Fin (E.m+1)) : Space :=
  edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h i).1

noncomputable def movingReturnEnd (h : ℝ) (i : Fin (E.m+1)) : Space :=
  edge (K.curve a) (K.curve (d+h)) (B.movingReturnIntervals E h i).2

theorem movingReturnStart_continuous (i : Fin (E.m+1)) :
    Continuous (fun h => B.movingReturnStart E h i) := by
  have cf := B.movingReturnIntervals_continuous E i
  have ck := (K.analytic.contDiff (n:=1)).continuous
  unfold movingReturnStart edge
  exact ((continuous_const.sub cf.fst).smul continuous_const).add
    (cf.fst.smul (ck.comp (continuous_const.add continuous_id)))

theorem movingReturnEnd_continuous (i : Fin (E.m+1)) :
    Continuous (fun h => B.movingReturnEnd E h i) := by
  have cf := B.movingReturnIntervals_continuous E i
  have ck := (K.analytic.contDiff (n:=1)).continuous
  unfold movingReturnEnd edge
  exact ((continuous_const.sub cf.snd).smul continuous_const).add
    (cf.snd.smul (ck.comp (continuous_const.add continuous_id)))

noncomputable def movingEdge (h : ℝ) (i : ExteriorIndex E) (s : ℝ) : Space :=
  Sum.elim (fun i => sourceEdge K (B.sourceIntervals E h i) s)
    (fun i => lineEdge (B.movingReturnStart E h i) (B.movingReturnEnd E h i) s) i

noncomputable def movingVelocity (h : ℝ) (i : ExteriorIndex E) (s : ℝ) : Space :=
  Sum.elim (fun i => sourceEdgeDerivative K (B.sourceIntervals E h i) s)
    (fun i => B.movingReturnEnd E h i-B.movingReturnStart E h i) i

theorem movingEdge_continuous (i : ExteriorIndex E) :
    Continuous (fun p : ℝ×ℝ => B.movingEdge E p.1 i p.2) := by
  have ck := (K.analytic.contDiff (n:=1)).continuous
  cases i with
  | inl i =>
    have cs := (B.sourceIntervals_continuous E i).comp (continuous_fst : Continuous (Prod.fst : ℝ×ℝ → ℝ))
    dsimp [movingEdge,sourceEdge]
    exact ck.comp (cs.fst.add (continuous_snd.mul (cs.snd.sub cs.fst)))
  | inr i =>
    have cp := (B.movingReturnStart_continuous E i).comp (continuous_fst : Continuous (Prod.fst : ℝ×ℝ → ℝ))
    have cq := (B.movingReturnEnd_continuous E i).comp (continuous_fst : Continuous (Prod.fst : ℝ×ℝ → ℝ))
    dsimp [movingEdge,lineEdge]
    fun_prop

theorem movingVelocity_continuous (i : ExteriorIndex E) :
    Continuous (fun p : ℝ×ℝ => B.movingVelocity E p.1 i p.2) := by
  have cd := (K.analytic.contDiff (n:=1)).continuous_deriv le_rfl
  cases i with
  | inl i =>
    have cs := (B.sourceIntervals_continuous E i).comp (continuous_fst : Continuous (Prod.fst : ℝ×ℝ → ℝ))
    dsimp [movingVelocity,sourceEdgeDerivative]
    exact (cs.snd.sub cs.fst).smul
      (cd.comp (cs.fst.add (continuous_snd.mul (cs.snd.sub cs.fst))))
  | inr i => exact ((B.movingReturnEnd_continuous E i).sub
      (B.movingReturnStart_continuous E i)).comp continuous_fst

theorem movingEdge_derivative (h : ℝ) (i : ExteriorIndex E) (s : ℝ) :
    HasDerivAt (B.movingEdge E h i) (B.movingVelocity E h i s) s := by
  cases i with
  | inl i => exact (sourcePiece_strict_derivative (K:=K) (B.sourceIntervals E h i) s).hasDerivAt
  | inr i =>
    change HasDerivAt (fun s : ℝ => B.movingReturnStart E h i+
      s • (B.movingReturnEnd E h i-B.movingReturnStart E h i)) _ s
    simpa only [one_smul,id_eq] using!
      ((hasDerivAt_id s).smul_const (B.movingReturnEnd E h i-B.movingReturnStart E h i)).const_add
        (B.movingReturnStart E h i)

theorem movingEdge_base (i : ExteriorIndex E) (s : Time) :
    B.movingEdge E 0 i s=B.baseExterior E i s := by
  cases i with
  | inl i => rfl
  | inr i =>
    change lineEdge (B.movingReturnStart E 0 i) (B.movingReturnEnd E 0 i) s=
      F.chordPiece (B.returnIntervals E i) s
    rw [F.chordPiece_as_lineEdge]
    simp only [movingReturnStart,movingReturnEnd,B.movingReturnIntervals_zero,add_zero]

theorem movingExterior_variation {ε : ℝ≥0} (positive : 0<ε) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ i,
      (∀ s, ‖B.movingExterior E h i s-B.baseExterior E i s‖≤(ε:ℝ)) ∧
      LipschitzWith ε (fun s => B.movingExterior E h i s-B.baseExterior E i s) := by
  have near (i : ExteriorIndex E) := c1_edge_variation
    (fun h => B.movingEdge E h i) (fun h => B.movingVelocity E h i)
    (B.movingEdge_continuous E i) (B.movingVelocity_continuous E i)
    (fun h s => B.movingEdge_derivative E h i s) 0 positive
  filter_upwards [Filter.eventually_all.mpr near] with h estimates
  intro i
  constructor
  · intro s
    have bound := ((estimates i).1 (s:ℝ) s.property).le
    rw [B.movingEdge_base,dist_eq_norm] at bound
    exact bound
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    have bound := (estimates i).2.dist_le_mul (x:=s.val) s.property (y:=t.val) t.property
    simpa only [B.movingEdge_base] using! bound

theorem baseExterior_lipschitz : ∃ M : ℝ≥0, ∀ i, LipschitzWith M (B.baseExterior E i) := by
  classical
  let D (i : ExteriorIndex E) : C(Time,Space) :=
    ⟨fun s => B.movingVelocity E 0 i s,by
      have ht : Continuous (fun s : Time => ((0:ℝ),s.val)) :=
        continuous_const.prodMk continuous_subtype_val
      have hc := (B.movingVelocity_continuous E i).comp ht
      exact hc⟩
  let M : ℝ≥0 := ∑ i, ‖D i‖₊
  have upper (i : ExteriorIndex E) : ‖D i‖₊≤M := by
    change ‖D i‖₊≤∑ j, ‖D j‖₊
    exact Finset.single_le_sum (fun j _ => (show (0:ℝ≥0) ≤ ‖D j‖₊ from zero_le)) (Finset.mem_univ i)
  refine ⟨M,?_⟩
  intro i
  have bounded (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖B.movingVelocity E 0 i s‖₊≤M := by
    have norm_bound := (D i).norm_coe_le_norm ⟨s,hs⟩
    have small : ‖B.movingVelocity E 0 i s‖₊≤‖D i‖₊ := norm_bound
    exact small.trans (upper i)
  have along : LipschitzOnWith M (B.movingEdge E 0 i) (Icc (0:ℝ) 1) :=
    (convex_Icc (0:ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun s _ => (B.movingEdge_derivative E 0 i s).hasDerivWithinAt) bounded
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [←B.movingEdge_base E i s,←B.movingEdge_base E i t]
  exact along.dist_le_mul (x:=s.val) s.property (y:=t.val) t.property

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
