import Intrexagon.FixedReturn.StageResolution

/-!
# Opposite-status local resolutions at one selected ordered crossing

Finite event selection chooses the original stage and crossing before the
crossing-ball radius.  The actual analytic signed separation then selects
two nearby stages with opposite amplitude signs.  Their ambient comparisons
transfer the two knot statuses to the concrete bumped resolution traces.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

namespace OrderedWindows

theorem exists_selected_opposite_resolutions
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (short : f<a+1)
    (geometry : ∀i:Fin n,PrivateStageGeometry K W i)
    (planes : ∀_i:Fin n,AnchoredGoodCut K a f)
    (hits : ∀i,(planes i).normal (K.curve (W.left i))=(planes i).level)
    (finished : ∀i,¬ChordReturnCollision K a (W.left i) f (W.right i))
    (opposite : (IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
      (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) :
    ∃ (i:Fin n) (d₀:ℝ), d₀∈W.stageEvents K i ∧
      OriginalArcCut K a (W.left i) d₀ f (planes i) ∧
      ∀ δ:ℝ, 0<δ → ∃ (N:Space) (χ:ℝ→ℝ) (lam₀ mu₀ ampL ampR sourceL sourceR:ℝ),
        (planes i).normal N=1 ∧ (geometry i).height N=0 ∧
        lam₀∈Ioo (0:ℝ) 1 ∧ mu₀∈Ioo (0:ℝ) 1 ∧
        edge (K.curve (W.left i)) (K.curve d₀) lam₀=edge (K.curve a) (K.curve f) mu₀ ∧
        Continuous χ ∧ (∀x,χ x∈Icc (0:ℝ) 1) ∧
        Function.support χ ⊆ Ioo ((geometry i).height (K.curve (W.left i)))
          ((geometry i).height (K.curve d₀)) ∧
        χ ((geometry i).height (K.curve (W.left i))+
          lam₀*((geometry i).height (K.curve d₀)-(geometry i).height (K.curve (W.left i))))=1 ∧
        χ ((geometry i).height (K.curve (W.left i)))=0 ∧
        χ ((geometry i).height (K.curve (W.right i)))=0 ∧
        sourceL∈Ioo (W.left i) d₀ ∧ sourceR∈Ioo d₀ (W.right i) ∧ ampL*ampR<0 ∧
        (((IsUnknot ((geometry i).resolutionTrace d₀ ampL χ N)) ∧
          ¬IsUnknot ((geometry i).resolutionTrace d₀ ampR χ N)) ∨
         ((¬IsUnknot ((geometry i).resolutionTrace d₀ ampL χ N)) ∧
          IsUnknot ((geometry i).resolutionTrace d₀ ampR χ N))) ∧
        AmbientIsotopicFixing (W.fixedTrace K.curve i) (W.stageTrace K.curve i sourceL)
          ((geometry i).resolutionTrace d₀ ampL χ N) ∧
        AmbientIsotopicFixing (W.fixedTrace K.curve i) (W.stageTrace K.curve i sourceR)
          ((geometry i).resolutionTrace d₀ ampR χ N) ∧
        ((geometry i).resolutionTrace d₀ ampL χ N) \
            ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ =
          W.stageTrace K.curve i d₀ \ ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ ∧
        ((geometry i).resolutionTrace d₀ ampR χ N) \
            ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ =
          W.stageTrace K.curve i d₀ \ ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ ∧
        ∀amp:ℝ, edge (K.curve (W.left i)) (K.curve d₀) lam₀+amp • N∈
          (geometry i).resolutionTrace d₀ amp χ N := by
  obtain ⟨i,d₀,event,cut,p,q,lp,pd,dq,qr,_,statuses⟩ :=
    W.exists_ordinary_change_of_private_stages short geometry planes hits finished opposite
  refine ⟨i,d₀,event,cut,?_⟩
  intro δ radius
  have inside : d₀∈Ioo (W.left i) (W.right i) := ⟨lp.trans pd,dq.trans qr⟩
  obtain ⟨N,lam,mu,z,χ,normalN,horizontal,hlam,hmu,crossing,_,central,derivative,
    derivative_nonzero,continuous,bounds,prefixSupport,plateau,leftZero,rightZero,atBump,near⟩ :=
      (geometry i).actual_stage_crossing_ball_resolutions cut inside radius
  obtain ⟨σ,σpos,left_sign,right_sign⟩ := simple_zero_crosses derivative central derivative_nonzero
  obtain ⟨e,epos,nearby⟩ := Metric.mem_nhds_iff.mp near
  let η := min (d₀-p) (min (q-d₀) (min σ e))
  have ηpos : 0<η := lt_min (sub_pos.mpr pd)
    (lt_min (sub_pos.mpr dq) (lt_min σpos epos))
  let h := η/2
  have hp : 0<h := half_pos ηpos
  have hs : h<η := half_lt_self ηpos
  have before : h<d₀-p := hs.trans_le (min_le_left _ _)
  have after : h<q-d₀ := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have sign_small : h<σ := hs.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have motion_small : h<e := hs.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have left_interval : d₀-h∈Ioo p d₀ := ⟨by linarith,by linarith⟩
  have right_interval : d₀+h∈Ioo d₀ q := ⟨by linarith,by linarith⟩
  have left_near : d₀-h∈ball d₀ e := by
    rw [mem_ball,Real.dist_eq,show d₀-h-d₀ = -h by ring,abs_neg,abs_of_pos hp]
    exact motion_small
  have right_near : d₀+h∈ball d₀ e := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hp]
    exact motion_small
  obtain ⟨_,left_motion,left_outside⟩ := nearby left_near left_interval.2.ne
  obtain ⟨_,right_motion,right_outside⟩ := nearby right_near right_interval.1.ne'
  have opposite_amplitudes : z (d₀-h)*z (d₀+h)<0 := by
    have left := left_sign (d₀-h) ⟨by linarith,by linarith⟩
    have right := right_sign (d₀+h) ⟨by linarith,by linarith⟩
    let m := lam d₀*(planes i).normal (deriv K.curve d₀)
    have product : (z (d₀-h)*z (d₀+h))*(m*m)<0 := by
      convert mul_neg_of_neg_of_pos left right using 1 <;> ring
    by_contra nonnegative
    have weak := mul_nonneg (le_of_not_gt nonnegative) (mul_self_nonneg m)
    exact (not_lt_of_ge weak) product
  have resolved_statuses :
      (IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀-h)) χ N) ∧
        ¬IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀+h)) χ N)) ∨
      (¬IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀-h)) χ N) ∧
        IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀+h)) χ N)) := by
    rcases statuses with ⟨left,right⟩ | ⟨left,right⟩
    · exact Or.inl ⟨left_motion.forget.symm.trans (left _ left_interval),
        fun yes => right _ right_interval (right_motion.forget.trans yes)⟩
    · exact Or.inr ⟨fun yes => left _ left_interval (left_motion.forget.trans yes),
        right_motion.forget.symm.trans (right _ right_interval)⟩
  exact ⟨N,χ,lam d₀,mu d₀,z (d₀-h),z (d₀+h),d₀-h,d₀+h,
    normalN,horizontal,hlam,hmu,crossing,continuous,bounds,prefixSupport,plateau,leftZero,rightZero,
    ⟨lp.trans left_interval.1,left_interval.2⟩,⟨right_interval.1,right_interval.2.trans qr⟩,
    opposite_amplitudes,resolved_statuses,left_motion,right_motion,left_outside,right_outside,atBump⟩

/-- Choose the ordinary crossing, transverse direction, and crossing
fractions once.  The two opposite-status resolutions can then be localized
inside any crossing ball and any open private-height neighborhood of the
crossing, with both signed amplitudes arbitrarily small. -/
theorem exists_selected_uniform_opposite_resolutions
    {K : AnalyticKnot} {a f : ℝ} {n : ℕ} (W : OrderedWindows a f n)
    (short : f<a+1)
    (geometry : ∀i:Fin n,PrivateStageGeometry K W i)
    (planes : ∀_i:Fin n,AnchoredGoodCut K a f)
    (hits : ∀i,(planes i).normal (K.curve (W.left i))=(planes i).level)
    (finished : ∀i,¬ChordReturnCollision K a (W.left i) f (W.right i))
    (opposite : (IsUnknot (W.prefixTrace K.curve 0) ∧ ¬IsUnknot (W.prefixTrace K.curve n)) ∨
      (¬IsUnknot (W.prefixTrace K.curve 0) ∧ IsUnknot (W.prefixTrace K.curve n))) :
    ∃ (i:Fin n) (d₀:ℝ) (N:Space) (lam₀ mu₀:ℝ), d₀∈W.stageEvents K i ∧
      OriginalArcCut K a (W.left i) d₀ f (planes i) ∧
      (planes i).normal N=1 ∧ (geometry i).height N=0 ∧
      lam₀∈Ioo (0:ℝ) 1 ∧ mu₀∈Ioo (0:ℝ) 1 ∧
      edge (K.curve (W.left i)) (K.curve d₀) lam₀=edge (K.curve a) (K.curve f) mu₀ ∧
      ∀ δ supportL supportU amplitudeBound : ℝ, 0<δ →
        (geometry i).height (K.curve (W.left i))+
          lam₀*((geometry i).height (K.curve d₀)-(geometry i).height (K.curve (W.left i)))∈
            Ioo supportL supportU → 0<amplitudeBound →
        ∃ (χ:ℝ→ℝ) (ampL ampR sourceL sourceR:ℝ),
          Continuous χ ∧ (∀x,χ x∈Icc (0:ℝ) 1) ∧
          Function.support χ ⊆ Ioo ((geometry i).height (K.curve (W.left i)))
            ((geometry i).height (K.curve d₀)) ∧
          Function.support χ ⊆ Ioo supportL supportU ∧
          χ ((geometry i).height (K.curve (W.left i))+
            lam₀*((geometry i).height (K.curve d₀)-(geometry i).height (K.curve (W.left i))))=1 ∧
          χ ((geometry i).height (K.curve (W.left i)))=0 ∧
          χ ((geometry i).height (K.curve (W.right i)))=0 ∧
          sourceL∈Ioo (W.left i) d₀ ∧ sourceR∈Ioo d₀ (W.right i) ∧ ampL*ampR<0 ∧
          |ampL|<amplitudeBound ∧ |ampR|<amplitudeBound ∧
          (((IsUnknot ((geometry i).resolutionTrace d₀ ampL χ N)) ∧
            ¬IsUnknot ((geometry i).resolutionTrace d₀ ampR χ N)) ∨
           ((¬IsUnknot ((geometry i).resolutionTrace d₀ ampL χ N)) ∧
            IsUnknot ((geometry i).resolutionTrace d₀ ampR χ N))) ∧
          AmbientIsotopicFixing (W.fixedTrace K.curve i) (W.stageTrace K.curve i sourceL)
            ((geometry i).resolutionTrace d₀ ampL χ N) ∧
          AmbientIsotopicFixing (W.fixedTrace K.curve i) (W.stageTrace K.curve i sourceR)
            ((geometry i).resolutionTrace d₀ ampR χ N) ∧
          ((geometry i).resolutionTrace d₀ ampL χ N) \
              ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ =
            W.stageTrace K.curve i d₀ \ ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ ∧
          ((geometry i).resolutionTrace d₀ ampR χ N) \
              ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ =
            W.stageTrace K.curve i d₀ \ ball (edge (K.curve (W.left i)) (K.curve d₀) lam₀) δ ∧
          ∀amp:ℝ, edge (K.curve (W.left i)) (K.curve d₀) lam₀+amp • N∈
            (geometry i).resolutionTrace d₀ amp χ N := by
  obtain ⟨i,d₀,event,cut,p,q,lp,pd,dq,qr,_,statuses⟩ :=
    W.exists_ordinary_change_of_private_stages short geometry planes hits finished opposite
  have inside : d₀∈Ioo (W.left i) (W.right i) := ⟨lp.trans pd,dq.trans qr⟩
  obtain ⟨N,lam,mu,z,normalN,horizontal,hlam,hmu,crossing,_,central,derivative,
    derivative_nonzero,uniform⟩ := (geometry i).actual_stage_uniform_resolutions cut inside
  refine ⟨i,d₀,N,lam d₀,mu d₀,event,cut,normalN,horizontal,hlam,hmu,crossing,?_⟩
  intro δ supportL supportU amplitudeBound radius supportWindow amplitudePositive
  obtain ⟨χ,continuous,bounds,prefixSupport,requestedSupport,plateau,leftZero,rightZero,atBump,near⟩ :=
    uniform δ supportL supportU amplitudeBound radius supportWindow amplitudePositive
  obtain ⟨σ,σpos,left_sign,right_sign⟩ := simple_zero_crosses derivative central derivative_nonzero
  obtain ⟨e,epos,nearby⟩ := Metric.mem_nhds_iff.mp near
  let η := min (d₀-p) (min (q-d₀) (min σ e))
  have ηpos : 0<η := lt_min (sub_pos.mpr pd)
    (lt_min (sub_pos.mpr dq) (lt_min σpos epos))
  let h := η/2
  have hp : 0<h := half_pos ηpos
  have hs : h<η := half_lt_self ηpos
  have before : h<d₀-p := hs.trans_le (min_le_left _ _)
  have after : h<q-d₀ := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have sign_small : h<σ := hs.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have motion_small : h<e := hs.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have left_interval : d₀-h∈Ioo p d₀ := ⟨by linarith,by linarith⟩
  have right_interval : d₀+h∈Ioo d₀ q := ⟨by linarith,by linarith⟩
  have left_near : d₀-h∈ball d₀ e := by
    rw [mem_ball,Real.dist_eq,show d₀-h-d₀ = -h by ring,abs_neg,abs_of_pos hp]
    exact motion_small
  have right_near : d₀+h∈ball d₀ e := by
    rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hp]
    exact motion_small
  obtain ⟨_,left_small,left_motion,left_outside⟩ := nearby left_near left_interval.2.ne
  obtain ⟨_,right_small,right_motion,right_outside⟩ := nearby right_near right_interval.1.ne'
  have opposite_amplitudes : z (d₀-h)*z (d₀+h)<0 := by
    have left := left_sign (d₀-h) ⟨by linarith,by linarith⟩
    have right := right_sign (d₀+h) ⟨by linarith,by linarith⟩
    let m := lam d₀*(planes i).normal (deriv K.curve d₀)
    have product : (z (d₀-h)*z (d₀+h))*(m*m)<0 := by
      convert mul_neg_of_neg_of_pos left right using 1 <;> ring
    by_contra nonnegative
    have weak := mul_nonneg (le_of_not_gt nonnegative) (mul_self_nonneg m)
    exact (not_lt_of_ge weak) product
  have resolved_statuses :
      (IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀-h)) χ N) ∧
        ¬IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀+h)) χ N)) ∨
      (¬IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀-h)) χ N) ∧
        IsUnknot ((geometry i).resolutionTrace d₀ (z (d₀+h)) χ N)) := by
    rcases statuses with ⟨left,right⟩ | ⟨left,right⟩
    · exact Or.inl ⟨left_motion.forget.symm.trans (left _ left_interval),
        fun yes => right _ right_interval (right_motion.forget.trans yes)⟩
    · exact Or.inr ⟨fun yes => left _ left_interval (left_motion.forget.trans yes),
        right_motion.forget.symm.trans (right _ right_interval)⟩
  exact ⟨χ,z (d₀-h),z (d₀+h),d₀-h,d₀+h,
    continuous,bounds,prefixSupport,requestedSupport,plateau,leftZero,rightZero,
    ⟨lp.trans left_interval.1,left_interval.2⟩,⟨right_interval.1,right_interval.2.trans qr⟩,
    opposite_amplitudes,left_small,right_small,resolved_statuses,
    left_motion,right_motion,left_outside,right_outside,atBump⟩

end OrderedWindows
end
end Trefoil.FixedReturn
