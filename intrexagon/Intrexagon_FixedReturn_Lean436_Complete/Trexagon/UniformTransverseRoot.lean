import TrexagonCompat
import AffineRibbonSphere

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem uniform_positive_transverse_root
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (f df : ℝ × X → ℝ) (continuousF : Continuous f) {s₀ : ℝ} {x₀ : X}
    (interior : s₀∈Ioo (0:ℝ) 1)
    (onlyZero : ∀ s∈Icc (0:ℝ) 1, f (s,x₀)=0 ↔ s=s₀)
    (continuousD : ContinuousAt df (s₀,x₀)) (positive : 0<df (s₀,x₀))
    (derivative : ∀ᶠ p : ℝ × X in 𝓝 (s₀,x₀),
      HasDerivAt (fun s => f (s,p.2)) (df p) p.1) :
    ∃ (η : ℝ) (hη : 0<η),
      ∃ root : closedBall x₀ η → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : closedBall x₀ η, ∀ s∈Icc (0:ℝ) 1,
          f (s,u.val)=0 ↔ s=(root u).val) ∧
        (∀ u : closedBall x₀ η, 0<df ((root u).val,u.val)) ∧
        (root ⟨x₀,mem_closedBall_self hη.le⟩).val=s₀ := by
  have atZero : f (s₀,x₀)=0 := (onlyZero s₀ (Ioo_subset_Icc_self interior)).mpr rfl
  have positiveNear : ∀ᶠ p in 𝓝 (s₀,x₀), 0<df p :=
    continuousD.eventually (Ioi_mem_nhds positive)
  obtain ⟨δ,δpos,nearData⟩ := Metric.mem_nhds_iff.mp (derivative.and positiveNear)
  let h := min δ (min s₀ (1-s₀))/2
  have hpos : 0<h := half_pos (lt_min δpos (lt_min interior.1 (sub_pos.mpr interior.2)))
  have hδ : h<δ := (half_lt_self (lt_min δpos
    (lt_min interior.1 (sub_pos.mpr interior.2)))).trans_le (min_le_left ..)
  have hs : h<s₀ := (half_lt_self (lt_min δpos
    (lt_min interior.1 (sub_pos.mpr interior.2)))).trans_le
      ((min_le_right ..).trans (min_le_left ..))
  have he : h<1-s₀ := (half_lt_self (lt_min δpos
    (lt_min interior.1 (sub_pos.mpr interior.2)))).trans_le
      ((min_le_right ..).trans (min_le_right ..))
  let l := s₀-h
  let r := s₀+h
  have order : 0<l ∧ l<s₀ ∧ s₀<r ∧ r<1 := by
    dsimp [l,r]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have lr : l<r := order.2.1.trans order.2.2.1
  have region {s : ℝ} {u : X} (ss : s∈Icc l r) (uu : dist u x₀<h) :
      (s,u)∈ball (s₀,x₀) δ := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,uu.trans hδ⟩
    rw [Real.dist_eq,abs_lt]
    dsimp [l,r] at ss
    constructor <;> linarith [ss.1,ss.2]
  have mono {u : X} (uu : dist u x₀<h) :
      StrictMonoOn (fun s => f (s,u)) (Icc l r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      ((continuousF.comp (continuous_id.prodMk continuous_const)).continuousOn)
    intro s ss
    obtain ⟨hd,hp⟩ := nearData (region (interior_subset ss) uu)
    change 0<deriv (fun s => f (s,u)) s
    rw [hd.deriv]
    exact hp
  have atOneNear : dist x₀ x₀<h := by simpa using! hpos
  have atLeft : f (l,x₀)<0 := by
    rw [←atZero]
    exact mono atOneNear (left_mem_Icc.mpr lr.le)
      ⟨order.2.1.le,order.2.2.1.le⟩ order.2.1
  have atRight : 0<f (r,x₀) := by
    rw [←atZero]
    exact mono atOneNear ⟨order.2.1.le,order.2.2.1.le⟩
      (right_mem_Icc.mpr lr.le) order.2.2.1
  have leftNear : ∀ᶠ u in 𝓝 x₀, f (l,u)<0 :=
    (continuousF.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
      (Iio_mem_nhds atLeft)
  have rightNear : ∀ᶠ u in 𝓝 x₀, 0<f (r,u) :=
    (continuousF.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually
      (Ioi_mem_nhds atRight)
  let E := Icc (0:ℝ) l ∪ Icc r 1
  have compactE : IsCompact E := isCompact_Icc.union isCompact_Icc
  have noZeroNear : ∀ᶠ u in 𝓝 x₀, ∀ s∈E, f (s,u)≠0 := by
    apply compactE.eventually_forall_of_forall_eventually
    intro s ss
    have sin : s∈Icc (0:ℝ) 1 := by
      rcases ss with left|right
      · exact ⟨left.1,left.2.trans order.2.1.le |>.trans interior.2.le⟩
      · exact ⟨order.1.le.trans (order.2.1.le.trans (order.2.2.1.le.trans right.1)),right.2⟩
    have sn : s≠s₀ := by
      intro eq
      subst s
      rcases ss with left|right
      · exact (not_le_of_gt order.2.1) left.2
      · exact (not_le_of_gt order.2.2.1) right.1
    have fn : f (s,x₀)≠0 := fun eq => sn ((onlyZero s sin).mp eq)
    have co : ContinuousAt (fun p : X × ℝ => f (p.2,p.1)) (x₀,s) :=
      (continuousF.comp continuous_swap).continuousAt
    exact co.eventually (show {y : ℝ | y≠0}∈𝓝 (f (s,x₀)) from
      isClosed_singleton.isOpen_compl.mem_nhds fn)
  have near : ∀ᶠ u in 𝓝 x₀, dist u x₀<h ∧ f (l,u)<0 ∧
      0<f (r,u) ∧ ∀ s∈E, f (s,u)≠0 :=
    (show ∀ᶠ u in 𝓝 x₀, dist u x₀<h from ball_mem_nhds x₀ hpos).and
      (leftNear.and (rightNear.and noZeroNear))
  obtain ⟨ρ,ρpos,good⟩ := Metric.mem_nhds_iff.mp near
  let η := ρ/2
  have ηpos : 0<η := half_pos ρpos
  have ηρ : η<ρ := half_lt_self ρpos
  have inside (u : closedBall x₀ η) : u.val∈ball x₀ ρ :=
    u.property.trans_lt ηρ
  letI : CompactSpace (closedBall x₀ η) := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ η)
  obtain ⟨root,continuousRoot,rootZero,rootInterior⟩ := continuous_monotone_root
    (fun (u : closedBall x₀ η) s => f (s,u.val)) lr
    (continuousF.comp (continuous_subtype_val.comp continuous_snd |>.prodMk
      (continuous_subtype_val.comp continuous_fst)))
    (fun u => mono (good (inside u)).1)
    (fun u => ⟨(good (inside u)).2.1,(good (inside u)).2.2.1⟩)
  let root' (u : closedBall x₀ η) : Ioo (0:ℝ) 1 := ⟨root u,
    order.1.trans (rootInterior u).1,(rootInterior u).2.trans order.2.2.2⟩
  have exactRoot (u : closedBall x₀ η) (s : ℝ) (ss : s∈Icc (0:ℝ) 1) :
      f (s,u.val)=0 ↔ s=(root' u).val := by
    constructor
    · intro eq
      have middle : s∈Icc l r := by
        constructor
        · by_cases sl : l≤s
          · exact sl
          · exact False.elim ((good (inside u)).2.2.2 s
              (Or.inl ⟨ss.1,(not_le.mp sl).le⟩) eq)
        · by_cases sr : s≤r
          · exact sr
          · exact False.elim ((good (inside u)).2.2.2 s
              (Or.inr ⟨(not_le.mp sr).le,ss.2⟩) eq)
      exact (mono (good (inside u)).1).injOn middle (root u).property
        (eq.trans (rootZero u).symm)
    · intro eq
      rw [eq]
      exact rootZero u
  refine ⟨η,ηpos,root',
    (continuous_subtype_val.comp continuousRoot).subtype_mk _,exactRoot,
    (fun u => (nearData (region (root u).property (good (inside u)).1)).2),?_⟩
  exact ((exactRoot ⟨x₀,mem_closedBall_self ηpos.le⟩ s₀
    (Ioo_subset_Icc_self interior)).mp atZero).symm

theorem uniform_transverse_root
    {X : Type*} [MetricSpace X] [ProperSpace X]
    (f df : ℝ × X → ℝ) (continuousF : Continuous f) {s₀ : ℝ} {x₀ : X}
    (interior : s₀∈Ioo (0:ℝ) 1)
    (onlyZero : ∀ s∈Icc (0:ℝ) 1, f (s,x₀)=0 ↔ s=s₀)
    (continuousD : ContinuousAt df (s₀,x₀)) (nonzero : df (s₀,x₀)≠0)
    (derivative : ∀ᶠ p : ℝ × X in 𝓝 (s₀,x₀),
      HasDerivAt (fun s => f (s,p.2)) (df p) p.1) :
    ∃ (η : ℝ) (hη : 0<η),
      ∃ root : closedBall x₀ η → Ioo (0:ℝ) 1, Continuous root ∧
        (∀ u : closedBall x₀ η, ∀ s∈Icc (0:ℝ) 1,
          f (s,u.val)=0 ↔ s=(root u).val) ∧
        (∀ u : closedBall x₀ η, df ((root u).val,u.val)≠0) ∧
        (root ⟨x₀,mem_closedBall_self hη.le⟩).val=s₀ := by
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · obtain ⟨η,hη,root,co,exactRoot,transverse,last⟩ := uniform_positive_transverse_root
      (fun p => -f p) (fun p => -df p) continuousF.neg interior
      (fun s hs => by simpa only [neg_eq_zero] using! onlyZero s hs)
      continuousD.neg (neg_pos.mpr negative) (derivative.mono fun p hp => hp.neg)
    refine ⟨η,hη,root,co,fun u s hs => by simpa only [neg_eq_zero] using! exactRoot u s hs,
      fun u => ?_,last⟩
    exact (neg_pos.mp (transverse u)).ne
  · obtain ⟨η,hη,root,co,exactRoot,transverse,last⟩ := uniform_positive_transverse_root
      f df continuousF interior onlyZero continuousD positive derivative
    exact ⟨η,hη,root,co,exactRoot,fun u => (transverse u).ne',last⟩

end
end Trefoil.Tangle
