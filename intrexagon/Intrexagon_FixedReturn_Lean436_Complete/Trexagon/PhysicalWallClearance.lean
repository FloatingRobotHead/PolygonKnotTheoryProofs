import TrexagonCompat
import Trefoil.PhysicalTransition
import Trefoil.Clearance

namespace Trefoil.PhysicalWall
open Set Filter Metric
open scoped Topology RealInnerProductSpace

noncomputable def source (K : AnalyticKnot) (a t u : ℝ) : Space :=
  K.curve ((1-u)*t+u*a)-K.curve t

noncomputable def axis (K : AnalyticKnot) (a t : ℝ) := K.curve a-K.curve t

def sites (K : AnalyticKnot) (a t : ℝ) (I : Set ℝ) : Set Space :=
  {v | (∃ x ∈ I, v=x • axis K a t) ∧ ∃ s ∈ Icc a t, v=K.curve s-K.curve t}

theorem finite_sites (K : AnalyticKnot) (a t : ℝ) (I : Set ℝ) :
    (sites K a t I).Finite := by
  apply ((finite_line_hits K (K.curve t) (axis K a t) a t).image
      (fun s => K.curve s - K.curve t)).subset
  rintro v ⟨⟨x,_,vx⟩,s,hs,vs⟩
  refine ⟨s,⟨hs,x,?_⟩,vs.symm⟩
  rw [←vx,vs]; abel

def sweep (c : Space) (S : Set Space) : Set Space :=
  {w | ∃ k ∈ Icc (0:ℝ) 1, ∃ v ∈ S, w=(1-k) • c+k • v}

private theorem sweep_tube {eps : ℝ} (ep : 0 ≤ eps) {c : Space} (cp : ‖c‖ ≤ eps)
    {S : Set Space} (compact : IsCompact S) :
    sweep c (cthickening eps S) ⊆ cthickening eps (radial S) := by
  rintro w ⟨k,hk,v,hv,rfl⟩
  rw [compact.cthickening_eq_biUnion_closedBall ep] at hv
  obtain ⟨z,hz,zv⟩ := mem_iUnion₂.mp hv
  have near : ‖v-z‖ ≤ eps := by simpa [mem_closedBall,dist_eq_norm] using! zv
  apply mem_cthickening_of_dist_le _ (k • z) eps (radial S) ⟨(k,z),⟨hk,hz⟩,rfl⟩
  rw [dist_eq_norm,show (1-k) • c+k • v-k • z=(1-k) • c+k • (v-z) by rw [smul_sub]; abel]
  calc ‖(1-k) • c+k • (v-z)‖ ≤ _ := norm_add_le _ _
       _ = (1-k)*‖c‖+k*‖v-z‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
           abs_of_nonneg (sub_nonneg.mpr hk.2),abs_of_nonneg hk.1]
       _ ≤ (1-k)*eps+k*eps := add_le_add (mul_le_mul_of_nonneg_left cp (sub_nonneg.mpr hk.2))
           (mul_le_mul_of_nonneg_left near hk.1)
       _ = eps := by ring

theorem protected_spectators (K : AnalyticKnot) {a t u p : ℝ}
    (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1)) (exp : Exposed K a)
    (ordered : Aligned (source K a t) (axis K a t)) (hu : u ∈ Icc (0:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (hit : source K a t u=p • axis K a t) :
    let S := leftLoop (source K a t) (axis K a t) u p
    let T := rightLoop (source K a t) (axis K a t) u p
    let early := sites K a t (Ico 0 p)
    let late := sites K a t (Ioc p 1)
    ∃ eps>0, ∀ c : Space, ‖c‖ ≤ eps →
      Disjoint (sweep c (cthickening eps S)) (cthickening eps late) ∧
      Disjoint (sweep c (cthickening eps early)) (cthickening eps T) := by
  dsimp only
  let f := source K a t
  let d := axis K a t
  let S := leftLoop f d u p
  let T := rightLoop f d u p
  let early := sites K a t (Ico 0 p)
  let late := sites K a t (Ioc p 1)
  obtain ⟨n,_,support⟩ := exp
  let H := (innerSL ℝ n).toLinearMap
  have hd : 0 < H d := by
    change 0<⟪n,K.curve a-K.curve t⟫
    rw [inner_sub_right]
    linarith [support t (Cap.distinct_anchor K ha ht)]
  have dn : d ≠ 0 := by intro e; rw [e,map_zero] at hd; exact lt_irrefl _ hd
  have supporting (w : ℝ) (_ : w∈Icc (0:ℝ) 1) : H (f w) ≤ H d := by
    change ⟪n,K.curve ((1-w)*t+w*a)-K.curve t⟫ ≤ ⟪n,K.curve a-K.curve t⟫
    rw [inner_sub_right,inner_sub_right]
    by_cases e : K.curve ((1-w)*t+w*a) = K.curve a
    · rw [e]
    · exact sub_le_sub_right (support _ e).le _
  have cf : Continuous f := by
    have ck : Continuous K.curve := (K.analytic.contDiff (n:=1)).continuous
    exact (ck.comp (show Continuous (fun w : ℝ => (1-w)*t+w*a) by fun_prop)).sub continuous_const
  have outside : Disjoint (radial S) late := by
    apply disjoint_left.mpr
    rintro _ h ⟨⟨q,hq,rfl⟩,_⟩
    exact later_misses_cone H hd supporting ordered hu hp hit hq.1 h
  have before : Disjoint (radial early) T := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨k,v⟩,⟨hk,hv⟩,rfl⟩ ht'
    obtain ⟨⟨x,hx,rfl⟩,_⟩ := hv
    apply disjoint_left.mp (earlier_misses_stationary dn ordered hu hp hit hx.2) _ ht'
    refine ⟨k*x,⟨mul_nonneg hk.1 hx.1,?_⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_right hk.2 hx.1).trans_eq (one_mul x)
    · exact mul_smul k x d
  have cs : IsCompact S := leftLoop_compact cf ..
  have ct : IsCompact T := rightLoop_compact cf ..
  have ce : IsCompact early := (finite_sites K a t _).isCompact
  have cl : IsCompact late := (finite_sites K a t _).isCompact
  obtain ⟨r,hr,first⟩ := outside.exists_cthickenings (radial_compact cs) cl.isClosed
  obtain ⟨s,hs,second⟩ := before.exists_cthickenings (radial_compact ce) ct.isClosed
  let eps := min r s
  have pos : 0 < eps := lt_min hr hs
  refine ⟨eps,pos,?_⟩
  intro c small
  exact ⟨first.mono ((sweep_tube pos.le small cs).trans (cthickening_mono (min_le_left ..) _))
      (cthickening_mono (min_le_left ..) _),
    second.mono ((sweep_tube pos.le small ce).trans (cthickening_mono (min_le_right ..) _))
      (cthickening_mono (min_le_right ..) _)⟩

end Trefoil.PhysicalWall
