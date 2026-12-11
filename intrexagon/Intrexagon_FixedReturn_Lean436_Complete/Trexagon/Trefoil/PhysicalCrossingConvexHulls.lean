import TrexagonCompat
import Trefoil.RoundPhysicalCrossing
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology RealInnerProductSpace
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
noncomputable section

private theorem round_ball_of_disjoint_hulls {S T : Set Space}
    (cs : IsCompact S) (ct : IsCompact T) (sn : S.Nonempty) (tn : T.Nonempty)
    (apart : Disjoint (closure (convexHull ℝ S)) (closure (convexHull ℝ T))) :
    ∃ (o : Space) (r : ℝ), 0<r ∧ (∀ x∈S, ‖x-o‖<r) ∧ ∀ y∈T, r<‖y-o‖ := by
  have compact : IsCompact (closure (convexHull ℝ S)) := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_closure,(isBounded_convexHull.mpr cs.isBounded).closure⟩
  obtain ⟨L,u,v,lo,gap,hi⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ S).closure compact (convex_convexHull ℝ T).closure isClosed_closure apart
  let n := (InnerProductSpace.toDual ℝ Space).symm L
  have repr (x : Space) : ⟪x,n⟫=L x := (real_inner_comm n x).trans InnerProductSpace.toDual_symm_apply
  obtain ⟨B,bound⟩ := cs.isBounded.exists_norm_le
  let k := (B^2+1)/(v-u)
  have kp : 0<k := div_pos (by positivity) (sub_pos.mpr gap)
  have scale : k*(v-u)=B^2+1 := div_mul_cancel₀ _ (sub_pos.mpr gap).ne'
  let o := -(k • n)
  have expand (x : Space) : ‖x-o‖^2=‖x‖^2+2*k*(L x)+‖k • n‖^2 := by
    rw [show x-o=x+k • n by simp [o],norm_add_sq_real,real_inner_smul_right,repr]; ring
  have less (x) (hx : x∈S) (y) (hy : y∈T) : ‖x-o‖<‖y-o‖ := by
    have small := lo x (subset_closure (subset_convexHull ℝ S hx))
    have large := hi y (subset_closure (subset_convexHull ℝ T hy))
    have separated := mul_lt_mul_of_pos_left (sub_lt_sub large small) kp
    have square : ‖x‖^2≤B^2 := by nlinarith [bound x hx,norm_nonneg x]
    have comp : ‖x-o‖^2<‖y-o‖^2 := by
      rw [expand,expand]
      nlinarith only [separated,scale,square,sq_nonneg ‖y‖]
    exact lt_of_not_ge (fun bad => (not_le_of_gt comp) (pow_le_pow_left₀ (norm_nonneg _) bad 2))
  have c : Continuous (fun x : Space => ‖x-o‖) := (continuous_id.sub continuous_const).norm
  obtain ⟨x,hx,upper⟩ := cs.exists_isMaxOn sn c.continuousOn
  obtain ⟨y,hy,lower⟩ := ct.exists_isMinOn tn c.continuousOn
  have lt := less x hx y hy
  exact ⟨o,(‖x-o‖+‖y-o‖)/2,by linarith [norm_nonneg (x-o)],
    fun z hz => (upper hz).trans_lt (by dsimp; linarith),fun z hz => lt_of_lt_of_le (by dsimp; linarith) (lower hz)⟩

private theorem linear_part_of_box (D : (ℝ × ℂ) ≃ₜ Space)
    (pres : ∀ p q (v : ℝ), D ((1-v) • p+v • q)=edge (D p) (D q) v) :
    ∃ V : (ℝ × ℂ) ≃L[ℝ] Space, ∀ p, V p=D p-D 0 := by
  let f (p : ℝ × ℂ) := D p-D 0
  have affine (p q : ℝ × ℂ) (v : ℝ) :
      f ((1-v) • p+v • q)=(1-v) • f p+v • f q := by
    dsimp only [f]; rw [pres]; unfold edge; module
  have scalar (v : ℝ) (p : ℝ × ℂ) : f (v • p)=v • f p := by
    simpa [show f 0=0 from sub_self _] using! affine 0 p v
  have add (p q : ℝ × ℂ) : f (p+q)=f p+f q := by
    have mid := affine p q (1/2)
    rw [show (1:ℝ)-1/2=1/2 by norm_num,←smul_add,scalar,←smul_add] at mid
    exact smul_right_injective _ (by norm_num : (1/2:ℝ)≠0) mid
  let A : (ℝ × ℂ) →ₗ[ℝ] Space := { toFun := f, map_add' := add, map_smul' := scalar }
  let J := D.trans (Homeomorph.subRight (D 0))
  let V := LinearEquiv.ofBijective A J.bijective
  exact ⟨V.toContinuousLinearEquiv,fun _ => rfl⟩

theorem crossing_of_disjoint_smoothing_hulls {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) (fan : Slide.SourceFan K E.a E.b)
    (affine : ∀ p q v, C.box E.b ((1-v) • p+v • q)=edge (C.box E.b p) (C.box E.b q) v)
    (dis : Disjoint (closure (convexHull ℝ (C.componentTrace E.b false)))
      (closure (convexHull ℝ (C.componentTrace E.b true)))) :
    ∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  have traces := C.smoothingCircles_trace.self_of_nhds.1
  have compact (e) : IsCompact (C.componentTrace E.b e) := (traces e).2 ▸ isCompact_range (traces e).1.continuous
  have inhabit (e) : (C.componentTrace E.b e).Nonempty := (traces e).2 ▸ range_nonempty _
  obtain ⟨o,r,rp,low,high⟩ := round_ball_of_disjoint_hulls (compact _) (compact _) (inhabit _) (inhabit _) dis
  obtain ⟨V,linear⟩ := linear_part_of_box _ affine
  have eq (x : Space) : V ((C.box E.b).symm x)-(o-C.box E.b 0)=x-o := by
    rw [linear,(C.box E.b).apply_symm_apply]; abel
  exact crossing_of_round_separation C fan V (o-C.box E.b 0) rp false
    (fun x hx => eq x ▸ low x hx) (fun x hx => eq x ▸ high x hx)

theorem Event.no_crossing_isotopy {K : AnalyticKnot} (E : Event K) :
    ¬∃ U∈𝓝[≠] E.b, ∀ s∈U, s<E.b → ∀ t∈U, E.b<t →
      AmbientIsotopic (E.D.family s) (E.D.family t) := by
  rintro ⟨U,nb,iso⟩
  have onLeft : 𝓝[<] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_lt h)
  have onRight : 𝓝[>] E.b ≤ 𝓝[≠] E.b := nhdsWithin_mono _ (fun _ h => ne_of_gt h)
  have leftU : ∀ᶠ s in 𝓝[<] E.b, s∈U := onLeft nb
  have rightU : ∀ᶠ s in 𝓝[>] E.b, s∈U := onRight nb
  obtain ⟨s,su,ps,sb⟩ := (leftU.and (((eventually_gt_nhds E.times.2.2.1).filter_mono
    (nhdsWithin_le_nhds (s:=Iio E.b))).and self_mem_nhdsWithin)).exists
  obtain ⟨t,tu,tq,bt⟩ := (rightU.and (((eventually_lt_nhds E.times.2.2.2.1).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi E.b))).and self_mem_nhdsWithin)).exists
  exact E.after t ⟨bt,tq⟩ ((iso s su sb t tu bt).symm.trans (E.before s ⟨ps,sb⟩))

theorem loss_forces_overlapping_smoothing_hulls {K : AnalyticKnot} (E : Event K)
    (fan : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow,
      (closure (convexHull ℝ (C.componentTrace E.b false)) ∩
        closure (convexHull ℝ (C.componentTrace E.b true))).Nonempty := by
  obtain ⟨C,affine⟩ := marked_crossing_chart_affine_center E.toCrossingWindow fan
  refine ⟨C,?_⟩
  by_contra empty
  exact Event.no_crossing_isotopy E (crossing_of_disjoint_smoothing_hulls C fan affine
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp empty)))

end
end Trefoil.OneHole.Extraction
