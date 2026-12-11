import TrexagonCompat
import PhysicalWallPrivateArcs

namespace Trefoil.PhysicalWall
open Set Filter Metric
open scoped Topology
open private sweep_tube from PhysicalWallClearance

theorem earlier_later_ball_clearance (K : AnalyticKnot) {a t p : ℝ} (dn : axis K a t≠0) :
    ∃ eps>0, ∀ c : Space, ‖c‖≤eps →
      Disjoint (sweep c (cthickening eps (sites K a t (Ico 0 p))))
               (cthickening eps (sites K a t (Ioc p 1))) := by
  let early := sites K a t (Ico 0 p)
  let late := sites K a t (Ioc p 1)
  have ce : IsCompact early := (finite_sites K a t _).isCompact
  have cl : IsCompact late := (finite_sites K a t _).isCompact
  have separate : Disjoint (radial early) late := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨k,v⟩,⟨hk,hv⟩,rfl⟩ ⟨⟨y,hy,ey⟩,_⟩
    obtain ⟨⟨x,hx,rfl⟩,_⟩ := hv
    change k • (x • axis K a t)=y • axis K a t at ey
    rw [←mul_smul] at ey
    have eq := smul_left_injective ℝ dn ey
    have le : k*x≤x := (mul_le_mul_of_nonneg_right hk.2 hx.1).trans_eq (one_mul x)
    linarith [hx.2,hy.1]
  obtain ⟨eps,ep,away⟩ := separate.exists_cthickenings (radial_compact ce) cl.isClosed
  exact ⟨eps,ep,fun _ hc => away.mono_left (sweep_tube ep.le hc ce)⟩

private theorem sweep_mono {c : Space} {S T : Set Space} (st : S⊆T) : sweep c S⊆sweep c T := by
  rintro _ ⟨k,hk,v,hv,rfl⟩; exact ⟨k,hk,v,st hv,rfl⟩

theorem nearby_private_protection (K : AnalyticKnot) {a t u p : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (ex : Exposed K a)
    (aligned : Aligned (source K a t) (axis K a t)) (hu : u∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hit : source K a t u=p • axis K a t) :
    let s := (1-u)*t+u*a
    ∃ eps>0, ∀ᶠ z : (ℝ×ℝ)×(ℝ×ℝ) in 𝓝 ((s,t),(a,s)),
      let c := K.curve z.1.2-K.curve t
      let B := cthickening eps (sites K a t (Ico 0 p))
      let C := cthickening eps (sites K a t (Ioc p 1))
      Disjoint (sweep c B) (privateArc K t z.2 ∪ C) ∧
      Disjoint (sweep c (privateArc K t z.1)) C := by
  dsimp only
  obtain ⟨r,rp,loops⟩ := nearby_private_wall K ha ht ex aligned hu hp hit
  have dn : axis K a t≠0 := sub_ne_zero.mpr (Cap.distinct_anchor K ha ht).symm
  obtain ⟨s,sp,balls⟩ := earlier_later_ball_clearance (p:=p) K dn
  let eps := min r s
  have ep : 0<eps := lt_min rp sp
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have hc : Continuous (fun z : (ℝ×ℝ)×(ℝ×ℝ) => ‖K.curve z.1.2-K.curve t‖) :=
    ((ck.comp continuous_fst.snd).sub continuous_const).norm
  have small : ‖K.curve t-K.curve t‖<s := by simpa using! sp
  refine ⟨eps,ep,?_⟩
  filter_upwards [loops,hc.continuousAt.eventually_lt continuousAt_const small] with z h hz
  have bb := balls (K.curve z.1.2 - K.curve t) hz.le
  have er (I : Set ℝ) : cthickening eps (sites K a t I) ⊆ cthickening r (sites K a t I) :=
    cthickening_mono (min_le_left ..) _
  have es (I : Set ℝ) : cthickening eps (sites K a t I) ⊆ cthickening s (sites K a t I) :=
    cthickening_mono (min_le_right ..) _
  exact ⟨disjoint_union_right.mpr ⟨h.2.mono_left (sweep_mono (er _)),
      bb.mono (sweep_mono (es _)) (es _)⟩, h.1.mono_right (er _)⟩

end Trefoil.PhysicalWall
