import TrexagonCompat
import SplitBandMarkedContraction
import SplitBandCoreClearance
import PrivateRadialClearance

namespace Trefoil.OneHole.Extraction
open Set Metric Filter
open scoped Topology
noncomputable section

theorem PrivateCut.marked_sphere_at_small_scales {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) {η : ℝ} (ep : 0<η) :
    let A := K.curve a
    let B := K.curve b
    let M := (1/2:ℝ) • (B+K.curve r)
    let tr := (fun y : Space => y-A)
    ∃ ε ∈ Ioo (0:ℝ) η, ∃ ρ>0, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈tr '' (shifted M ε '' closedArc K r b) → H t x=x) ∧
      H 1 '' (tr '' closedArc K a l) ⊆ ball 0 ρ ∧
      Disjoint (closedBall 0 ρ) (tr '' (shifted M ε '' closedArc K r b)) ∧
      sphere 0 ρ ∩ (H 1 '' (SplitBand.returnSegment (tr B) ∪
        edge (tr B) (tr (shifted M ε B)) '' Icc 0 1)) = {(ρ/‖tr B‖) • tr B} := by
  dsimp only
  let A := K.curve a
  let B := K.curve b
  let M := (1/2:ℝ) • (B+K.curve r)
  let tr (y : Space) := y-A
  let S := tr '' closedArc K a l
  let cone := radial S
  have tc : Continuous tr := continuous_id.sub continuous_const
  have compactS : IsCompact S := (compact_source_loop K a l).image tc
  have compactCone : IsCompact cone := radial_compact compactS
  have out : tr B ∈ coneᶜ := by
    rintro ⟨⟨k,_⟩,⟨_,⟨z,hz,rfl⟩⟩,eq⟩
    change k • (z-A)=B-A at eq
    have bad : edge A z k=edge A B 1 := by
      calc
        edge A z k=A+k • (z-A) := by unfold edge; module
        _=edge A B 1 := by rw [eq]; unfold edge; module
    exact one_ne_zero (cut.core_clear_of_contraction z hz k 1 bad)
  obtain ⟨δ,dp,room⟩ := Metric.mem_nhds_iff.mp (compactCone.isClosed.isOpen_compl.mem_nhds out)
  let F := closedBall (tr B) (δ/2)
  have roomF : Disjoint cone F := Set.disjoint_left.mpr (fun y hy hf =>
    (room (show y∈ball (tr B) δ from lt_of_le_of_lt (show dist y (tr B)≤δ/2 from hf) (half_lt_self dp))) hy)
  have ctr : Continuous (fun s : ℝ => tr (shifted M s B)) := by unfold tr shifted; fun_prop
  have ctr0 : tr (shifted M 0 B)=tr B := by simp [shifted]
  have near : ∀ᶠ s in 𝓝 (0:ℝ), tr (shifted M s B)∈ball (tr B) (δ/2) :=
    ctr.continuousAt (isOpen_ball.mem_nhds (by rw [ctr0]; exact mem_ball_self (half_pos dp)))
  obtain ⟨d,hδ,lim⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨ε,he,clear⟩ := private_radial_clear_at_small_scales cut noHexagon (min d η) (lt_min hδ ep)
  have short : ε ∈ ball (0:ℝ) d := by simpa [Real.dist_eq,abs_of_pos he.1] using! he.2.trans_le (min_le_left ..)
  let T := tr '' (shifted M ε '' closedArc K r b)
  have compactT : IsCompact T := ((compact_source_loop K r b).image (show Continuous (shifted M ε) by unfold shifted; fun_prop)).image tc
  have coneT : Disjoint cone T := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨k,_⟩,⟨hk,⟨z,hz,rfl⟩⟩,rfl⟩ ⟨y,hy,eq⟩
    apply Set.disjoint_left.mp clear _ hy
    refine ⟨k,hk,z,hz,?_⟩
    change y-A=k • (z-A) at eq
    change y=(1-k) • A+k • z
    rw [smul_sub] at eq
    calc y=(y-A)+A := by abel
         _= _ := by rw [eq]; module
  have bin : tr B∈F := mem_closedBall_self (half_pos dp).le
  have tail : edge (tr B) (tr (shifted M ε B)) '' Icc 0 1 ⊆ F := by
    rintro _ ⟨u,hu,rfl⟩
    exact (convex_closedBall ..) bin (ball_subset_closedBall (lim short))
      (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have sn : S.Nonempty := ⟨tr A,mem_image_of_mem tr (Or.inl ⟨a,⟨le_refl _,cut.order.1.le⟩,rfl⟩)⟩
  obtain ⟨ρ,rp,H,cf,ci,start,fixing,last,safe,sphere⟩ := SplitBand.separating_sphere_at_return
    compactS (compactT.isClosed.union isClosed_closedBall) sn (Or.inr bin)
    (tail.trans (subset_union_right (s:=T))) (disjoint_union_right.mpr ⟨coneT,roomF⟩)
  exact ⟨ε,⟨he.1,he.2.trans_le (min_le_right ..)⟩,ρ,rp,H,cf,ci,start,
    (fun t x hx => fixing t x (Or.inl hx)),last,safe.mono_right subset_union_left,sphere⟩

end
end Trefoil.OneHole.Extraction
