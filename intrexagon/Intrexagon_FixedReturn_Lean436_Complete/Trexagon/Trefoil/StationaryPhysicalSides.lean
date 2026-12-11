import TrexagonCompat
import Trefoil.StationaryCubeAtLoss

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Chunk9 Topology
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ} {n : ℕ}

private theorem sign_constant {S : Set ℝ} (conn : IsPreconnected S) (H : ℝ → ℝ) (hc : Continuous H)
    (nz : ∀ s∈S,H s≠0) {u v : ℝ} (hu : u∈S) (hv : v∈S) : 0< -H u ↔ 0< -H v := by
  have transfer {s r : ℝ} (hs : s∈S) (hr : r∈S) (negative : 0< -H s) : 0< -H r := by
    by_contra fail
    obtain ⟨w,hw,zero⟩ := conn.intermediate_value₂ hs hr hc.continuousOn
      (continuousOn_const (c:=(0:ℝ))) (by linarith) (by linarith)
    exact nz w hw zero
  exact ⟨transfer hu hv,transfer hv hu⟩

theorem StationaryResolutionCube.uniform_corners (P : StationaryResolutionCube K a t n)
    (selected : Selected K a t i) :
    ∃ δ>0, ∃ left right : Fin n → Bool,
      (∀ l∈Ioo (t-δ) t, ¬contact K a l ∧ P.diagram.physicalBits l=left ∧
        AmbientIsotopic (shortcut K a l) (P.diagram.resolve P.amplitude left)) ∧
      (∀ r∈Ioo t (t+δ), ¬contact K a r ∧ P.diagram.physicalBits r=right ∧
        AmbientIsotopic (shortcut K a r) (P.diagram.resolve P.amplitude right)) := by
  obtain ⟨E,loc⟩ := selected.loss 1 one_pos
  have reg : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s := by
    filter_upwards [Ioo_mem_nhds loc.bracket.2.1 loc.bracket.2.2.1] with s hs ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (loc.before s ⟨hs.1.le,lt⟩).1
    · exact (loc.after s ⟨gt,hs.2.le⟩).1
  obtain ⟨d,dp,conditions⟩ := Metric.mem_nhds_iff.mp (reg.and (P.compare.and (P.diagram.clear_iff_avoid_heights reg)))
  have side (S : Set ℝ) (conn : IsPreconnected S) (inside : S⊆ball t d) (off : t∉S)
      (x : ℝ) (hx : x∈S) :
      ∀ s∈S, ¬contact K a s ∧ P.diagram.physicalBits s=P.diagram.physicalBits x ∧
        AmbientIsotopic (shortcut K a s) (P.diagram.resolve P.amplitude (P.diagram.physicalBits x)) := by
    have nonzero (s : ℝ) (hs : s∈S) (j : Fin n) : (P.diagram.chart j).height s≠0 := by
      have result := conditions (inside hs)
      have base : P.diagram.clear s 0 := fun u hu w hw => by
        rw [P.diagram.bent_zero]
        exact fun eq => result.1 (fun eq => off (eq ▸ hs)) ⟨u,hu,w,hw,eq⟩
      exact ((result.2.2 0).mp base j).symm
    intro s hs
    have same : P.diagram.physicalBits s=P.diagram.physicalBits x := by
      funext j
      unfold SourceBumps.physicalBits
      have iff := sign_constant conn _ (P.diagram.chart j).continuous_height (fun r hr => nonzero r hr j) hs hx
      by_cases pos : 0< -(P.diagram.chart j).height s
      · simp [pos,iff.mp pos]
      · simp [pos,mt iff.mpr pos]
    have result := conditions (inside hs)
    have ne : s≠t := fun eq => off (eq ▸ hs)
    exact ⟨result.1 ne,same,same ▸ result.2.1 ne⟩
  have half := half_pos dp
  refine ⟨d,dp,P.diagram.physicalBits (t-d/2),P.diagram.physicalBits (t+d/2),
    side _ isPreconnected_Ioo ?_ (fun h => lt_irrefl t h.2) _ ⟨by linarith,by linarith⟩,
    side _ isPreconnected_Ioo ?_ (fun h => lt_irrefl t h.1) _ ⟨by linarith,by linarith⟩⟩
  · intro s h; rw [Real.ball_eq_Ioo]; exact ⟨h.1,by linarith [h.2]⟩
  · intro s h; rw [Real.ball_eq_Ioo]; exact ⟨by linarith [h.1],h.2⟩

theorem StationaryResolutionCube.single_switch_meeting (P : StationaryResolutionCube K a t n)
    (j : Fin n) (bits : Fin n → Bool) (h u w : ℝ) (hu : u∈Ioo a t) (hw : w∈Ioo (0:ℝ) 1) :
    let b := Function.update (SourceBumps.corner P.amplitude bits) j h
    P.diagram.bent b u=edge (K.curve a) (K.curve t) w ↔
      h=0 ∧ u=P.diagram.site j ∧ w=(P.diagram.chart j).fraction t := by
  dsimp only
  rw [P.diagram.central_meetings _ hu hw]
  constructor
  · rintro ⟨k,zero,atSite,frac⟩
    by_cases eq : k=j
    · subst k; exact ⟨by simpa using! zero,atSite,frac⟩
    · rw [Function.update_of_ne eq] at zero
      cases sign : bits k <;> simp [SourceBumps.corner,sign,P.positive.ne'] at zero
  · rintro ⟨rfl,atSite,frac⟩; exact ⟨j,by simp,atSite,frac⟩

namespace SourceBumps
variable (D : SourceBumps K a t n)

noncomputable def switchGap (j : Fin n) (spectators : Fin n → ℝ) (p : Space) : Space :=
  D.bent (Function.update spectators j (p 2)) (p 1) - edge (K.curve a) (K.curve t) (p 0)

theorem switch_gap_coordinates (j : Fin n) (spectators : Fin n → ℝ) :
    let p : Space := !₂[(D.chart j).fraction t, D.site j, 0]
    ∃ A : Space ≃L[ℝ] Space, HasStrictFDerivAt (D.switchGap j spectators) A.toContinuousLinearMap p ∧
      ∃ e : OpenPartialHomeomorph Space Space, p∈e.source ∧ (0:Space)∈e.target ∧ e p=0 ∧
        ∀ x, e x=D.switchGap j spectators x := by
  dsimp only
  let p : Space := !₂[(D.chart j).fraction t, D.site j, 0]
  let N := (D.chart j).normal
  let V := K.curve t-K.curve a
  let P (k : Fin 3) := EuclideanSpace.proj (𝕜:=ℝ) k
  let F (q : Space) := K.curve (q 1)-K.curve a+q 2 • N-q 0 • V
  let T := ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv K.curve (D.site j))).comp (P 1)
  let A := T + (P 2).smulRight N - (P 0).smulRight V
  have curve : HasStrictFDerivAt (fun q : Space => K.curve (q 1)) T p :=
    (((K.analytic (D.site j) trivial).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)).hasStrictFDerivAt.comp p (P 1).hasStrictFDerivAt
  have derivative : HasStrictFDerivAt F A p :=
    (((curve.sub_const _).add ((P 2).smulRight N).hasStrictFDerivAt).sub ((P 0).smulRight V).hasStrictFDerivAt)
  have near : ∀ᶠ q : Space in 𝓝 p, q 1∈ball (D.site j) (D.bump j).rIn :=
    (P 1).continuous.continuousAt.eventually (ball_mem_nhds _ (D.bump j).rIn_pos)
  have agrees : F =ᶠ[𝓝 p] D.switchGap j spectators := by
    filter_upwards [near] with q h
    have outer := ball_subset_ball (D.bump j).rIn_lt_rOut.le h
    rw [switchGap,D.bent_on _ outer,(D.bump j).one_of_mem_closedBall (ball_subset_closedBall h),
      mul_one,Function.update_self]
    dsimp [F,V,N,edge]; module
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change x 1 • deriv K.curve (D.site j)+x 2 • N-x 0 • V=0 at hx
    let g : Fin 3 → ℝ := ![-x 0,x 1,x 2]
    have coeff := Fintype.linearIndependent_iff.mp (D.chart j).transverse g (by
      rw [Fin.sum_univ_three]
      change (-x 0) • V + x 1 • deriv K.curve (D.site j)+x 2 • N=0
      rw [neg_smul]; linear_combination (norm := module) hx)
    ext k
    fin_cases k
    · exact neg_eq_zero.mp (coeff 0)
    · exact coeff 1
    · exact coeff 2
  let iso := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt (D.switchGap j spectators) iso.toContinuousLinearMap p :=
    derivative.congr_of_eventuallyEq agrees
  let e := strict.toOpenPartialHomeomorph (D.switchGap j spectators)
  have inside : p∈e.source := strict.mem_toOpenPartialHomeomorph_source
  have zero : e p=0 := by
    change D.switchGap j spectators p=0
    rw [←agrees.self_of_nhds]
    have hit := (D.chart j).contacts.self_of_nhds.2.2.1
    rw [(D.chart j).source_at,(D.chart j).height_at,zero_smul,add_zero] at hit
    change K.curve (D.site j)-K.curve a+(0:ℝ) • N-(D.chart j).fraction t • V=0
    rw [hit]; dsimp [edge,V]; module
  exact ⟨iso,strict,e,inside,zero ▸ e.map_source inside,zero,fun _ => rfl⟩
end SourceBumps

end
end Trefoil.OneHole.Extraction
