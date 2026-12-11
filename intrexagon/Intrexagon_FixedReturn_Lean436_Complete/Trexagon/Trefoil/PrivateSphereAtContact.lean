import TrexagonCompat
import Trefoil.FiberTrackMotion
import Trefoil.PrivateReturnBand
import Mathlib.Analysis.LocallyConvex.SeparatingDual

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section

private theorem chord_order {A B : Space} (ab : B≠A) (H : Space ≃ₜ Space)
    (line : ∀ u, ∃ v, H (edge A B u)=edge A B v) (ha : H A=A) (hb : H B=B) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ f 0=0 ∧ f 1=1 ∧ ∀ u, H (edge A B u)=edge A B (f u) := by
  obtain ⟨L,hL⟩ : ∃ L : Space →L[ℝ] ℝ, L (B-A)=1 := SeparatingDual.exists_eq_one (sub_ne_zero.mpr ab)
  let f (u : ℝ) := L (H (edge A B u)-A)
  have cont : Continuous f := by unfold f edge; fun_prop
  have val (u : ℝ) : L (edge A B u-A)=u := by
    rw [show edge A B u-A=u • (B-A) by unfold edge; module,map_smul,hL,smul_eq_mul,mul_one]
  have eq (u : ℝ) : H (edge A B u)=edge A B (f u) := by
    obtain ⟨v,hv⟩ := line u
    exact hv.trans (congrArg (edge A B) (show f u=v by dsimp only [f]; rw [hv,val]).symm)
  have inject := chord_parameter_injective ab.symm
  have zero : f 0=0 := inject (by rw [←eq]; simp [edge,ha])
  have one : f 1=1 := inject (by rw [←eq]; simp [edge,hb])
  have fi : Function.Injective f := fun x y h => inject (H.injective ((eq x).trans ((congrArg (edge A B) h).trans (eq y).symm)))
  rcases cont.strictMono_of_inj fi with inc|dec
  · exact ⟨f,inc,zero,one,eq⟩
  · have wrong := dec (show (0:ℝ)<1 from zero_lt_one)
    rw [zero,one] at wrong
    exact False.elim (not_lt_of_ge zero_le_one wrong)

private theorem slide_inside_return {A B : Space} (ab : B≠A) {R : Set Space} (closed : IsClosed R)
    (ha : A∈R) (hb : B∈R) (clear : ∀ u∈Ioo (0:ℝ) 1, edge A B u∉R)
    {c d : ℝ} (hc : c∈Ioo (0:ℝ) 1) (hd : d∈Ioo (0:ℝ) 1) :
    ∃ (H : Space ≃ₜ Space) (f : ℝ → ℝ), EqOn H id R ∧ StrictMono f ∧ f 0=0 ∧ f 1=1 ∧ f c=d ∧
      (∀ u, H (edge A B u)=edge A B (f u)) ∧
      ∀ᶠ x in 𝓝 (edge A B c), H x=x+(edge A B d-edge A B c) := by
  let P := edge A B c
  let Q := edge A B d
  let S := edge P Q '' Icc (0:ℝ) 1
  have seg (u : ℝ) : edge P Q u=edge A B ((1-u)*c+u*d) := by unfold P Q edge; module
  have off : Disjoint S R := by
    apply Set.disjoint_left.mpr
    rintro x hx
    obtain ⟨u,hu,rfl⟩ := hx
    have mem := convex_Ioo (0:ℝ) 1 hc hd (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
    exact seg u ▸ clear _ mem
  have cs : IsCompact S := isCompact_Icc.image (by unfold edge; fun_prop)
  obtain ⟨δ,dp,room⟩ := cs.exists_cthickening_subset_open closed.isOpen_compl off.subset_compl_right
  let D : C(ℝ,Space) := ContinuousMap.const _ (Q-P)
  obtain ⟨F,_,_,_,keep,along,move⟩ := Cap.fiber_tracks_relative_along 0 D (by simp)
    (M:=‖Q-P‖) (fun _ => le_rfl) (cs.cthickening (r:=δ)) closed (Set.disjoint_left.mpr (fun x hx => room hx))
  have germ : ∀ᶠ x in 𝓝 P, F 1 x=x+(Q-P) := by
    filter_upwards [ball_mem_nhds P dp] with x hx
    have tr (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : x+u • D ((0 : Space →L[ℝ] ℝ) x)∈cthickening δ S := by
      have inside : P+u • (Q-P)∈S := by
        rw [show P+u • (Q-P)=edge P Q u by unfold edge; module]
        exact ⟨u,hu,rfl⟩
      apply mem_cthickening_of_dist_le _ _ _ _ inside
      simpa [D] using! (mem_ball.mp hx).le
    simpa [D] using! move x tr 1
  have axis (u : ℝ) : ∃ v, F 1 (edge A B u)=edge A B v := by
    obtain ⟨k,hk⟩ := along 1 (edge A B u)
    refine ⟨u+k*(d-c),hk.trans ?_⟩
    change edge A B u+k • (edge A B d-edge A B c)=_
    unfold edge; module
  obtain ⟨f,inc,z,o,param⟩ := chord_order ab (F 1) axis (keep 1 _ (.inl ha)) (keep 1 _ (.inl hb))
  have cd : f c=d := chord_parameter_injective ab.symm ((param c).symm.trans
    (germ.self_of_nhds.trans (by change P+(Q-P)=Q; abel)))
  exact ⟨F 1,f,fun x hx => keep 1 x (.inl hx),inc,z,o,cd,param,germ⟩

theorem PrivateCut.round_patch_at_prescribed_contact {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHex : ¬HasTrefoilHexagon K) {c : ℝ} (hc : c∈Ioo (0:ℝ) 1) :
    ∃ (W : Space ≃ₜ Space) (ρ : ℝ) (v : Space), 0<ρ ∧
      MapsTo W (closedArc K a l) (ball 0 ρ) ∧ MapsTo W (closedArc K r b) (closedBall 0 ρ)ᶜ ∧
      (∀ z∈Icc (0:ℝ) 1, ‖W (edge (K.curve a) (K.curve b) z)‖=ρ ↔ z=c) ∧
      (∀ᶠ x in 𝓝 (edge (K.curve a) (K.curve b) c), W x=x+v) ∧
      ∃ m : ℝ, 0<m ∧ W (edge (K.curve a) (K.curve b) c)=m • (K.curve b-K.curve a) := by
  obtain ⟨F,ρ,d,rp,hd,inside,outside,hit,patch⟩ := cut.round_patch_on_original_return noHex
  let A := K.curve a
  let B := K.curve b
  have ab := curve_distinct_short K (cut.order.1.trans (cut.order.2.1.trans cut.order.2.2.1)) cut.order.2.2.2
  let S := closedArc K a l
  let T := closedArc K r b
  have insideA : A∈S := .inl ⟨a,left_mem_Icc.mpr cut.order.1.le,rfl⟩
  have insideB : B∈T := .inl ⟨b,right_mem_Icc.mpr cut.order.2.2.1.le,rfl⟩
  have closed := (compact_source_loop K a l).isClosed.union (compact_source_loop K r b).isClosed
  obtain ⟨H,f,fix,inc,zero,one,fc,send,germ⟩ := slide_inside_return ab closed (.inl insideA) (.inr insideB)
    (fun u hu h => h.elim (fun hs => hu.1.ne' ((cut.core_line_meets_ends u).1 hs))
      (fun ht => hu.2.ne ((cut.core_line_meets_ends u).2 ht))) hc hd
  let P := edge A B c
  let Q := edge A B d
  have hPQ : H P=Q := (send c).trans (congrArg (edge A B) fc)
  have lin : F Q=Q-A := patch.self_of_nhds
  have level : ∀ u∈Icc (0:ℝ) 1, ‖F (edge A B u)‖=ρ ↔ u=d := by
    intro u hu
    rw [←mem_sphere_zero_iff_norm]
    constructor
    · intro h
      have both := hit.subset (show F (edge A B u)∈sphere 0 ρ ∩ F '' (edge A B '' Icc 0 1) from
        ⟨h,_,⟨u,hu,rfl⟩,rfl⟩)
      exact chord_parameter_injective ab.symm (F.injective ((mem_singleton_iff.mp both).trans lin.symm))
    · rintro rfl
      exact lin.symm ▸ (hit.ge (mem_singleton _)).1
  refine ⟨H.trans F,ρ,Q-P-A,rp,fun x hx => by change F (H x)∈_; rw [show H x=x from fix (.inl hx)]; exact inside hx,
    fun x hx => by change F (H x)∈_; rw [show H x=x from fix (.inr hx)]; exact outside hx,?_,?_,d,hd.1,?_⟩
  · intro z hz
    change ‖F (H (edge A B z))‖=ρ ↔ z=c
    rw [send,level _ ⟨zero ▸ inc.monotone hz.1,one ▸ inc.monotone hz.2⟩,←fc]
    exact inc.injective.eq_iff
  · have nearF : ∀ᶠ x in 𝓝 P, F (H x)=H x-A :=
      H.continuous.continuousAt (by rw [hPQ]; exact patch)
    filter_upwards [nearF,germ] with x hx hy
    change F (H x)=_
    rw [hx,hy]; abel
  · change F (H P)=_
    rw [hPQ,lin]
    unfold Q edge A B; module

end
end Trefoil.OneHole.Extraction
