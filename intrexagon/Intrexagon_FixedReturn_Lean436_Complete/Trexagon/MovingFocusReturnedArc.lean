import TrexagonCompat
import MovingFocusCanonicalReference

namespace Trefoil.MovingFocus
open Set
open scoped Topology

theorem monotone_returned_arc_straightening {f : ℝ → ℝ}
    (cont : ContinuousOn f (Icc (0:ℝ) 2)) (mono : StrictMonoOn f (Icc (0:ℝ) 2))
    (p : C(Time,ℂ)) (pzero : ‖p 0‖≤1) (pone : ‖p 1‖≤1)
    (inside : ∀ t : Time, t≠0 → t≠1 → ‖p t‖<1) :
    ∃ M : RelativeSlabMotion (f 0) (f 2),
      (∀ t : Time, M.map t (f 0,p 0)=(f 0,p 0) ∧
        M.map t (f 2,p 1)=(f 2,p 1)) ∧
      M.map 1 '' range (fun u : Time => (f (2*(u:ℝ)),p u)) =
        range (fun u : Time =>
          (f 0+(f 2-f 0)*(u:ℝ),canonicalReturn (p 0) (p 1) u)) := by
  obtain ⟨A,source,target,_,_⟩ := returned_arc_data_of_height cont mono p pzero pone inside
  have gap : f 0<f 2 := mono ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num)
  obtain ⟨M,moves⟩ := relative_monotone_arc_motion gap A.h A.k A.p A.q
    A.strict_h A.strict_k A.h_zero A.h_one A.k_zero A.k_one
    A.same_zero A.same_one A.interior
  have source_eq : returnArc (f 0) (f 2) A.h A.p =
      (fun u : Time => (f (2*(u:ℝ)),p u)) := funext source
  have target_eq : returnArc (f 0) (f 2) A.k A.q =
      (fun u : Time => (f 0+(f 2-f 0)*(u:ℝ),canonicalReturn (p 0) (p 1) u)) := funext target
  refine ⟨M,?_,by simpa only [source_eq,target_eq] using! moves⟩
  intro t
  constructor
  · exact M.exterior t _ (Or.inl (fun hit => (lt_irrefl (f 0)) hit.1))
  · exact M.exterior t _ (Or.inl (fun hit => (lt_irrefl (f 2)) hit.2))

theorem cubic_returned_arc_straightening {z : ℝ → ℝ} (az : AnalyticAt ℝ z 0)
    (ord : az.order=3) {C c : ℝ} (Cnon : 0≤C) (cpos : 0<c) (clt : c<1) :
    ∃ e r : ℝ, (e=1 ∨ e= -1) ∧ 0<r ∧
      ∀ s : ℝ, 0 < |s| → |s|<r → ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
      ∀ p : C(Time,ℂ), ‖p 0‖≤1 → ‖p 1‖≤1 →
      (∀ t : Time, t≠0 → t≠1 → ‖p t‖<1) →
        let f := returnedHeight (fun v => e*z v+δ*v) s U c
        (∀ u : Time, 0<f (2*(u:ℝ))) ∧ f 0<f 2 ∧
        ∃ M : RelativeSlabMotion (f 0) (f 2),
          (∀ t : Time, M.map t (f 0,p 0)=(f 0,p 0) ∧
            M.map t (f 2,p 1)=(f 2,p 1)) ∧
          M.map 1 '' range (fun u : Time => (f (2*(u:ℝ)),p u)) =
            range (fun u : Time =>
              (f 0+(f 2-f 0)*(u:ℝ),canonicalReturn (p 0) (p 1) u)) := by
  obtain ⟨e,r,unit,rpos,uniform⟩ := cubic_returned_arcs_uniform az ord Cnon cpos clt
  refine ⟨e,r,unit,rpos,?_⟩
  intro s sn small U δ Ubound δnon p pzero pone inside
  dsimp only
  obtain ⟨cont,mono,positive⟩ := uniform s sn small U δ Ubound δnon
  refine ⟨?_,mono ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num),
    monotone_returned_arc_straightening cont mono p pzero pone inside⟩
  intro u
  exact positive _ ⟨by linarith [u.2.1],by linarith [u.2.2]⟩

theorem cubic_returned_arc_straightening_uniform_exit {z : ℝ → ℝ}
    (az : AnalyticAt ℝ z 0) (ord : az.order=3) {C c : ℝ}
    (Cnon : 0≤C) (cpos : 0<c) :
    ∃ e r : ℝ, (e=1 ∨ e= -1) ∧ 0<r ∧
      ∀ κ ∈ Ico c 1, ∀ s : ℝ, 0 < |s| → |s|<r →
      ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
      ∀ p : C(Time,ℂ), ‖p 0‖≤1 → ‖p 1‖≤1 →
      (∀ t : Time, t≠0 → t≠1 → ‖p t‖<1) →
        let f := returnedHeight (fun v => e*z v+δ*v) s U κ
        (∀ u : Time, 0<f (2*(u:ℝ))) ∧ f 0<f 2 ∧
        ∃ M : RelativeSlabMotion (f 0) (f 2),
          (∀ t : Time, M.map t (f 0,p 0)=(f 0,p 0) ∧
            M.map t (f 2,p 1)=(f 2,p 1)) ∧
          M.map 1 '' range (fun u : Time => (f (2*(u:ℝ)),p u)) =
            range (fun u : Time =>
              (f 0+(f 2-f 0)*(u:ℝ),canonicalReturn (p 0) (p 1) u)) := by
  obtain ⟨e,r,unit,rpos,uniform⟩ := cubic_returned_arcs_uniform_exit az ord Cnon cpos
  refine ⟨e,r,unit,rpos,?_⟩
  intro κ hκ s sn small U δ Ubound δnon p pzero pone inside
  dsimp only
  obtain ⟨cont,mono,positive⟩ := uniform κ hκ s sn small U δ Ubound δnon
  refine ⟨?_,mono ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num),
    monotone_returned_arc_straightening cont mono p pzero pone inside⟩
  intro u
  exact positive _ ⟨by linarith [u.2.1],by linarith [u.2.2]⟩

end Trefoil.MovingFocus
