import TrexagonCompat
import Trefoil.ClassifiedPhysicalCube
import NondevelopableLoss

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Filter Metric GraphMetric CylinderGluing
open scoped Topology
open private elbow_small from NondevelopableComparisonTangle
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
variable {O : WallData.Site (K:=K) (a:=a) (d:=d) → Set Space}

theorem same_trace_off_site (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)
    (i : WallData.Site (K:=K) (a:=a) (d:=d)) (b c : _ → Bool)
    (agree : ∀ j, j≠i → b j=c j) :
    B.resolution E b \ F.solidBox (B.data i) = B.resolution E c \ F.solidBox (B.data i) := by
  have one (b c : _ → Bool) (same : ∀ j, j≠i → b j=c j) :
      B.resolution E b \ F.solidBox (B.data i) ⊆ B.resolution E c \ F.solidBox (B.data i) := by
    rintro x ⟨member,off⟩
    refine ⟨?_,off⟩
    rcases member with outside|localHit
    · exact Or.inl outside
    obtain ⟨j,h⟩ := mem_iUnion.mp localHit
    apply Or.inr; apply mem_iUnion.mpr; refine ⟨j,?_⟩
    rcases h with fixed|⟨u,rfl⟩
    · exact Or.inl fixed
    by_cases eq : j=i
    · subst j
      have small : ‖turnMark (b i)‖<1 := by cases b i <;> norm_num [turnMark,norm_div]
      exact (off (strand_mem_closedCylinder _ zero_lt_one _ u
        (elbow_small (by norm_num) small (by norm_num) u).le)).elim
    · apply Or.inr; exact ⟨u,by simp only [same j eq]⟩
  exact Subset.antisymm (one b c agree) (one c b (fun j h => (agree j h).symm))

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes

namespace Trefoil.OneHole.Extraction
open Set Metric Filter Nondevelopable
open scoped Topology
noncomputable section

theorem ContactRuling.localized_status_changing_switch
    {K : AnalyticKnot} {a t i : ℝ} (D : ContactRuling K a t)
    (ha : a∈Ico (0:ℝ) 1) (loss : LossAtAllScales K a t i)
    (rank : rulingDet K D.tracking.endpoint a≠0) {ε : ℝ} (pos : 0<ε) :
    ∃ (n : ℕ) (site : Fin n → ℝ) (res : (Fin n → Bool) → Set Space) (δ : ℝ),
      range site=physicalSites K a t ∧ 0<δ ∧
      (∀ h : ℝ, |h|<δ → h≠0 → AmbientIsotopic (shortcut K a (t+h)) (res (fun _ => decide (0<h)))) ∧
      ∀ color : Fin n → Bool, ∃ j : Fin n,
        let S := res (before color (color j) j)
        let T := res (after color (color j) j)
        ¬(IsUnknot S ↔ IsUnknot T) ∧ S \ ball (K.curve (site j)) ε = T \ ball (K.curve (site j)) ε := by
  classical
  have turn := loss.in_source_turn
  obtain ⟨F,_,_⟩ := D.nondevelopable_wallData ha turn.2 rank
  let w := (a+1-t)/4
  have wp : 0<w := by dsimp [w]; linarith [turn.2]
  let O := fun j : WallData.Site (K:=K) (a:=a) (d:=t) => ball (K.curve j.val) ε
  obtain ⟨B⟩ := F.simultaneous_boxes (L:=a-w) (U:=t+w)
    (by dsimp [w]; linarith [turn.2]) (fun j h => ⟨by linarith [h.1.1],by linarith [h.1.2]⟩)
    O (fun _ => isOpen_ball) (fun _ => mem_ball_self pos)
  obtain ⟨E⟩ := F.ordered_sites
  let site (j : Fin E.m) := (E.returned j).val
  let res (v : Fin E.m → Bool) := B.resolution E (fun j => v (E.returned.symm j))
  have near := B.uniform_shortcut_comparison E turn.1 (by dsimp [w]; linarith [turn.2])
    (by linarith : a-w≤a) (by linarith : t<t+w)
  obtain ⟨δ,dp,compare⟩ := Metric.mem_nhdsWithin_iff.mp near
  have iso (h : ℝ) (small : |h|<δ) (nz : h≠0) :
      AmbientIsotopic (shortcut K a (t+h)) (res (fun _ => decide (0<h))) :=
    compare ⟨by simpa [Real.dist_eq] using! small,nz⟩
  refine ⟨E.m,site,res,δ,?_,dp,iso,?_⟩
  · ext u; constructor
    · rintro ⟨j,rfl⟩; exact (E.returned j).property
    · intro hu; exact ⟨E.returned.symm ⟨u,hu⟩,by simp [site]⟩
  obtain ⟨V,loc⟩ := loss δ dp
  have left := loc.before V.L ⟨le_rfl,loc.bracket.2.1⟩
  have right := loc.after V.R ⟨loc.bracket.2.2.1,le_rfl⟩
  have lneg := sub_neg.mpr loc.bracket.2.1
  have rpos := sub_pos.mpr loc.bracket.2.2.1
  have early := iso (V.L-t) (by rw [abs_of_neg lneg]; linarith [loc.bracket.1]) lneg.ne
  have late := iso (V.R-t) (by rw [abs_of_pos rpos]; linarith [loc.bracket.2.2.2]) rpos.ne'
  simp only [add_sub_cancel,decide_eq_false (not_lt_of_ge lneg.le),decide_eq_true rpos] at early late
  intro color
  obtain ⟨j,change⟩ := exists_status_changing_site color (fun v => ¬IsUnknot (res v))
    (fun h => right.2 (late.trans h)) (fun h => h (early.symm.trans left.2))
  refine ⟨j,fun h => change (not_congr h),?_⟩
  have eq := B.same_trace_off_site E (E.returned j)
    (fun k => before color (color j) j (E.returned.symm k)) (fun k => after color (color j) j (E.returned.symm k))
    (fun k h => (path_flip color j).2.2 _ (fun same => h (by rw [←same]; simp)))
  have fits := (B.exhaustive (E.returned j)).2.2.2.2.2.1
  ext x
  by_cases hx : x∈ball (K.curve (site j)) ε
  · simp [hx]
  · have off : x∉F.solidBox (B.data (E.returned j)) := fun inside => hx (fits inside)
    simpa only [mem_diff,off,not_false_eq_true,and_true,hx,res] using! Set.ext_iff.mp eq x

end
end Trefoil.OneHole.Extraction
