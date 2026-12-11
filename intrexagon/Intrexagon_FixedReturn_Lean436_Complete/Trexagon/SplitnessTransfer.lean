import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.OneHole
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem split_pullback {S T U V : Set Space} (F : Space ≃ₜ Space)
    (first : F '' S = U) (second : F '' T = V) (split : SphereSeparated U V) :
    SphereSeparated S T := by
  obtain ⟨D,r,pos,h₁,h₂⟩ := split
  exact ⟨F.trans D,r,pos,fun x hx => h₁ (first ▸ mem_image_of_mem _ hx),
    fun x hx => h₂ (second ▸ mem_image_of_mem _ hx)⟩

private theorem fixed_image (F : Space ≃ₜ Space) (S : Set Space)
    (fix : ∀ x∈S, F x=x) : F '' S=S := by
  simpa using! (image_congr (g:=id) fix : F '' S=id '' S)

theorem smoothing_splitness_on_clear_interval (A B P Q X velocity : Space) {w v : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge A B w) (atC : X=edge P Q v)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {lo hi : ℝ} (pos : 0<lo) (order : lo≤hi) (S T : Set Space) (closed : IsClosed (S∪T))
    (clear : Disjoint (Tangle.movingStrip X A P lo hi ∪ Tangle.movingStrip X B Q lo hi) (S∪T)) :
    let L := fun h => Tangle.cornerArc X A P h '' Icc (-1:ℝ) 1
    let H := fun h => Tangle.cornerArc X B Q h '' Icc (-1:ℝ) 1
    SphereSeparated (S ∪ L hi) (T ∪ H hi) ↔ SphereSeparated (S ∪ L lo) (T ∪ H lo) := by
  let L := fun h => Tangle.cornerArc X A P h '' Icc (-1:ℝ) 1
  let H := fun h => Tangle.cornerArc X B Q h '' Icc (-1:ℝ) 1
  obtain ⟨⟨F,_,_,_,ff,fL⟩,⟨G,_,_,_,gf,gH⟩⟩ :=
    Tangle.labelled_smoothing_on_clear_interval A B P Q X velocity hw hv atR atC ind pos order closed clear
  let M := (F 1).trans (G 1)
  have F₁ := fixed_image (F 1) S (fun x hx => ff 1 x (Or.inl (Or.inl hx)))
  have F₂ := fixed_image (F 1) T (fun x hx => ff 1 x (Or.inl (Or.inr hx)))
  have F₃ := fixed_image (F 1) (H hi) (fun x hx => ff 1 x (Or.inr hx))
  have G₁ := fixed_image (G 1) S (fun x hx => gf 1 x (Or.inl (Or.inl hx)))
  have G₂ := fixed_image (G 1) T (fun x hx => gf 1 x (Or.inl (Or.inr hx)))
  have G₃ := fixed_image (G 1) (L lo) (fun x hx => gf 1 x (Or.inr hx))
  change F 1 '' L hi=L lo at fL
  change G 1 '' H hi=H lo at gH
  have left : M '' (S ∪ L hi)=S ∪ L lo := by
    change ((G 1) ∘ (F 1)) '' _ = _
    rw [image_comp,image_union,F₁,fL,image_union,G₁,G₃]
  have right : M '' (T ∪ H hi)=T ∪ H lo := by
    change ((G 1) ∘ (F 1)) '' _ = _
    rw [image_comp,image_union,F₂,F₃,image_union,G₂,gH]
  constructor
  · exact split_pullback M.symm (by rw [←left,image_image]; simp [L]) (by rw [←right,image_image]; simp [H])
  · exact split_pullback M left right

private theorem corner_one (X A B : Space) :
    Tangle.cornerArc X A B 1 '' Icc (-1:ℝ) 1 = edge A B '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(1+x)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩,(Tangle.corner_straight X A B hx).symm⟩
  · rintro ⟨k,hk,rfl⟩
    have h : 2*k-1∈Icc (-1:ℝ) 1 := ⟨by linarith [hk.1],by linarith [hk.2]⟩
    exact ⟨_,h,by rw [Tangle.corner_straight X A B h, show (1+(2*k-1))/2=k by ring]⟩

private theorem edge_reversed (A B : Space) :
    edge A B '' Icc 0 1 = edge B A '' Icc 0 1 := by
  ext z
  constructor <;> rintro ⟨k,hk,rfl⟩ <;>
    exact ⟨1-k,⟨by linarith [hk.2],by linarith [hk.1]⟩,by unfold edge; module⟩

theorem split_near_truncation (S T : Set Space) (X A B P Q : Space) {u : ℝ}
    (split : SphereSeparated
      (S ∪ Tangle.cornerArc X A P u '' Icc (-1:ℝ) 1)
      (T ∪ Tangle.cornerArc X B Q u '' Icc (-1:ℝ) 1)) :
    ∀ᶠ h in 𝓝 u, SphereSeparated
      (S ∪ Tangle.cornerArc X A P h '' Icc (-1:ℝ) 1)
      (T ∪ Tangle.cornerArc X B Q h '' Icc (-1:ℝ) 1) := by
  obtain ⟨D,r,rp,inside,outside⟩ := split
  have stays (U V : Space) (W : Set Space) (op : IsOpen W)
      (conf : ∀ x∈Icc (-1:ℝ) 1, D (Tangle.cornerArc X U V u x)∈W) :
      ∀ᶠ h in 𝓝 u, ∀ x∈Icc (-1:ℝ) 1, D (Tangle.cornerArc X U V h x)∈W := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have c : Continuous (fun z : ℝ × ℝ => D (Tangle.cornerArc X U V z.1 z.2)) := by
      apply D.continuous.comp
      unfold Tangle.cornerArc
      fun_prop
    exact c.continuousAt.eventually (op.mem_nhds (conf x hx))
  have L := stays A P _ isOpen_ball (fun x hx => inside (Or.inr ⟨x,hx,rfl⟩))
  have H := stays B Q _ isClosed_closedBall.isOpen_compl (fun x hx => outside (Or.inr ⟨x,hx,rfl⟩))
  filter_upwards [L,H] with h lo hi
  refine ⟨D,r,rp,?_,?_⟩
  · rintro y (fixed|⟨x,hx,rfl⟩)
    · exact inside (Or.inl fixed)
    · exact lo x hx
  · rintro y (fixed|⟨x,hx,rfl⟩)
    · exact outside (Or.inl fixed)
    · exact hi x hx

theorem nonsplit_private_loops_of_limit (K : AnalyticKnot) (a l r b : ℝ) (X : Space)
    (near : ∃ᶠ h in 𝓝[<] (1:ℝ), ¬SphereSeparated
      (K.curve '' Icc a l ∪ Tangle.cornerArc X (K.curve a) (K.curve l) h '' Icc (-1:ℝ) 1)
      (K.curve '' Icc r b ∪ Tangle.cornerArc X (K.curve b) (K.curve r) h '' Icc (-1:ℝ) 1)) :
    ¬SphereSeparated (closedArc K a l) (closedArc K r b) := by
  intro split
  have atOne : SphereSeparated
      (K.curve '' Icc a l ∪ Tangle.cornerArc X (K.curve a) (K.curve l) 1 '' Icc (-1:ℝ) 1)
      (K.curve '' Icc r b ∪ Tangle.cornerArc X (K.curve b) (K.curve r) 1 '' Icc (-1:ℝ) 1) := by
    simpa only [closedArc,shortcut,corner_one,edge_reversed (K.curve a) (K.curve l)] using! split
  have everywhere := (split_near_truncation _ _ _ _ _ _ _ atOne).filter_mono (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  obtain ⟨_,no,yes⟩ := (near.and_eventually everywhere).exists
  exact no yes

theorem nonsplit_private_loops_of_clear_interior (K : AnalyticKnot) (a l r b : ℝ)
    (X velocity : Space) {w v h : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (atR : X=edge (K.curve a) (K.curve b) w) (atC : X=edge (K.curve l) (K.curve r) v)
    (ind : LinearIndependent ℝ ![velocity,K.curve r-K.curve l,K.curve b-K.curve a])
    (hp : 0<h) (h1 : h<1)
    (clear : ∀ u∈Ioo h 1, Disjoint (Tangle.movingStrip X (K.curve a) (K.curve l) h u ∪
        Tangle.movingStrip X (K.curve b) (K.curve r) h u) (K.curve '' Icc a l ∪ K.curve '' Icc r b))
    (ns : ¬SphereSeparated
      (K.curve '' Icc a l ∪ Tangle.cornerArc X (K.curve a) (K.curve l) h '' Icc (-1:ℝ) 1)
      (K.curve '' Icc r b ∪ Tangle.cornerArc X (K.curve b) (K.curve r) h '' Icc (-1:ℝ) 1)) :
    ¬SphereSeparated (closedArc K a l) (closedArc K r b) := by
  apply nonsplit_private_loops_of_limit K a l r b X
  apply Filter.Eventually.frequently
  have above : ∀ᶠ u in 𝓝[<] (1:ℝ), h<u := (eventually_gt_nhds h1).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ u in 𝓝[<] (1:ℝ), u<1 := self_mem_nhdsWithin
  have c := (K.analytic.contDiff (n:=1)).continuous
  filter_upwards [above,below] with u hu ub
  exact mt (smoothing_splitness_on_clear_interval _ _ _ _ _ _ hw hv atR atC ind hp hu.le _ _
    ((isCompact_Icc.image c).union (isCompact_Icc.image c)).isClosed (clear u ⟨hu,ub⟩)).mp ns

theorem terminal_strip_meets_source (K : AnalyticKnot) (X : Space) {a l h : ℝ}
    (al : a≤l) (hh : h≤1) :
    ¬Disjoint (Tangle.movingStrip X (K.curve a) (K.curve l) h 1) (K.curve '' Icc a l) := by
  intro clear
  have inside : K.curve a ∈ K.curve '' Icc a l := ⟨a,⟨le_rfl,al⟩,rfl⟩
  apply (Set.disjoint_left.mp clear · inside)
  refine ⟨(1,-1),⟨⟨⟨hh,le_rfl⟩,by norm_num⟩,by norm_num⟩,?_⟩
  exact (Tangle.corner_endpoints X _ _ (le_refl (1:ℝ))).1

end
end Trefoil.OneHole
