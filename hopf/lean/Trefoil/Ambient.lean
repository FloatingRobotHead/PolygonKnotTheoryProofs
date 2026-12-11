import TrexagonCompat
import Trefoil.Statement
import Mathlib.Topology.MetricSpace.Contracting

namespace Trefoil
open Set Filter
open scoped Topology NNReal

theorem AmbientIsotopic.refl (S : Set Space) : AmbientIsotopic S S :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd, fun _ => rfl, by simp⟩

theorem AmbientIsotopic.symm {S T : Set Space} (h : AmbientIsotopic S T) : AmbientIsotopic T S := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  refine ⟨fun t => (F t).symm,hi,hf,?_,?_⟩
  · intro x
    apply (F 0).injective
    simpa using! (h₀ x).symm
  · rw [← h₁, Set.image_image]; simp

theorem AmbientIsotopic.trans {S T U : Set Space} (h : AmbientIsotopic S T)
    (k : AmbientIsotopic T U) : AmbientIsotopic S U := by
  obtain ⟨F,hf,hi,h₀,h₁⟩ := h
  obtain ⟨G,hg,hj,g₀,g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_⟩
  · intro x; exact (congrArg _ (h₀ x)).trans (g₀ x)
  · exact (Set.image_image (⇑(G ⟨1,by constructor <;> norm_num⟩)) (⇑(F ⟨1,by constructor <;> norm_num⟩)) S).symm.trans ((congrArg _ h₁).trans g₁)

def AmbientIsotopicFixing (fixed S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H 0 x = x) ∧
    (∀ t x, x ∈ fixed → H t x = x) ∧
    H 1 '' S = T

theorem AmbientIsotopicFixing.refl (fixed S : Set Space) : AmbientIsotopicFixing fixed S S :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd,
    fun _ => rfl, fun _ _ _ => rfl, by simp⟩

theorem AmbientIsotopicFixing.forget {fixed S T : Set Space}
    (h : AmbientIsotopicFixing fixed S T) : AmbientIsotopic S T := by
  obtain ⟨H, forward, inverse, start, _, finish⟩ := h
  exact ⟨H, forward, inverse, start, finish⟩

theorem AmbientIsotopicFixing.trans {fixed S T U : Set Space}
    (h : AmbientIsotopicFixing fixed S T) (k : AmbientIsotopicFixing fixed T U) :
    AmbientIsotopicFixing fixed S U := by
  obtain ⟨F, hf, hi, h₀, hfix, h₁⟩ := h
  obtain ⟨G, hg, hj, g₀, gfix, g₁⟩ := k
  refine ⟨fun t => (F t).trans (G t), hg.comp (continuous_fst.prodMk hf),
    hi.comp (continuous_fst.prodMk hj), ?_, ?_, ?_⟩
  · intro x
    exact (congrArg _ (h₀ x)).trans (g₀ x)
  · intro t x hx
    exact (congrArg _ (hfix t x hx)).trans (gfix t x hx)
  · change ((G 1) ∘ (F 1)) '' S = U
    rw [image_comp, h₁, g₁]

theorem continuous_fixed {B E : Type*} [TopologicalSpace B] [MetricSpace E] [CompleteSpace E]
    [Nonempty E] (f : B → E → E) {c : ℝ≥0} (hc : ∀ b, ContractingWith c (f b))
    (hb : ∀ x, Continuous (fun b => f b x)) :
    Continuous fun b => (hc b).fixedPoint (f b) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let x := (hc z).fixedPoint (f z)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    (g := fun b => dist x (f b x) / (1-(c:ℝ)))
  · intro b
    rw [dist_comm]
    exact (hc b).dist_fixedPoint_le x
  · have e : f z x = x := (hc z).fixedPoint_isFixedPt.eq
    exact ((continuous_const.dist (hb x)).div_const _).tendsto' z _ (by simp [e])

theorem small_displacement_motion {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) : ∃ H : Time → Space ≃ₜ Space,
    Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    ∀ t x, H t x=x+(t:ℝ) • d x := by
  let F (t : Time) (x : Space) := x + (t:ℝ) • d x
  let f (z : Time × Space) (x : Space) := z.2 - (z.1:ℝ) • d x
  have contr (z : Time × Space) : ContractingWith c (f z) := by
    refine ⟨hc,LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
    calc
      dist (f z x) (f z y) = ‖(z.1:ℝ)‖ * dist (d x) (d y) := by
        simp [f,dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub,norm_smul,norm_sub_rev]
      _ ≤ 1 * dist (d x) (d y) :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs, abs_of_nonneg z.1.2.1] using! z.1.2.2) dist_nonneg
      _ ≤ _ := by simpa using! hd.dist_le_mul x y
  let inv (z : Time × Space) := (contr z).fixedPoint (f z)
  have fixed (z : Time × Space) : f z (inv z) = inv z := (contr z).fixedPoint_isFixedPt.eq
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f]; fun_prop)
  have cf : Continuous (fun z : Time × Space => F z.1 z.2) := by
    have := hd.continuous
    dsimp [F]; fun_prop
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := F t
    invFun := fun y => inv (t,y)
    left_inv := fun x => ((contr (t,F t x)).fixedPoint_unique (x := x) (by simp [f,F,Function.IsFixedPt])).symm
    right_inv := fun y => by
      have e := fixed (t,y)
      change y - (t:ℝ) • d (inv (t,y)) = inv (t,y) at e
      exact (eq_add_of_sub_eq e).symm
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := ci.comp (continuous_const.prodMk continuous_id) }
  exact ⟨H,cf,ci,fun _ _ => rfl⟩

theorem small_displacement_fixing {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) (S fixedSet : Set Space) (zeros : ∀ x ∈ fixedSet, d x = 0) :
    AmbientIsotopicFixing fixedSet S ((fun x => x + d x) '' S) := by
  obtain ⟨H,cf,ci,eq⟩ := small_displacement_motion hc hd
  refine ⟨H,cf,ci,?_,?_,?_⟩
  · intro x; simp [eq]
  · intro t x hx; simp [eq,zeros x hx]
  · have last : ⇑(H ⟨1,by constructor <;> norm_num⟩)=(fun x => x+d x) := by funext x; simp [eq]
    exact congrArg (fun e : Space → Space => e '' S) last

theorem small_displacement {d : Space → Space} {c : ℝ≥0} (hc : c < 1)
    (hd : LipschitzWith c d) (S : Set Space) :
    AmbientIsotopic S ((fun x => x + d x) '' S) :=
  (small_displacement_fixing hc hd S ∅ (by simp)).forget

end Trefoil
