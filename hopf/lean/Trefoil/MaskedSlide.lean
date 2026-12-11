import TrexagonCompat
import Trefoil.FanMotion
namespace Trefoil.Slide
open Set
noncomputable def limitWeight (k : ℝ) (e : Space) (δ : ℝ) : ℝ :=
  max 0 (1-(|k-(projIcc 0 1 zero_le_one k : ℝ)|+‖e‖)/δ)

theorem weight_cont (δ : ℝ) : Continuous (fun p : ℝ × Space => limitWeight p.1 p.2 δ) := by
  have h := continuous_subtype_val.comp (LipschitzWith.projIcc (show (0:ℝ)≤1 by norm_num)).continuous
  unfold limitWeight
  exact continuous_const.max (continuous_const.sub (((continuous_fst.sub (h.comp continuous_fst)).abs.add continuous_snd.norm).div_const _))

theorem weight_mem {δ : ℝ} (pos : 0<δ) (k : ℝ) (e : Space) : limitWeight k e δ∈Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) pos.le))⟩

theorem weight_full {k : ℝ} (hk : k∈Icc (0:ℝ) 1) (δ : ℝ) : limitWeight k 0 δ=1 := by
  unfold limitWeight
  rw [projIcc_of_mem _ hk];simp

theorem weight_active {k δ : ℝ} {e : Space} (pos : 0<δ) (active : limitWeight k e δ≠0) :
    |k-(projIcc 0 1 zero_le_one k : ℝ)|<δ ∧ ‖e‖<δ := by
  have gt : 0 < 1-(|k-(projIcc 0 1 zero_le_one k : ℝ)|+‖e‖)/δ := by
    by_contra! n;exact active (max_eq_left n)
  have sum := (div_lt_one pos).mp (show (|k-(projIcc 0 1 zero_le_one k : ℝ)|+‖e‖)/δ<1 by linarith)
  constructor <;> linarith [abs_nonneg (k-(projIcc 0 1 zero_le_one k : ℝ)),norm_nonneg e]

theorem masked_maps (F : Fan) {L R c d δ : ℝ} (hδ : 0<δ)
    (hc : c∈Ioo L R) (hd : d∈Ioo L R)
    (valid : ∀ h ∈ Ioo L R, F.N (F.V h)=h*F.D (F.V h)) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      ∀ t x, H t x=F.move x (bend L R c (c+(t.val*limitWeight (F.scale x) (F.err x) δ)*(d-c)) (F.angle x)) := by
  let dst (t : Time) (k : ℝ) (e : Space) := c+(t.val*limitWeight k e δ)*(d-c)
  have ok (t k e) : dst t k e ∈ Ioo L R := by
    have A := mul_nonneg t.property.1 (weight_mem hδ k e).1
    have B := mul_le_one₀ t.property.2 (weight_mem hδ k e).1 (weight_mem hδ k e).2
    dsimp [dst]
    rcases le_total c d with cd|dc
    · constructor <;> nlinarith [hc.1,hd.2,mul_nonneg A (sub_nonneg.mpr cd),mul_nonneg (sub_nonneg.mpr B) (sub_nonneg.mpr cd)]
    · constructor <;> nlinarith [hd.1,hc.2,mul_nonneg A (sub_nonneg.mpr dc),mul_nonneg (sub_nonneg.mpr B) (sub_nonneg.mpr dc)]
  let g (t : Time) (k : ℝ) (e : Space) : ℝ ≃ₜ ℝ := {
    toFun := bend L R c (dst t k e), invFun := bend L R (dst t k e) c
    left_inv := undo hc (ok t k e),right_inv := undo (ok t k e) hc
    continuous_toFun := continuous_bend L R continuous_const continuous_const continuous_id (fun _ => hc)
    continuous_invFun := continuous_bend L R continuous_const continuous_const continuous_id (fun _ => ok t k e) }
  have cdst : Continuous (fun p : Time × ℝ × ℝ × Space => dst p.1 p.2.2.1 p.2.2.2) :=
    continuous_const.add (((continuous_subtype_val.comp continuous_fst).mul
      ((weight_cont δ).comp (continuous_snd.comp continuous_snd))).mul continuous_const)
  exact F.lift_maps L R valid g (fun t k e h n => outside hc _ _ (by
    by_cases lo : L<h
    · exact Or.inr (le_of_not_gt (fun hi => n ⟨lo,hi⟩))
    · exact Or.inl (le_of_not_gt lo))) (fun t k e h insideH => inside hc (ok t k e) insideH)
    (fun k e h => by change bend _ _ _ (dst 0 k e) h=h;simp [dst])
    (continuous_bend L R continuous_const cdst (continuous_fst.comp continuous_snd) (fun _ => hc))
    (continuous_bend L R cdst continuous_const (continuous_fst.comp continuous_snd) (fun p => ok _ _ _))

theorem masked_motion (F : Fan) {L R c d δ : ℝ} (hδ : 0<δ)
    (hc : c∈Ioo L R) (hd : d∈Ioo L R)
    (valid : ∀ h ∈ Ioo L R, F.N (F.V h)=h*F.D (F.V h)) (S : Set Space) :
    AmbientIsotopic S ((fun x => F.move x (bend L R c (c+limitWeight (F.scale x) (F.err x) δ*(d-c)) (F.angle x))) '' S) := by
  obtain ⟨H,cf,ci,zero,act⟩ := masked_maps F hδ hc hd valid
  exact ⟨H,cf,ci,zero,image_congr (fun x _ => by simpa using! act 1 x)⟩

end Trefoil.Slide
