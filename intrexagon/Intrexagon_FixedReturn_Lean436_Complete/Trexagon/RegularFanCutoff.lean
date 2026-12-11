import TrexagonCompat
import RegularFanEstimate

namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

noncomputable def angularTent (L R c h : ℝ) : ℝ :=
  max 0 (min ((h-L)/(c-L)) ((R-h)/(R-c)))

theorem angularTent_mem {L R c : ℝ} (hc : c ∈ Ioo L R) (h : ℝ) :
    angularTent L R c h ∈ Icc (0:ℝ) 1 := by
  refine ⟨le_max_left .., max_le zero_le_one ?_⟩
  rcases le_total h c with before | after
  · exact (min_le_left ..).trans ((div_le_one (sub_pos.mpr hc.1)).mpr (by linarith))
  · exact (min_le_right ..).trans ((div_le_one (sub_pos.mpr hc.2)).mpr (by linarith))

theorem angularTent_lipschitz (L R c : ℝ) :
    LipschitzWith (max ‖(c-L)⁻¹‖₊ ‖(R-c)⁻¹‖₊) (angularTent L R c) := by
  have left : LipschitzWith ‖(c-L)⁻¹‖₊ (fun h : ℝ => (h-L)/(c-L)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have eq : (x-L)/(c-L)-(y-L)/(c-L) = (c-L)⁻¹*(x-y) := by ring
    rw [eq,abs_mul]
    simp [abs_inv]
  have right : LipschitzWith ‖(R-c)⁻¹‖₊ (fun h : ℝ => (R-h)/(R-c)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have eq : (R-x)/(R-c)-(R-y)/(R-c) = (R-c)⁻¹*(y-x) := by ring
    rw [eq,abs_mul,abs_sub_comm y x]
    simp [abs_inv]
  exact (left.min right).const_max 0

theorem limitWeight_lipschitz {U : Set Space} {k : Space → ℝ} {e : Space → Space}
    {Ck Ce : ℝ≥0} (kLip : LipschitzOnWith Ck k U)
    (eLip : LipschitzOnWith Ce e U) (δ : ℝ) :
    LipschitzOnWith (‖δ⁻¹‖₊ * (Ck+Ck+Ce)) (fun x => limitWeight (k x) (e x) δ) U := by
  have clip : LipschitzWith 1 (fun z : ℝ => (projIcc 0 1 zero_le_one z : ℝ)) := by
    simpa using! (LipschitzWith.subtype_val (Icc (0:ℝ) 1)).comp
      (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 from zero_le_one))
  have clipped : LipschitzOnWith Ck (fun x => (projIcc 0 1 zero_le_one (k x) : ℝ)) U := by
    simpa using! clip.comp_lipschitzOnWith kLip
  have ab : LipschitzOnWith (Ck+Ck) (fun x => |k x-(projIcc 0 1 zero_le_one (k x) : ℝ)|) U := by
    simpa only [one_mul,Function.comp_def,Real.norm_eq_abs] using!
      (lipschitzWith_one_norm (E := ℝ)).comp_lipschitzOnWith (kLip.sub clipped)
  have en : LipschitzOnWith Ce (fun x => ‖e x‖) U := by
    simpa only [one_mul,Function.comp_def] using!
      (lipschitzWith_one_norm (E := Space)).comp_lipschitzOnWith eLip
  have affine : LipschitzWith ‖δ⁻¹‖₊ (fun z : ℝ => 1-z/δ) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    have eq : (1-x/δ)-(1-y/δ) = δ⁻¹*(y-x) := by ring
    rw [eq,abs_mul,abs_sub_comm y x]
    simp [abs_inv]
  exact (affine.const_max 0).comp_lipschitzOnWith (ab.add en)

theorem bounded_cutoff_mul_lipschitz {U : Set Space} {f g : Space → ℝ}
    {Cf Cg : ℝ≥0} (fLip : LipschitzOnWith Cf f U) (gLip : LipschitzOnWith Cg g U)
    (fb : ∀ x ∈ U, |f x| ≤ 1) (gb : ∀ x ∈ U, |g x| ≤ 1) :
    LipschitzOnWith (Cf+Cg) (fun x => f x*g x) U := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq]
  have eq : f x*g x-f y*g y = f x*(g x-g y)+(f x-f y)*g y := by ring
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have fDiff := fLip.dist_le_mul x hx y hy
  have gDiff := gLip.dist_le_mul x hx y hy
  rw [Real.dist_eq] at fDiff gDiff
  calc
    |f x| *|g x-g y|+|f x-f y| *|g y| ≤ |g x-g y|+|f x-f y| :=
      add_le_add (mul_le_of_le_one_left (abs_nonneg _) (fb x hx))
        (mul_le_of_le_one_right (abs_nonneg _) (gb y hy))
    _ ≤ (Cg:ℝ)*dist x y+(Cf:ℝ)*dist x y := add_le_add gDiff fDiff
    _ = (↑(Cf+Cg):ℝ)*dist x y := by push_cast; ring

noncomputable def fanCutoff (F : Fan) (L R c δ : ℝ) (x : Space) : ℝ :=
  limitWeight (F.scale x) (F.err x) δ * angularTent L R c (F.angle x)

theorem fanCutoff_bound (F : Fan) {L R c δ : ℝ} (hc : c ∈ Ioo L R)
    (positive : 0 < δ) (x : Space) : |fanCutoff F L R c δ x| ≤ 1 := by
  have W := weight_mem positive (F.scale x) (F.err x)
  have T := angularTent_mem hc (F.angle x)
  rw [fanCutoff,abs_of_nonneg (mul_nonneg W.1 T.1)]
  exact mul_le_one₀ W.2 T.1 T.2

theorem fanCutoff_lipschitz (F : Fan) {U : Set Space} {L R c δ : ℝ}
    {Ch Ck Ce : ℝ≥0} (hc : c ∈ Ioo L R) (positive : 0 < δ)
    (hLip : LipschitzOnWith Ch F.angle U) (kLip : LipschitzOnWith Ck F.scale U)
    (eLip : LipschitzOnWith Ce F.err U) :
    LipschitzOnWith (‖δ⁻¹‖₊*(Ck+Ck+Ce) + max ‖(c-L)⁻¹‖₊ ‖(R-c)⁻¹‖₊*Ch)
      (fanCutoff F L R c δ) U := by
  apply bounded_cutoff_mul_lipschitz (limitWeight_lipschitz kLip eLip δ)
    ((angularTent_lipschitz L R c).comp_lipschitzOnWith hLip)
  · intro x _
    rw [abs_of_nonneg (weight_mem positive _ _).1]
    exact (weight_mem positive _ _).2
  · intro x _
    change |angularTent L R c (F.angle x)| ≤ 1
    rw [abs_of_nonneg (angularTent_mem hc _).1]
    exact (angularTent_mem hc _).2

theorem nearby_angularTent_lipschitz {L R c : ℝ} (hc : c ∈ Ioo L R) :
    ∃ (σ : ℝ) (Ct : ℝ≥0), 0 < σ ∧ ∀ z : ℝ, |z-c| < σ →
      z ∈ Ioo L R ∧ max ‖(z-L)⁻¹‖₊ ‖(R-z)⁻¹‖₊ ≤ Ct := by
  let Ct : ℝ≥0 := max ‖(c-L)⁻¹‖₊ ‖(R-c)⁻¹‖₊+1
  have cont : ContinuousAt (fun z : ℝ => max ‖(z-L)⁻¹‖ ‖(R-z)⁻¹‖) c := by
    exact lipschitzWith_max.continuous.continuousAt.comp
      (((continuousAt_id.sub continuousAt_const).inv₀ (sub_pos.mpr hc.1).ne').norm.prodMk
        ((continuousAt_const.sub continuousAt_id).inv₀ (sub_pos.mpr hc.2).ne').norm)
  have bound : ∀ᶠ z in 𝓝 c, max ‖(z-L)⁻¹‖ ‖(R-z)⁻¹‖ < (Ct:ℝ) :=
    cont.eventually_lt_const (by
      change max ‖(c-L)⁻¹‖ ‖(R-c)⁻¹‖ < max ‖(c-L)⁻¹‖ ‖(R-c)⁻¹‖+1
      linarith)
  obtain ⟨σ,positive,window⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_Ioo.mem_nhds hc) bound)
  refine ⟨σ,Ct,positive,?_⟩
  intro z hz
  have inside := window (show z ∈ ball c σ by simpa only [mem_ball,Real.dist_eq] using! hz)
  exact ⟨inside.1,by exact_mod_cast inside.2.le⟩

end
end Trefoil.Slide
