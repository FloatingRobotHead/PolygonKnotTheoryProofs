import TrexagonCompat
import PhysicalBandFlatten
import Trefoil.CommonSurgery
import Trefoil.RegularBandSphere
import StandardTorusRadial

namespace Trefoil.Tangle
open Set Filter Metric Diagram.TwoStrand
open scoped Topology
noncomputable section
open private bandClamp from PhysicalBandFlatten
open private nonvanishing_strand from CrossingBands
open private strand_half_bound from Trefoil.RegularBandSphere

private noncomputable def slide (a b z : ℝ) := min z 0 + rayMap a 1 b 1 (max 0 z)

private theorem slide_lo {a b z : ℝ} (ha : a∈Ioo (0:ℝ) 1) (h : z≤0) : slide a b z=z := by
  simp [slide,min_eq_left h,max_eq_left h,rayMap_low ha.2.le ha.1.le]

private theorem slide_pos {a b z : ℝ} (h : 0≤z) : slide a b z=rayMap a 1 b 1 z := by
  simp [slide,min_eq_right h,max_eq_right h]

private theorem slide_hi {a b z : ℝ} (ha : a∈Ioo (0:ℝ) 1) (h : 1≤z) : slide a b z=z := by
  rw [slide_pos (zero_le_one.trans h),rayMap_high ha.1 ha.2.le (fun x => (ha.2.ne x).elim) h]; ring

private theorem slide_inv {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (z : ℝ) :
    slide b a (slide a b z)=z := by
  rcases le_total z 0 with h|h
  · rw [slide_lo ha h,slide_lo hb h]
  rw [slide_pos h,slide_pos (rayMap_nonneg ha.1 hb.1 hb.2.le h)]
  exact rayMap_inverse ha.1 hb.1 ha.2.le hb.2.le (iff_of_false ha.2.ne hb.2.ne) z

private theorem slide_cont {X : Type*} [TopologicalSpace X] {a b z : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cz : Continuous z)
    (ha : ∀ p, a p∈Ioo (0:ℝ) 1) (hb : ∀ p, b p∈Ioo (0:ℝ) 1) :
    Continuous (fun p => slide (a p) (b p) (z p)) :=
  (cz.min continuous_const).add (continuous_rayMap ca continuous_const cb continuous_const
    (continuous_const.max cz) (fun p => (ha p).1) (fun p => (hb p).2.le) (fun p h => ((ha p).2.ne h).elim))

private theorem slide_mono {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    StrictMono (slide a b) := by
  have inj := Function.LeftInverse.injective (slide_inv ha hb)
  rcases (slide_cont continuous_const continuous_const continuous_id (fun _ => ha) (fun _ => hb)).strictMono_of_inj inj with h|h
  · exact h
  · have bad := h (show (0:ℝ)<1 by norm_num)
    change slide a b 1<slide a b 0 at bad
    rw [slide_lo ha le_rfl,slide_hi ha le_rfl] at bad
    linarith

theorem band_slide_mark {k a b : ℝ} (nk : k≠0) (small : |k|<1/4)
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    ∃ (H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (f : Time → Time), StrictMono f ∧
      (∀ z : Time, z.val=a → (f z).val=b) ∧
      (∀ p : ℝ × ℂ, p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖ → H p=p) ∧
      ∀ z u : Time, H (chordBand k (z,u))=chordBand k (f z,u) := by
  let v (z : ℝ) := crossingStrand k (bandClamp z)
  have vn (z : ℝ) : v z≠0 := nonvanishing_strand nk _
  have vb (z : ℝ) : ‖v z‖≤1/2 := strand_half_bound small _
  let F := bandFlatten k nk
  let weight (w : ℂ) := max 0 (min 1 (2-‖w‖))
  let dest (w : ℂ) := (1-weight w)*a+weight w*b
  have cw : Continuous weight := by dsimp [weight]; fun_prop
  have cd : Continuous dest := ((continuous_const.sub cw).mul continuous_const).add (cw.mul continuous_const)
  have destIn (w : ℂ) : dest w∈Ioo (0:ℝ) 1 := by
    have l : 0≤weight w := le_max_left ..
    have h : weight w≤1 := max_le zero_le_one (min_le_left ..)
    exact convex_Ioo (0:ℝ) 1 ha hb (sub_nonneg.mpr h) l (sub_add_cancel 1 (weight w))
  let G : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) :=
    { toFun := fun p => (slide a (dest p.2) p.1,p.2)
      invFun := fun p => (slide (dest p.2) a p.1,p.2)
      left_inv := fun p => Prod.ext (slide_inv ha (destIn _) _) rfl
      right_inv := fun p => Prod.ext (slide_inv (destIn _) ha _) rfl
      continuous_toFun := (slide_cont continuous_const (cd.comp continuous_snd) continuous_fst (fun _ => ha)
        (fun p => destIn p.2)).prodMk continuous_snd
      continuous_invFun := (slide_cont (cd.comp continuous_snd) continuous_const continuous_fst (fun p => destIn p.2)
        (fun _ => ha)).prodMk continuous_snd }
  have zero := slide_lo (b:=b) ha (le_refl 0)
  have one := slide_hi (b:=b) ha (le_refl 1)
  have mono := slide_mono ha hb
  let f (z : Time) : Time := ⟨slide a b z.val,zero ▸ mono.monotone z.property.1,one ▸ mono.monotone z.property.2⟩
  refine ⟨F.trans (G.trans F.symm),f,fun _ _ h => mono h,?_,?_,?_⟩
  · intro z hz
    change slide a b z.val=b
    rw [hz,slide_pos ha.1.le]
    exact (rayMap_marks ha.1 ha.2.le (fun h => (ha.2.ne h).elim)).1
  · intro p out
    change F.symm (G (F p))=p
    apply F.symm_apply_eq.mpr
    refine Prod.ext ?_ rfl
    change slide a (dest (p.2/v p.1)) p.1=p.1
    rcases out with low|high|outside
    · exact slide_lo ha low
    · exact slide_hi ha high
    · have d : 2≤‖p.2/v p.1‖ := by
        rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr (vn _))]; linarith [vb p.1]
      have w : weight (p.2/v p.1)=0 := max_eq_left (le_trans (min_le_right ..) (by linarith))
      simp only [dest,w,sub_zero,one_mul,zero_mul,add_zero,slide,rayMap_id ha.1 ha.2.le]
      rcases le_total p.1 0 with h|h <;> simp [h]
  · intro z u
    change F.symm (G (F _))=_
    apply F.symm_apply_eq.mpr
    have coord (j : Time) : F (chordBand k (j,u))=(j.val,(u.val:ℂ)) :=
      bandFlatten_rectangle k nk (j,u)
    change G (F (chordBand k (z,u)))=F (chordBand k (f z,u))
    rw [coord,coord]
    have w : weight (u.val:ℂ)=1 := by
      simp only [weight,Complex.norm_real,Real.norm_of_nonneg u.property.1]
      rw [min_eq_left (by linarith [u.property.2]),max_eq_right zero_le_one]
    exact Prod.ext (by change slide a (dest _) z.val=slide a b z.val; simp [dest,w]) rfl

end
end Trefoil.Tangle
