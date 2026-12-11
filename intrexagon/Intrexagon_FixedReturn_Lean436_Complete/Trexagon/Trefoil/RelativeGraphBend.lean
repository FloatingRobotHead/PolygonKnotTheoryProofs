import TrexagonCompat
import Trefoil.AngleSlide
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Trefoil.Tangle
open Set Metric Filter
open scoped Topology
noncomputable section

private abbrev GraphSpace := ℝ × ℝ × ℝ

private theorem tube_width (lo hi : ℝ → ℝ) (cl : Continuous lo) (ch : Continuous hi)
    (order : ∀ x, lo x ≤ hi x) (R : Set GraphSpace) (closed : IsClosed R) :
    ∃ w : ℝ → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧
      (∀ x, (∀ k ∈ Icc (lo x) (hi x), (x,0,k) ∉ R) → 0 < w x) ∧
      ∀ x z y, (x,z,y) ∈ R → |z| < w x → y ≤ lo x - w x ∨ hi x + w x ≤ y := by
  classical
  let visit (p : GraphSpace × Time) : GraphSpace :=
    (p.1.1, p.1.2.1, p.1.2.2 + (1-p.2.val)*lo p.1.1 + p.2.val*hi p.1.1)
  have cv : Continuous visit := by dsimp [visit]; fun_prop
  let bad := Prod.fst '' (visit ⁻¹' R)
  have cb : IsClosed bad := isClosedMap_fst_of_compactSpace _ (closed.preimage cv)
  by_cases ne : bad.Nonempty
  · let w (x : ℝ) := infDist (x,(0:ℝ),(0:ℝ)) bad
    refine ⟨w,(continuous_infDist_pt bad).comp (continuous_id.prodMk continuous_const),
      fun _ => infDist_nonneg,?_,?_⟩
    · intro x avoid
      apply (cb.notMem_iff_infDist_pos ne).mp
      rintro ⟨⟨p,t⟩,hit,rfl⟩
      have bounds := convex_Icc (lo x) (hi x) (left_mem_Icc.mpr (order x)) (right_mem_Icc.mpr (order x))
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 t.val)
      exact avoid _ bounds (by simpa [visit] using! hit)
    · intro x z y hit small
      apply Classical.byContradiction
      intro inside
      push_neg at inside
      let k := max (lo x) (min (hi x) y)
      have le := order x
      have hk : k ∈ Icc (lo x) (hi x) := ⟨le_max_left ..,max_le le (min_le_left ..)⟩
      have diff : |y-k| < w x := by
        rcases le_total y (lo x) with h|h
        · simp only [k,min_eq_right (h.trans le),max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
          linarith [inside.1]
        rcases le_total y (hi x) with j|j
        · simp [k,min_eq_right j,max_eq_right h,(abs_nonneg z).trans_lt small]
        · simp only [k,min_eq_left j,max_eq_right le,abs_of_nonneg (sub_nonneg.mpr j)]
          linarith [inside.2]
      have realize : ∃ t : Time, (1-t.val)*lo x+t.val*hi x=k := by
        rcases le.eq_or_lt with eq|strict
        · exact ⟨0,by simp [le_antisymm hk.1 (hk.2.trans eq.ge)]⟩
        · let t := (k-lo x)/(hi x-lo x)
          have pos := sub_pos.mpr strict
          refine ⟨⟨t,div_nonneg (sub_nonneg.mpr hk.1) pos.le,
            (div_le_one pos).mpr (by linarith [hk.2])⟩,?_⟩
          change (1-t)*lo x+t*hi x=k
          dsimp [t]; field_simp <;> ring
      obtain ⟨t,eq⟩ := realize
      have mem : (x,z,y-k) ∈ bad := by
        refine ⟨((x,z,y-k),t),?_,rfl⟩
        change (x,z,y-k+(1-t.val)*lo x+t.val*hi x) ∈ R
        rwa [add_assoc,eq,sub_add_cancel]
      have lb := infDist_le_dist_of_mem (x := (x,(0:ℝ),(0:ℝ))) mem
      change w x ≤ max (dist x x) (max (dist 0 z) (dist 0 (y-k))) at lb
      simp only [dist_self,Real.dist_eq,zero_sub,abs_neg] at lb
      exact (not_lt_of_ge lb) (max_lt ((abs_nonneg z).trans_lt small) (max_lt small diff))
  · have empty : R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,z,y⟩ hit
      apply ne
      refine ⟨(x,z,y-lo x),((x,z,y-lo x),(0:Time)),?_,rfl⟩
      simpa [visit] using! hit
    exact ⟨fun _ => 1,continuous_const,fun _ => zero_le_one,fun _ _ => zero_lt_one,
      fun x z y hit => (empty ▸ hit : (x,z,y) ∈ (∅ : Set GraphSpace)).elim⟩

private theorem bend_bound {l r c : ℝ} (hc : c ∈ Ioo l r) (d y : ℝ) :
    |Slide.bend l r c d y-y| ≤ |d-c| := by
  have tent : min ((y-l)/(c-l)) ((r-y)/(r-c)) ≤ 1 := by
    rcases le_total y c with h|h
    · exact (min_le_left ..).trans ((div_le_one (sub_pos.mpr hc.1)).mpr (by linarith))
    · exact (min_le_right ..).trans ((div_le_one (sub_pos.mpr hc.2)).mpr (by linarith))
  simp only [Slide.bend,add_sub_cancel_left,abs_mul,abs_of_nonneg (le_max_left (0:ℝ) _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (max_le zero_le_one tent)

theorem relative_graph_bend_controlled (lo hi : ℝ → ℝ) (cl : Continuous lo) (ch : Continuous hi)
    (order : ∀ x, lo x ≤ hi x) (R : Set (ℝ × ℝ × ℝ)) (closed : IsClosed R)
    (clear : ∀ x, lo x < hi x → ∀ k ∈ Icc (lo x) (hi x), (x,0,k) ∉ R) :
    ∃ H : Time → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ),
      Continuous (fun p : Time × (ℝ × ℝ × ℝ) => H p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℝ × ℝ) => (H p.1).symm p.2) ∧
      (∀ p, H 0 p=p) ∧ (∀ t p, p ∈ R → H t p=p) ∧
      (∀ x, H 1 (x,0,hi x)=(x,0,lo x)) ∧
      ∀ t p, (H t p).1=p.1 ∧ (H t p).2.1=p.2.1 ∧
        |(H t p).2.2-p.2.2| ≤ hi p.1-lo p.1 := by
  obtain ⟨w,cw,nn,pos,safe⟩ := tube_width lo hi cl ch order R closed
  let weight (x z : ℝ) := max 0 (1-|z|/w x)
  let mark (s : Time) (x z : ℝ) := hi x+(s.val*weight x z)*(lo x-hi x)
  let move (s t : Time) (p : GraphSpace) : GraphSpace :=
    (p.1,p.2.1,Slide.bend (lo p.1-w p.1) (hi p.1+w p.1)
      (mark s p.1 p.2.1) (mark t p.1 p.2.1) p.2.2)
  have weightI (x z) : weight x z ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (nn _)))⟩
  have between (s : Time) (x z : ℝ) : mark s x z ∈ Icc (lo x) (hi x) := by
    have a := mul_nonneg s.property.1 (weightI x z).1
    have b := mul_le_one₀ s.property.2 (weightI x z).1 (weightI x z).2
    dsimp [mark]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr (order x)) a,
      mul_nonneg (sub_nonneg.mpr (order x)) (sub_nonneg.mpr b)]
  have good (s : Time) {x : ℝ} (wp : 0<w x) (z : ℝ) :
      mark s x z ∈ Ioo (lo x-w x) (hi x+w x) :=
    ⟨(sub_lt_self _ wp).trans_le (between s x z).1,(between s x z).2.trans_lt (lt_add_of_pos_right _ wp)⟩
  have same {x : ℝ} (no : ¬0<w x) : lo x=hi x :=
    (order x).eq_of_not_lt (fun h => no (pos x (clear x h)))
  have trivial {x : ℝ} (eq : lo x=hi x) (s t : Time) (z y : ℝ) :
      move s t (x,z,y)=(x,z,y) := by simp [move,mark,eq]
  have undo (s t : Time) (p : GraphSpace) : move t s (move s t p)=p := by
    obtain ⟨x,z,y⟩ := p
    by_cases wp : 0<w x
    · exact congrArg (fun a => (x,z,a)) (Slide.undo (good s wp z) (good t wp z) y)
    · rw [trivial (same wp) s t z y]; exact trivial (same wp) t s z y
  have displacement (s t : Time) (p : GraphSpace) :
      |(move s t p).2.2-p.2.2| ≤ hi p.1-lo p.1 := by
    by_cases wp : 0 < w p.1
    · apply (bend_bound (good s wp _) _ _).trans
      exact abs_le.mpr ⟨by linarith [(between t p.1 p.2.1).1,(between s p.1 p.2.1).2],
        by linarith [(between s p.1 p.2.1).1,(between t p.1 p.2.1).2]⟩
    · rw [trivial (same wp) s t p.2.1 p.2.2,same wp]; simp
  have cm (S T : Time → Time) (cs : Continuous S) (ct : Continuous T) :
      Continuous (fun p : Time × GraphSpace => move (S p.1) (T p.1) p.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let x (q : Time × GraphSpace) := q.2.1
    let z (q : Time × GraphSpace) := q.2.2.1
    let y (q : Time × GraphSpace) := q.2.2.2
    have cx : Continuous x := continuous_fst.comp continuous_snd
    have cz : Continuous z := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have cy : Continuous y := continuous_snd.comp (continuous_snd.comp continuous_snd)
    apply cx.continuousAt.prodMk
    apply cz.continuousAt.prodMk
    by_cases wp : 0 < w (x p)
    · have mk (U : Time → Time) (cu : Continuous U) :
          ContinuousAt (fun q => mark (U q.1) (x q) (z q)) p := by
        dsimp only [mark,weight]
        fun_prop (disch := exact wp.ne')
      let left := fun q => lo (x q) - w (x q)
      let right := fun q => hi (x q) + w (x q)
      have ml := mk S cs
      have e := good (S p.1) wp (z p)
      change ContinuousAt (fun q => Slide.bend (left q) (right q)
        (mark (S q.1) (x q) (z q)) (mark (T q.1) (x q) (z q)) (y q)) p
      unfold Slide.bend
      exact cy.continuousAt.add (((mk T ct).sub ml).mul (continuousAt_const.max
        (((cy.continuousAt.sub (((cl.comp cx).sub (cw.comp cx)).continuousAt)).div
          (ml.sub (((cl.comp cx).sub (cw.comp cx)).continuousAt)) (sub_pos.mpr e.1).ne').min
        (((((ch.comp cx).add (cw.comp cx)).continuousAt).sub cy.continuousAt).div
          ((((ch.comp cx).add (cw.comp cx)).continuousAt).sub ml) (sub_pos.mpr e.2).ne'))))
    · let delta (q : Time × GraphSpace) := (move (S q.1) (T q.1) q.2).2.2 - y q
      have bound (q) : |delta q| ≤ hi (x q)-lo (x q) := displacement _ _ _
      have limit : Tendsto (fun q => hi (x q)-lo (x q)) (𝓝 p) (𝓝 0) := by
        simpa only [Pi.sub_apply,Function.comp_apply,same wp,sub_self] using! ((ch.comp cx).sub (cl.comp cx)).tendsto p
      have zero := (tendsto_zero_iff_abs_tendsto_zero delta).mpr (squeeze_zero (fun q => abs_nonneg (delta q)) bound limit)
      have e := trivial (same wp) (S p.1) (T p.1) (z p) (y p)
      unfold ContinuousAt
      convert! zero.add (cy.tendsto p) using 1
      · ext q; exact (sub_add_cancel _ _).symm
      · simp only [zero_add]; exact congrArg 𝓝 (congrArg (fun q : GraphSpace => q.2.2) e)
  have f := cm (fun _ => 0) id continuous_const continuous_id
  have i := cm id (fun _ => 0) continuous_id continuous_const
  let H (t : Time) : GraphSpace ≃ₜ GraphSpace := {
    toFun := move 0 t, invFun := move t 0, left_inv := undo 0 t, right_inv := undo t 0
    continuous_toFun := f.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := i.comp (continuous_const.prodMk continuous_id) }
  refine ⟨H,f,i,fun p => by simp [H,move],?_,?_,fun t p => ⟨rfl,rfl,displacement 0 t p⟩⟩
  · rintro t ⟨x,z,y⟩ hit
    by_cases inside : |z| < w x
    · exact congrArg (fun k => (x,z,k)) (Slide.outside (good 0 ((abs_nonneg z).trans_lt inside) z)
        (mark t x z) y (safe x z y hit inside))
    by_cases wp : 0<w x
    · have zero : weight x z=0 := max_eq_left (sub_nonpos.mpr ((one_le_div wp).mpr (le_of_not_gt inside)))
      simp [H,move,mark,zero]
    · exact trivial (same wp) _ _ _ _
  · intro x
    by_cases wp : 0<w x
    · have z : weight x 0=1 := by simp [weight]
      have e := Slide.mark (good 0 wp 0) (mark 1 x 0)
      apply congrArg (fun k => (x,(0:ℝ),k))
      simpa [mark,z] using! e
    · rw [same wp]; exact trivial (same wp) _ _ _ _

theorem relative_graph_bend (lo hi : ℝ → ℝ) (cl : Continuous lo) (ch : Continuous hi)
    (order : ∀ x, lo x ≤ hi x) (R : Set (ℝ × ℝ × ℝ)) (closed : IsClosed R)
    (clear : ∀ x, lo x < hi x → ∀ k ∈ Icc (lo x) (hi x), (x,0,k) ∉ R) :
    ∃ H : Time → (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ),
      Continuous (fun p : Time × (ℝ × ℝ × ℝ) => H p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℝ × ℝ) => (H p.1).symm p.2) ∧
      (∀ p, H 0 p=p) ∧ (∀ t p, p ∈ R → H t p=p) ∧
      ∀ x, H 1 (x,0,hi x)=(x,0,lo x) := by
  obtain ⟨H,cf,ci,z,fix,move,_⟩ := relative_graph_bend_controlled lo hi cl ch order R closed clear
  exact ⟨H,cf,ci,z,fix,move⟩

end
end Trefoil.Tangle
