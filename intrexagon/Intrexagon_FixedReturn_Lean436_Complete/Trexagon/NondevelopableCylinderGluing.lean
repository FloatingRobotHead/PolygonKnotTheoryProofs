import TrexagonCompat
import Trefoil.TangleWinding
import Mathlib.Topology.Order.ProjIcc

namespace Trefoil.Nondevelopable.CylinderGluing
open Set Metric
open scoped Topology
noncomputable section

abbrev HeightSpace := ℝ × ℂ

structure RelativeSlabMotion (lo hi : ℝ) where
  map : Time → HeightSpace ≃ₜ HeightSpace
  continuous_map : Continuous (fun v : Time × HeightSpace => map v.1 v.2)
  continuous_symm : Continuous (fun v : Time × HeightSpace => (map v.1).symm v.2)
  initial : ∀ x, map 0 x = x
  height : ∀ t x, (map t x).1 = x.1
  exterior : ∀ t x, (x.1 ∉ Ioo lo hi ∨ 1 ≤ ‖x.2‖) → map t x = x

def slabPoint (lo hi : ℝ) (z : Time) (x : ℂ) : HeightSpace :=
  (lo + (hi-lo)*(z:ℝ),x)

theorem extend_closed_height_motion
    (H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ)
    (level : ∀ v, (H v).1 = v.1)
    (start : ∀ z x, H ((0,z),x) = ((0,z),x))
    (rim : ∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x))
    (faces : ∀ t x, H ((t,0),x) = ((t,0),x) ∧
      H ((t,1),x) = ((t,1),x))
    {lo hi : ℝ} (gap : lo < hi) :
    ∃ M : RelativeSlabMotion lo hi, ∀ t z x,
      M.map t (slabPoint lo hi z x) =
        slabPoint lo hi z (H ((t,z),x)).2 := by
  let clip : ℝ → Time := projIcc 0 1 zero_le_one
  let normal (z : ℝ) := clip ((z-lo)/(hi-lo))
  have cn : Continuous normal := continuous_projIcc.comp
    ((continuous_id.sub continuous_const).div_const (hi-lo))
  have normal_at (z : Time) : normal (lo+(hi-lo)*(z:ℝ)) = z := by
    dsimp [normal]
    rw [show (lo+(hi-lo)*(z:ℝ)-lo)/(hi-lo) = (z:ℝ) by
      field_simp [(sub_pos.mpr gap).ne'] <;> ring]
    exact projIcc_of_mem _ z.property
  have invlevel (v) : (H.symm v).1 = v.1 := by
    rw [← level (H.symm v), H.apply_symm_apply]
  have forward_inverse (v : Time × Time) (x : ℂ) :
      (H (v,(H.symm (v,x)).2)).2 = x := by
    have eq : (v,(H.symm (v,x)).2) = H.symm (v,x) :=
      Prod.ext (invlevel (v,x)).symm rfl
    rw [eq,H.apply_symm_apply]
  have inverse_forward (v : Time × Time) (x : ℂ) :
      (H.symm (v,(H (v,x)).2)).2 = x := by
    have eq : (v,(H (v,x)).2) = H (v,x) :=
      Prod.ext (level (v,x)).symm rfl
    rw [eq,H.symm_apply_apply]
  let F (t : Time) (x : HeightSpace) : HeightSpace :=
    (x.1,(H ((t,normal x.1),x.2)).2)
  let G (t : Time) (x : HeightSpace) : HeightSpace :=
    (x.1,(H.symm ((t,normal x.1),x.2)).2)
  have cf : Continuous (fun v : Time × HeightSpace => F v.1 v.2) := by
    dsimp [F]
    exact continuous_snd.fst.prodMk
      ((H.continuous.comp ((continuous_fst.prodMk
        (cn.comp continuous_snd.fst)).prodMk continuous_snd.snd)).snd)
  have cg : Continuous (fun v : Time × HeightSpace => G v.1 v.2) := by
    dsimp [G]
    exact continuous_snd.fst.prodMk
      ((H.symm.continuous.comp ((continuous_fst.prodMk
        (cn.comp continuous_snd.fst)).prodMk continuous_snd.snd)).snd)
  let M (t : Time) : HeightSpace ≃ₜ HeightSpace := {
    toFun := F t
    invFun := G t
    left_inv := fun x => Prod.ext rfl (inverse_forward _ _)
    right_inv := fun x => Prod.ext rfl (forward_inverse _ _)
    continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := cg.comp (continuous_const.prodMk continuous_id) }
  refine ⟨⟨M,cf,cg,?_,fun _ _ => rfl,?_⟩,?_⟩
  · intro x
    change (x.1,(H ((0,normal x.1),x.2)).2) = x
    rw [start]
  · intro t x outside
    change (x.1,(H ((t,normal x.1),x.2)).2) = x
    rcases outside with height|radial
    · have sides : x.1 ≤ lo ∨ hi ≤ x.1 := by
        rcases le_or_gt x.1 lo with below|above
        · exact Or.inl below
        · exact Or.inr (le_of_not_gt (fun upper => height ⟨above,upper⟩))
      rcases sides with below|above
      · have e : normal x.1 = 0 := by
          exact projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr below) (sub_pos.mpr gap).le)
        rw [e,(faces t x.2).1]
      · have e : normal x.1 = 1 := by
          apply projIcc_of_right_le
          exact (one_le_div (sub_pos.mpr gap)).mpr (sub_le_sub_right above lo)
        rw [e,(faces t x.2).2]
    · rw [rim _ _ radial]
  · intro t z x
    change (lo+(hi-lo)*(z:ℝ),(H ((t,normal (lo+(hi-lo)*(z:ℝ))),x)).2) = _
    rw [normal_at]
    rfl

def openCylinder (chart : HeightSpace ≃ₜ Space) (lo hi : ℝ) : Set Space :=
  chart '' (Ioo lo hi ×ˢ ball (0:ℂ) 1)

def closedCylinder (chart : HeightSpace ≃ₜ Space) (lo hi : ℝ) : Set Space :=
  chart '' (Icc lo hi ×ˢ closedBall (0:ℂ) 1)

def strand (chart : HeightSpace ≃ₜ Space) (lo hi : ℝ) (p : C(Time,ℂ))
    (u : Time) : Space := chart (slabPoint lo hi u (p u))

theorem strand_mem_closedCylinder (chart : HeightSpace ≃ₜ Space)
    {lo hi : ℝ} (gap : lo<hi) (p : C(Time,ℂ)) (u : Time) (inside : ‖p u‖≤1) :
    strand chart lo hi p u ∈ closedCylinder chart lo hi := by
  refine ⟨slabPoint lo hi u (p u),?_,rfl⟩
  constructor
  · change lo+(hi-lo)*(u:ℝ)∈Icc lo hi
    constructor <;> nlinarith [u.property.1,u.property.2]
  · simpa [slabPoint] using! inside

theorem relative_spatial_motion (chart : HeightSpace ≃ₜ Space)
    {lo hi : ℝ} (gap : lo<hi) (p q P Q : C(Time,ℂ))
    (relative : Tangle.Relative p q P Q {0,1}) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, x∉openCylinder chart lo hi → H t x=x) ∧
      ∀ u, H 1 (strand chart lo hi p u)=strand chart lo hi P u ∧
        H 1 (strand chart lo hi q u)=strand chart lo hi Q u := by
  obtain ⟨G,level,start,marks,rim,faces⟩ := relative
  obtain ⟨M,agrees⟩ := extend_closed_height_motion G level start rim
    (fun t x => ⟨faces 0 (by simp) t x,faces 1 (by simp) t x⟩) gap
  let H (t : Time) := chart.symm.trans ((M.map t).trans chart)
  have val (t : Time) (x : Space) : H t x=chart (M.map t (chart.symm x)) := rfl
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · exact chart.continuous.comp (M.continuous_map.comp
      (continuous_fst.prodMk (chart.symm.continuous.comp continuous_snd)))
  · exact chart.continuous.comp (M.continuous_symm.comp
      (continuous_fst.prodMk (chart.symm.continuous.comp continuous_snd)))
  · intro x; rw [val,M.initial,chart.apply_symm_apply]
  · intro t x outside
    have side : (chart.symm x).1∉Ioo lo hi ∨ 1≤‖(chart.symm x).2‖ := by
      by_cases h : (chart.symm x).1∈Ioo lo hi
      · refine Or.inr (le_of_not_gt ?_)
        intro radial
        exact outside ⟨chart.symm x,⟨h,by simpa using! radial⟩,chart.apply_symm_apply x⟩
      · exact Or.inl h
    rw [val,M.exterior t (chart.symm x) side,chart.apply_symm_apply]
  · intro u
    constructor
    · simp only [strand,val,chart.symm_apply_apply,agrees]
      rw [(marks u).1]
    · simp only [strand,val,chart.symm_apply_apply,agrees]
      rw [(marks u).2]

private theorem homeomorph_preserves_region {A : Set Space} (H : Space ≃ₜ Space)
    (fixed : ∀ x, x∉A → H x=x) : MapsTo H A A := by
  intro x hx
  by_contra outside
  have eq : H x=x := H.injective (fixed (H x) outside)
  exact outside (eq.symm ▸ hx)

theorem finite_disjoint_motions {ι : Type*} [Fintype ι]
    (A : ι → Set Space) (apart : Pairwise (fun i j => Disjoint (A i) (A j)))
    (L : ι → Time → Space ≃ₜ Space)
    (forward : ∀ i, Continuous (fun z : Time × Space => L i z.1 z.2))
    (backward : ∀ i, Continuous (fun z : Time × Space => (L i z.1).symm z.2))
    (start : ∀ i x, L i 0 x=x)
    (supported : ∀ i t x, x∉A i → L i t x=x) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ i t x, x∈A i → H t x=L i t x) ∧
      ∀ t x, (∀ i, L i t x=x) → H t x=x := by
  classical
  have preserve (i : ι) (t : Time) : MapsTo (L i t) (A i) (A i) :=
    homeomorph_preserves_region (L i t) (supported i t)
  have build (S : Finset ι) :
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
        (∀ x, H 0 x=x) ∧
        (∀ i∈S, ∀ t x, x∈A i → H t x=L i t x) ∧
        ∀ t x, (∀ i∈S, L i t x=x) → H t x=x := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd,
        fun _ => rfl,by simp,fun _ _ _ => rfl⟩
    | @insert i S fresh ih =>
      obtain ⟨G,gc,gi,gstart,on_old,fixed_old⟩ := ih
      let H (t : Time) := (G t).trans (L i t)
      have val (t : Time) (x : Space) : H t x=L i t (G t x) := rfl
      refine ⟨H,(forward i).comp (continuous_fst.prodMk gc),
        gi.comp (continuous_fst.prodMk (backward i)),?_,?_,?_⟩
      · intro x; rw [val,gstart,start]
      · intro j hj t x hx
        rcases Finset.mem_insert.mp hj with rfl|old
        · rw [val,fixed_old t x]
          intro k hk
          have different : j≠k := by
            intro eq
            apply fresh
            rw [eq]
            exact hk
          apply supported k t x
          intro inside
          exact disjoint_left.mp (apart different) hx inside
        · have different : i≠j := by
            intro eq
            apply fresh
            rw [eq]
            exact old
          rw [val,on_old j old t x hx]
          apply supported i t (L j t x)
          intro inside
          exact disjoint_left.mp (apart different) inside (preserve j t hx)
      · intro t x fixed
        rw [val,fixed_old t x (fun j hj => fixed j (Finset.mem_insert_of_mem hj)),
          fixed i (Finset.mem_insert_self _ _)]
  obtain ⟨H,hc,hi,start,moves,fixed⟩ := build Finset.univ
  exact ⟨H,hc,hi,start,fun i => moves i (Finset.mem_univ i),
    fun t x all => fixed t x (fun i _ => all i)⟩

theorem finite_relative_cylinder_motion {ι : Type*} [Fintype ι]
    (chart : ι → HeightSpace ≃ₜ Space) (lo hi : ι → ℝ)
    (gap : ∀ i, lo i<hi i)
    (apart : Pairwise (fun i j => Disjoint (closedCylinder (chart i) (lo i) (hi i))
      (closedCylinder (chart j) (lo j) (hi j))))
    (p q P Q : ι → C(Time,ℂ))
    (inside : ∀ i u, ‖p i u‖≤1 ∧ ‖q i u‖≤1)
    (relative : ∀ i, Tangle.Relative (p i) (q i) (P i) (Q i) {0,1})
    (exterior : Set Space)
    (outside : ∀ x∈exterior, ∀ i, x∉openCylinder (chart i) (lo i) (hi i)) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧
      (∀ t x, x∈exterior → H t x=x) ∧
      (∀ i u, H 1 (strand (chart i) (lo i) (hi i) (p i) u)=
          strand (chart i) (lo i) (hi i) (P i) u ∧
        H 1 (strand (chart i) (lo i) (hi i) (q i) u)=
          strand (chart i) (lo i) (hi i) (Q i) u) ∧
      H 1 '' (exterior ∪ ⋃ i, (range (strand (chart i) (lo i) (hi i) (p i)) ∪
        range (strand (chart i) (lo i) (hi i) (q i)))) =
        exterior ∪ ⋃ i, (range (strand (chart i) (lo i) (hi i) (P i)) ∪
          range (strand (chart i) (lo i) (hi i) (Q i))) := by
  classical
  choose L forward backward start fixed move using
    fun i => relative_spatial_motion (chart i) (gap i) (p i) (q i) (P i) (Q i) (relative i)
  have support (i : ι) (t : Time) (x : Space)
      (hx : x∉closedCylinder (chart i) (lo i) (hi i)) : L i t x=x := by
    apply fixed i t x
    intro open_mem
    obtain ⟨y,hy,rfl⟩ := open_mem
    exact hx ⟨y,⟨Ioo_subset_Icc_self hy.1,ball_subset_closedBall hy.2⟩,rfl⟩
  obtain ⟨H,hc,hInv,startH,on_region,on_fixed⟩ :=
    finite_disjoint_motions (fun i => closedCylinder (chart i) (lo i) (hi i))
      apart L forward backward start support
  have fixes (t : Time) (x : Space) (hx : x∈exterior) : H t x=x :=
    on_fixed t x (fun i => fixed i t x (outside x hx i))
  have maps (i : ι) (u : Time) :
      H 1 (strand (chart i) (lo i) (hi i) (p i) u)=strand (chart i) (lo i) (hi i) (P i) u ∧
      H 1 (strand (chart i) (lo i) (hi i) (q i) u)=strand (chart i) (lo i) (hi i) (Q i) u := by
    rw [on_region i 1 _ (strand_mem_closedCylinder _ (gap i) _ u (inside i u).1),
      on_region i 1 _ (strand_mem_closedCylinder _ (gap i) _ u (inside i u).2)]
    exact move i u
  refine ⟨H,hc,hInv,startH,fixes,maps,?_⟩
  have ext_image : H 1 '' exterior=exterior :=
    (image_congr (fun x hx => fixes 1 x hx)).trans (image_id exterior)
  rw [image_union,ext_image,image_iUnion]
  congr 1
  apply iUnion_congr
  intro i
  rw [image_union,←range_comp,←range_comp]
  congr 1
  · apply congrArg range; funext u; exact (maps i u).1
  · apply congrArg range; funext u; exact (maps i u).2

end
end Trefoil.Nondevelopable.CylinderGluing
