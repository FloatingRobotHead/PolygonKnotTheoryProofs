import RegularArcDisk
import SmoothLeafComparison
import TerminalTreePruning
namespace KnotRemanence.MarkedPlane
open Set Filter Topology Metric Bornology CompactChartMotion
open scoped ContDiff
noncomputable section

def RoundNear (K U : Set P) : Prop :=
  ∃ F : P ≃ₜ P, K ⊆ F ⁻¹' interior (roundDisk (1,0) 1) ∧ F ⁻¹' roundDisk (1,0) 1 ⊆ U

theorem roundNear_point {U : Set P} (uo : IsOpen U) {p : P} (inU : p∈U) : RoundNear {p} U := by
  obtain ⟨r,rp,inc⟩ := Metric.mem_nhds_iff.mp (uo.mem_nhds inU)
  let K := closedBall p (r/2)
  have hp : p∈interior K := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds p (half_pos rp))
  have tar : (interior (roundDisk (1,0) 1)).Nonempty :=
    ⟨(1,0),mem_interior_iff_mem_nhds.mpr (roundDisk_nhds _ (by norm_num))⟩
  obtain ⟨F,op,cl,_⟩ := exists_homeomorph_image_eq (convex_closedBall p (r/2)) ⟨p,hp⟩
    (NormedSpace.isVonNBounded_of_isBounded ℝ (isBounded_closedBall (x:=p) (r:=r/2)))
    (roundDisk_convex (1,0) 1) tar (NormedSpace.isVonNBounded_of_isBounded ℝ (roundDisk_compact (1,0) 1).isBounded)
  refine ⟨F,fun x eq => ?_,?_⟩
  · have e : x=p := eq
    subst x
    change F p∈interior (roundDisk (1,0) 1);rw [←op];exact mem_image_of_mem _ hp
  · rw [←(roundDisk_compact (1,0) 1).isClosed.closure_eq,←cl,F.injective.preimage_image,isClosed_closedBall.closure_eq]
    exact (closedBall_subset_ball (by linarith : r/2<r)).trans inc

theorem roundNear_attach {K U : Set P} (kc : IsClosed K) (uo : IsOpen U) (old : RoundNear K U)
    (f : ℝ→P) (smooth : ContDiff ℝ ∞ f) {a b : ℝ} (ab : a<b)
    (reg : ∀ t∈Icc a b, deriv f t≠0) (inj : InjOn f (Icc a b)) (root : f a∈K)
    (inU : ∀ t∈Icc a b, f t∈U) (clear : ∀ t∈Ioc a b, f t∉K) :
    RoundNear (K ∪ f '' Icc a b) U := by
  obtain ⟨F,old,contain⟩ := old
  let V := F ⁻¹' interior (roundDisk (1,0) 1)
  have vo : IsOpen V := isOpen_interior.preimage F.continuous
  have mem : f ⁻¹' V ∈ 𝓝 a := (vo.preimage smooth.continuous).mem_nhds (old root)
  obtain ⟨r,rp,neighborhood⟩ := Metric.mem_nhds_iff.mp mem
  let c := min b (a+r/2)
  have ac : a<c := lt_min ab (by linarith)
  have cb : c≤b := min_le_left ..
  have near (x) (h : x∈Icc a c) : f x∈V := by
    apply neighborhood
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h.1)]
    linarith [h.2,min_le_right b (a+r/2)]
  let l := (a+c)/2
  have al : a<l := by dsimp [l]; linarith
  have lc : l<c := by dsimp [l]; linarith
  have lb := lc.trans_le cb
  let α := (c-l)/(b-l)
  have ap : 0<α := div_pos (sub_pos.mpr lc) (sub_pos.mpr lb)
  have small : α≤1 := (div_le_one (sub_pos.mpr lb)).mpr (by linarith)
  obtain ⟨C,src,axis,_,_⟩ := chart_of_arc f smooth ab reg inj
  have allowed : C '' (Icc l b ×ˢ ({0}:Set ℝ)) ⊆ U \ K := by
    rintro _ ⟨⟨x,y⟩,⟨h,hy⟩,rfl⟩
    obtain rfl : y=0 := hy
    rw [axis]
    exact ⟨inU x ⟨al.le.trans h.1,h.2⟩,clear x ⟨al.trans_le h.1,h.2⟩⟩
  obtain ⟨H,supp,act,_⟩ := shrink_in_chart C al lb ap small src (uo.sdiff kc) allowed
  have inside (x) (hx : x∈Icc a b) : leafClock l α x ∈ Icc a c := by
    unfold leafClock
    split_ifs with h
    · exact ⟨hx.1,h.trans lc.le⟩
    · have eq : α*(b-l)=c-l := div_mul_cancel₀ _ (sub_ne_zero.mpr lb.ne')
      constructor
      · linarith [mul_nonneg ap.le (sub_nonneg.mpr (le_of_not_ge h))]
      · linarith [mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 l) ap.le]
  refine ⟨(H.homeomorph 1).trans F,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · change H.homeomorph 1 x ∈ V
      rw [supp 1 x (fun h => h.2 hx)]
      exact old hx
    · change H.homeomorph 1 (f t) ∈ V
      rw [←axis t,act t ht,axis];exact near _ (inside _ ht)
  · intro x hx
    by_contra no
    have eq := supp 1 x (fun h => no h.1)
    exact no (contain (by simpa only [mem_preimage,Homeomorph.trans_apply,eq] using hx))

end
end KnotRemanence.MarkedPlane

namespace KnotRemanence.Oriented.PullValue.Drawing
open Set Filter Topology GPVPositionedWord MarkedPlane
noncomputable section
variable {W : GPVPositionedWord} {sg : ℕ→Bool}

/-- Every open neighborhood of a terminal drawing's ENTIRE incoming tree
contains an ambiently roundable closed disk with that tree in its interior. -/
theorem terminal_tree_disk (D : Drawing W sg) (ow : W.Ordered) (term : W.Terminal) (inter : ∀ q, 0<D.shadow.visit q)
    {U : Set ProjectionPlane} (uo : IsOpen U) (allU : D.forest Finset.univ ⊆ U) :
    RoundNear (D.forest Finset.univ) U := by
  classical
  let first := fun j : W.chordLabels => chordVisit D j false
  have inj : Function.Injective first := by
    intro i j eq
    have h := D.shadow.distinct eq
    exact Subtype.ext (congrArg (fun z : W.ActiveLabel => z.val) (D.labels.injective (congrArg Prod.fst h)))
  have step (s : Finset W.chordLabels) :
      (∀ i∈s, ∀ j, first j<first i → j∈s) → RoundNear (D.forest s) U := by
    induction s using Finset.induction_on_max_value first with
    | empty =>
      intro _
      have h : D.shadow.curve 0 ∈ D.forest Finset.univ := Or.inl rfl
      simpa [forest] using roundNear_point uo (allU h)
    | insert k s nk m ih =>
      intro lower
      have earlier (j) (h : j∈s) : first j < first k := lt_of_le_of_ne (m _ h) (fun e => nk (inj e ▸ h))
      have prior (j) (h : first j<first k) : j∈s := by
        have mem := lower _ (Finset.mem_insert_self ..) j h
        exact Finset.mem_of_mem_insert_of_ne mem (fun eq => h.ne (congrArg first eq))
      have lower' (i) (hi : i∈s) (j) (lt : first j<first i) : j∈s := prior j (lt.trans (earlier i hi))
      have roots := D.leaf_root_in_forest ow inter s (k:=k) prior
      have inside (x) (hx : x∈D.incoming k) : D.shadow.curve x∈U :=
        allU (Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_univ _,x,hx,rfl⟩⟩))
      rw [D.forest_insert]
      exact roundNear_attach (D.forest_compact s).isClosed uo (ih lower') D.shadow.curve D.shadow.smooth
        (D.prev_lt (inter _)) (fun x _ => D.shadow.regular x) (D.incoming_embeds ow term k) roots inside
        (fun _ hx => D.leaf_clear_forest ow term s earlier hx)
  exact step _ (fun _ _ _ _ => Finset.mem_univ _)

#print axioms terminal_tree_disk
end
end KnotRemanence.Oriented.PullValue.Drawing
