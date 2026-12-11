import TrexagonCompat
import Trefoil.RelativeGraphBend
import Trefoil.AsymmetricSmoothing
import RestoreSingleContact

namespace Trefoil.Tangle
open Set
noncomputable section

private noncomputable def graphCoordinates : (Fin 3 → ℝ) ≃ₜ (ℝ × ℝ × ℝ) where
  toFun p := (p 2-p 1,p 0,p 1+p 2)
  invFun q := ![q.2.1,(q.2.2-q.1)/2,(q.2.2+q.1)/2]
  left_inv p := by ext i; fin_cases i <;> simp <;> ring
  right_inv q := by rcases q with ⟨x,z,y⟩; simp; constructor <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

private theorem corner_frame (X A B velocity : Space)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X]) :
    ∃ F : Space ≃ₜ (ℝ × ℝ × ℝ), ∀ h x, F (cornerArc X A B h x)=(x,0,max |x| h) := by
  let v : Fin 3 → Space := ![velocity,A-X,B-X]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space) = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L : Space ≃L[ℝ] (Fin 3 → ℝ) := basis.equivFunL
  have coord (i j : Fin 3) : L (v i) j = if i=j then 1 else 0 := by
    rw [←bv]; change basis.repr (basis i) j = _; simp [Finsupp.single_apply]
  refine ⟨((Homeomorph.subRight X).trans L.toHomeomorph).trans graphCoordinates,?_⟩
  intro h x
  have linear : cornerArc X A B h x-X = ((max |x| h-x)/2) • v 1+((max |x| h+x)/2) • v 2 := by
    change X+_+_-X=_; abel
  change graphCoordinates (L (cornerArc X A B h x-X))=_
  rw [linear,map_add,map_smul,map_smul]
  simp [graphCoordinates,coord,Pi.smul_apply,Pi.add_apply,show (1:Fin 3)≠2 by decide,
    show (2:Fin 3)≠1 by decide,show (2:Fin 3)≠0 by decide] <;> constructor <;> ring

theorem terminal_corner_motion (X A B velocity : Space)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X])
    (profile : ℝ → ℝ) (cont : Continuous profile) (upper : ∀ x, profile x ≤ 1)
    {R : Set Space} (closed : IsClosed R)
    (safe : ∀ x, |x| < 1 → ∀ k ∈ Icc (max |x| (profile x)) 1, cornerArc X A B k x ∉ R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ y, H 0 y=y) ∧
      (∀ t y, y∈R → H t y=y) ∧ ∀ x, H 1 (cornerArc X A B 1 x)=cornerArc X A B (profile x) x := by
  obtain ⟨F,coord⟩ := corner_frame X A B velocity ind
  let lo (x : ℝ) := max |x| (profile x)
  let hi (x : ℝ) := max |x| 1
  have ord (x : ℝ) := max_le_max_left |x| (upper x)
  have avoid (x : ℝ) (h : lo x < hi x) (k) (hk : k ∈ Icc (lo x) (hi x)) : (x,0,k) ∉ F '' R := by
    have small : |x| < 1 := by
      apply lt_of_not_ge; intro out
      exact (not_le_of_gt h) (by simpa [hi,max_eq_left out,lo] using! (le_max_left |x| (profile x)))
    have c := coord k x
    rw [max_eq_right ((le_max_left ..).trans hk.1)] at c
    rintro ⟨y,hy,eq⟩
    exact safe x small k ⟨hk.1,(max_eq_right small.le : hi x=1) ▸ hk.2⟩
      (F.injective (eq.trans c.symm) ▸ hy)
  obtain ⟨M,cf,ci,z,fix,move⟩ := relative_graph_bend lo hi (continuous_abs.max cont)
    (continuous_abs.max continuous_const) ord (F '' R) ((F.isClosed_image).mpr closed) avoid
  let H (t : Time) := (F.trans (M t)).trans F.symm
  refine ⟨H,F.symm.continuous.comp (cf.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))),
    F.symm.continuous.comp (ci.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))),?_,?_,?_⟩
  · intro y; change F.symm (M 0 (F y))=y; rw [z,F.symm_apply_apply]
  · intro t y hy; change F.symm (M t (F y))=y; rw [fix _ _ (mem_image_of_mem F hy),F.symm_apply_apply]
  · intro x
    apply F.symm_apply_eq.mpr
    change M 1 (F (cornerArc X A B 1 x))=F (cornerArc X A B (profile x) x)
    rw [coord,coord]; exact move x

private theorem terminal_bridge_avoids {X A B : Space} {R : Set Space}
    (clear : ∀ l h : ℝ, h<1 → Disjoint (OneHole.Extraction.stripWithSide X A B l h) R)
    {x k : ℝ} (small : |x|<1) (above : |x| ≤ k) (bound : k ≤ 1) : cornerArc X A B k x ∉ R := by
  have hx := abs_lt.mp small
  have xi : x ∈ Icc (-1:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  rcases bound.lt_or_eq with h|rfl
  · exact Set.disjoint_left.mp (clear k k h) (Or.inl ⟨(k,x),⟨⟨⟨le_rfl,le_rfl⟩,xi⟩,above⟩,rfl⟩)
  · exact Set.disjoint_left.mp (clear 0 0 zero_lt_one) (Or.inr
      ⟨(1+x)/2,⟨by linarith [hx.1],by linarith [hx.2]⟩,(corner_straight X A B xi).symm⟩)

theorem labelled_terminal_bridge_motion (X A B P Q velocity : Space) {v w : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1) (cut : X=edge P Q v) (ret : X=edge A B w)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    (left right : ℝ → ℝ) (cl : Continuous left) (cr : Continuous right)
    (hl : ∀ x, left x ∈ Ioc (0:ℝ) 1) (hr : ∀ x, right x ∈ Ioc (0:ℝ) 1)
    {R : Set Space} (closed : IsClosed R)
    (clear : ∀ l h : ℝ, h<1 → Disjoint
      (OneHole.Extraction.stripWithSide X A P l h ∪ OneHole.Extraction.stripWithSide X B Q l h) R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ y, H 0 y=y) ∧
      (∀ t y, y∈R → H t y=y) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, H 1 (cornerArc X A P 1 x) = cornerArc X A P (left x) x) ∧
      (∀ x ∈ Icc (-1:ℝ) 1, H 1 (cornerArc X B Q 1 x) = cornerArc X B Q (right x) x) := by
  let L (x : ℝ) := cornerArc X A P (left x) x
  let U (x : ℝ) := cornerArc X B Q 1 x
  have cL : Continuous L := by dsimp [L,cornerArc]; fun_prop
  have cU : Continuous U := by dsimp [U,cornerArc]; fun_prop
  obtain ⟨d,e⟩ := corner_directions_independent A B P Q X velocity hw hv ret cut ind
  have dis (j k : ℝ) (jp : 0<j) (kp : 0<k) :=
    (oriented_connectors_at_heights A B P Q X velocity hv hw cut ret ind j jp k kp).2.2
  have safe (side : Bool) (l h : ℝ) (lt : h<1) : Disjoint
      (if side then OneHole.Extraction.stripWithSide X B Q l h else OneHole.Extraction.stripWithSide X A P l h) R := by
    cases side
    · exact (clear l h lt).mono_left subset_union_left
    · exact (clear l h lt).mono_left subset_union_right
  obtain ⟨F,cf,ci,fz,ff,fm⟩ := terminal_corner_motion X A P _ d left cl (fun x => (hl x).2)
    (closed.union (isCompact_Icc.image cU).isClosed) (by
      intro x small k hk hit
      rcases hit with obs|⟨y,_,eq⟩
      · exact terminal_bridge_avoids (safe false) small ((le_max_left ..).trans hk.1) hk.2 obs
      · exact Set.disjoint_left.mp (dis k 1 ((hl x).1.trans_le ((le_max_right ..).trans hk.1)) zero_lt_one)
          ⟨x,rfl⟩ ⟨y,eq⟩)
  obtain ⟨G,cg,cj,gz,gf,gm⟩ := terminal_corner_motion X B Q _ e right cr (fun x => (hr x).2)
    (closed.union (isCompact_Icc.image cL).isClosed) (by
      intro x small k hk hit
      rcases hit with obs|⟨y,_,eq⟩
      · exact terminal_bridge_avoids (safe true) small ((le_max_left ..).trans hk.1) hk.2 obs
      · exact Set.disjoint_left.mp (dis (left y) k (hl y).1 ((hr x).1.trans_le ((le_max_right ..).trans hk.1)))
          ⟨y,eq⟩ ⟨x,rfl⟩)
  exact ⟨fun t => (F t).trans (G t),cg.comp (continuous_fst.prodMk cf),ci.comp (continuous_fst.prodMk cj),
    fun x => (congrArg _ (fz x)).trans (gz x),
    fun t y hy => (congrArg _ (ff t y (Or.inl hy))).trans (gf t y (Or.inl hy)),
    fun x hx => (congrArg _ (fm x)).trans (gf 1 _ (Or.inr ⟨x,hx,rfl⟩)),
    fun x hx => (congrArg _ (ff 1 _ (Or.inr ⟨x,hx,rfl⟩))).trans (gm x)⟩

end
end Trefoil.Tangle
