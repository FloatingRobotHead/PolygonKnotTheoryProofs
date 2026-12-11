import TrexagonCompat
import Trefoil.SmallCornerBend
import Trefoil.MovingFocusFourAttachments
import PhysicalSpectatorTransfer

namespace Trefoil.Tangle
open Set Metric Filter OneHole OneHole.Extraction
open scoped Topology
noncomputable section
open private sector_subset from RestoreSectorLimits

private theorem opposite_regions (X A B P Q velocity : Space) {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cut : X=edge P Q v) (ret : X=edge A B w) (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {a b : ℝ} (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    Disjoint (sector X A P) (segment ℝ B Q) ∧
    Disjoint (sector X B Q) (cornerWithFeet X A P a b) := by
  let V : Fin 3 → Space := ![velocity,Q-P,B-A]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=V := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N := basis.coord 1+basis.coord 2
  have val (i : Fin 3) : N (V i)=(if i=1 then 1 else 0)+(if i=2 then 1 else 0) := by
    rw [←bv]; simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have pq : N Q-N P=1 := by simpa [V,map_sub] using! val 1
  have ab : N B-N A=1 := by simpa [V,map_sub] using! val 2
  have onEdge (S T : Space) (z : ℝ) : N (edge S T z)=N S+z*(N T-N S) := by
    simp [edge,map_add,map_smul]; ring
  have ap := (congrArg N ret).trans (onEdge ..)
  have pp := (congrArg N cut).trans (onEdge ..)
  rw [ab,mul_one] at ap
  rw [pq,mul_one] at pp
  have aN : N A<N X := by linarith [hw.1]
  have bN : N X<N B := by linarith [hw.2]
  have pN : N P<N X := by linarith [hv.1]
  have qN : N X<N Q := by linarith [hv.2]
  have low : Convex ℝ (N ⁻¹' Iic (N X)) := (convex_Iic (N X)).linear_preimage N
  have high : Convex ℝ (N ⁻¹' Ici (N X)) := (convex_Ici (N X)).linear_preimage N
  have lower : Convex ℝ (N ⁻¹' Iio (N X)) := (convex_Iio (N X)).linear_preimage N
  have upper : Convex ℝ (N ⁻¹' Ioi (N X)) := (convex_Ioi (N X)).linear_preimage N
  have sect {S T : Space} {U : Set Space} (cv : Convex ℝ U)
      (xx : X∈U) (ss : S∈U) (tt : T∈U) : sector X S T⊆U := by
    exact sector_subset cv xx ss tt
  have left := sect low (S:=A) (T:=P) (le_refl (N X)) aN.le pN.le
  have right := sect high (S:=B) (T:=Q) (le_refl (N X)) bN.le qN.le
  have foot {S : Space} (neg : N S<N X) {k : ℝ} (kp : 0<k) : N (edge X S k)<N X := by
    rw [onEdge]; linarith only [mul_neg_of_pos_of_neg kp (sub_neg.mpr neg)]
  have inside : cornerWithFeet X A P a b⊆N ⁻¹' Iio (N X) :=
    union_subset (union_subset (lower.segment_subset aN (foot aN ha.1))
      (lower.segment_subset pN (foot pN hb.1))) (lower.segment_subset (foot aN ha.1) (foot pN hb.1))
  exact ⟨disjoint_left.mpr (fun y h g => (not_lt_of_ge (show N y≤N X from left h)) (upper.segment_subset bN qN g)),
    disjoint_left.mpr (fun y h g => (not_lt_of_ge (show N X≤N y from right h)) (inside g))⟩

theorem small_paired_corner_bend (X A B P Q velocity : Space) {v w a b c d η : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cut : X=edge P Q v) (ret : X=edge A B w) (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (hc : c∈Ioo (0:ℝ) 1)
    (hd : d∈Ioo (0:ℝ) 1) (positive : 0<η) {R : Set Space} (closed : IsClosed R)
    (left : ∀ y∈sector X A P, y≠A → y≠P → y∉R)
    (right : ∀ y∈sector X B Q, y≠B → y≠Q → y∉R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time×Space => H z.1 z.2) ∧
      Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧ (∀ y,H 0 y=y) ∧
      (∀ t y,y∈R → H t y=y) ∧
      H 1 '' segment ℝ A P=cornerWithFeet X A P a b ∧
      H 1 '' segment ℝ B Q=cornerWithFeet X B Q c d ∧
      ∀ t y, dist (H t y) y≤dist P Q+η := by
  obtain ⟨di,dj⟩ := corner_directions_independent A B P Q X velocity hw hv ret cut ind
  obtain ⟨l,r⟩ := opposite_regions X A B P Q velocity hv hw cut ret ind ha hb
  have comp (U W : Space) : IsCompact (segment ℝ U W) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have cs : IsCompact (cornerWithFeet X A P a b) :=
    ((comp ..).union (comp ..)).union (comp ..)
  obtain ⟨F,cf,ci,fz,ff,fm,fs⟩ := small_corner_bend X A P velocity di ha hb (half_pos positive)
    (closed.union (comp B Q).isClosed) (fun y hy n m hit => hit.elim (left y hy n m) (disjoint_left.mp l hy))
  obtain ⟨G,cg,cj,gz,gf,gm,gs⟩ := small_corner_bend X B Q velocity dj hc hd (half_pos positive)
    (closed.union cs.isClosed) (fun y hy n m hit => hit.elim (right y hy n m) (disjoint_left.mp r hy))
  let H (t : Time) := (F t).trans (G t)
  refine ⟨H,cg.comp (continuous_fst.prodMk cf),ci.comp (continuous_fst.prodMk cj),
    fun y => (congrArg (G 0) (fz y)).trans (gz y),
    fun t y hy => (congrArg (G t) (ff t y (Or.inl hy))).trans (gf t y (Or.inl hy)),?_,?_,?_⟩
  · change (fun x => G 1 (F 1 x)) '' _=_
    rw [←image_image (g:=G 1) (f:=F 1),fm]
    simpa only [image_id] using! (image_congr (g:=id) (fun y hy => gf 1 y (Or.inr hy)))
  · change (fun x => G 1 (F 1 x)) '' _=_
    rw [←image_image (g:=G 1) (f:=F 1),show F 1 '' segment ℝ B Q=segment ℝ B Q from
      by simpa only [image_id] using! (image_congr (g:=id) (fun y hy => ff 1 y (Or.inr hy))),gm]
  · intro t y
    have e₁ : X-P=v • (Q-P) := by rw [cut]; unfold edge; module
    have e₂ : Q-X=(1-v) • (Q-P) := by rw [cut]; unfold edge; module
    have len : dist P X+dist Q X=dist P Q := by
      rw [dist_comm P X,dist_comm P Q,dist_eq_norm,dist_eq_norm,dist_eq_norm,e₁,e₂,
        norm_smul,norm_smul,Real.norm_of_nonneg hv.1.le,Real.norm_of_nonneg (sub_nonneg.mpr hv.2.le)]
      ring
    exact (dist_triangle (G t (F t y)) (F t y) y).trans (by linarith only [gs t (F t y),fs t y,len])

namespace MarkedCrossingChart
open private sector_cases corner_sets from Trefoil.MovingFocusFourAttachments

theorem physical_split_including_buffers {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V) {m : ℝ}
    (width : dist (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)<m)
    (outside : Disjoint C.attachmentSectors
      ((E.D.editedSource '' Icc E.a (E.D.cut C.i).1 \ U) ∪
       (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b \ V)))
    (split : SphereSeparated (C.centralPrivateTrace true ∪ cthickening m V)
      (C.centralPrivateTrace false ∪ cthickening m U)) :
    SphereSeparated (C.componentTrace E.b true ∪ V) (C.componentTrace E.b false ∪ U) := by
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let X := edge P Q C.v
  let S := E.D.editedSource '' Icc E.a (E.D.cut C.i).1
  let T := E.D.editedSource '' Icc (E.D.cut C.i).2 E.b
  let R := (S \ U) ∪ (T \ V)
  have cS : IsClosed S := (isCompact_Icc.image E.D.editedSource_continuous).isClosed
  have cT : IsClosed T := (isCompact_Icc.image E.D.editedSource_continuous).isClosed
  have cR : IsClosed R := (cS.inter ou.isClosed_compl).union (cT.inter ov.isClosed_compl)
  have except (D G : Space) (part : ∀ l h : ℝ, h<1 → stripWithSide X D G l h ⊆ C.attachmentSectors)
      (y) (hy : y∈sector X D G) (n : y≠D) (k : y≠G) : y∉R := by
    rcases sector_cases hy with e|e|⟨l,h,lt,hit⟩
    · exact (n e).elim
    · exact (k e).elim
    · exact disjoint_left.mp outside (part l h lt hit)
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have inLR : E.b∈Icc E.L E.R := ⟨E.times.2.1.le.trans E.times.2.2.1.le,
    E.times.2.2.2.1.le.trans E.times.2.2.2.2.1.le⟩
  have ind := E.D.transverse C.i C.site E.b ⟨inLR,C.v,hv,C.w,hw,C.crossing⟩
  obtain ⟨ha,hb,hc,hd⟩ := C.central_ray_fractions
  obtain ⟨H,_,_,_,fix,l,r,bound⟩ := small_paired_corner_bend X A B P Q _ hv hw rfl
    C.crossing ind ha hb hc hd (sub_pos.mpr width) cR
    (except A P (fun g h lt y hy => mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,Or.inl hy⟩⟩⟩))
    (except B Q (fun g h lt y hy => mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,Or.inr hy⟩⟩⟩))
  have pull (y : Space) : dist ((H 1).symm y) y ≤ m := by
    have bd := bound 1 ((H 1).symm y)
    rw [Homeomorph.apply_symm_apply,dist_comm] at bd
    exact bd.trans_eq (by change dist P Q+(m-dist P Q)=m; ring)
  obtain ⟨J,ρ,pos,late,early⟩ := split
  refine ⟨(H 1).symm.trans J,ρ,pos,?_,?_⟩
  · intro y hy
    apply late
    change (H 1).symm y∈C.centralPrivateTrace true ∪ cthickening m V
    rcases hy with hy|buffer
    case inr => exact Or.inr (mem_cthickening_of_dist_le _ y m V buffer (pull y))
    rw [C.central_componentTrace_late caps,←corner_sets _ _ _ hc hd] at hy
    rcases hy with source|side
    · by_cases inside : y∈V
      · exact Or.inr (mem_cthickening_of_dist_le _ y m V inside (pull y))
      · left; left
        rwa [show (H 1).symm y=y from (H 1).symm_apply_eq.mpr (fix 1 y (Or.inr ⟨source,inside⟩)).symm]
    · rw [←r] at side
      obtain ⟨x,hx,rfl⟩ := side
      rw [Homeomorph.symm_apply_apply]
      exact Or.inl (Or.inr (by simpa only [segment_eq_image] using! hx))
  · intro y hy
    apply early
    change (H 1).symm y∈C.centralPrivateTrace false ∪ cthickening m U
    rcases hy with hy|buffer
    case inr => exact Or.inr (mem_cthickening_of_dist_le _ y m U buffer (pull y))
    rw [C.central_componentTrace_early caps,←corner_sets _ _ _ ha hb] at hy
    rcases hy with source|side
    · by_cases inside : y∈U
      · exact Or.inr (mem_cthickening_of_dist_le _ y m U inside (pull y))
      · left; left
        rwa [show (H 1).symm y=y from (H 1).symm_apply_eq.mpr (fix 1 y (Or.inl ⟨source,inside⟩)).symm]
    · rw [←l] at side
      obtain ⟨x,hx,rfl⟩ := side
      rw [Homeomorph.symm_apply_apply]
      exact Or.inl (Or.inr (by simpa only [segment_eq_image] using! hx))

theorem physical_split_with_buffered_edits {K : AnalyticKnot} {E : Event K}
    (C : MarkedCrossingChart E.toCrossingWindow)
    (caps : ∀ (e : Bool) (u : Time), C.endCap E.b (face e) u =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (u:ℝ))
    {U V : Set Space} (ou : IsOpen U) (ov : IsOpen V) {m : ℝ}
    (width : dist (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)<m)
    (outside : Disjoint C.attachmentSectors
      ((E.D.editedSource '' Icc E.a (E.D.cut C.i).1 \ U) ∪
       (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b \ V)))
    (split : SphereSeparated (C.centralPrivateTrace true ∪ cthickening m V)
      (C.centralPrivateTrace false ∪ cthickening m U)) :
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) := by
  obtain ⟨W,r,rp,late,early⟩ := C.physical_split_including_buffers caps ou ov width outside split
  exact ⟨W,r,rp,fun _ hx => late (.inl hx),fun _ hx => early (.inl hx)⟩

end MarkedCrossingChart

end
end Trefoil.Tangle
