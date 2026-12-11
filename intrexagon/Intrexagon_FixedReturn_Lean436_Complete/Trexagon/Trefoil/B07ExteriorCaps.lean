import TrexagonCompat
import Trefoil.B07AnnulusExterior
import Mathlib.Analysis.Normed.Module.Connected

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

noncomputable def tubeWall (P : TubeChart) := tubeClosed P \ tubeInterior P
noncomputable def sideLoop (P : TubeChart) (y : ℝ) (w : Angle) := P ((2,y),w)

private noncomputable def collarEdge (c : ℝ × RoundDisk → Space) (q : ℝ × Angle) :=
  c (q.1,boundaryPoint q.2)

structure NeatExteriorDisk (P : TubeChart) where
  product : ℝ × RoundDisk → Space
  emb : IsEmbedding product
  rim : range (fun w : Angle => product (0,boundaryPoint w))=range (track P 2)
  proper : ∀ u (z : RoundDisk), ‖z.val‖<1 → product (u,z)∉tubeClosed P
  boundaryNeighborhood : ∃ V : Set Space, IsOpen V ∧ range (track P 2) ⊆ V ∧
    V ∩ tubeWall P ⊆ range (fun q : ℝ × Angle => product (q.1,boundaryPoint q.2))

noncomputable def NeatDehnLemma : Prop := ∀ P : TubeChart, IsOpenEmbedding P → ExteriorFilling P →
  Nonempty (NeatExteriorDisk P)

noncomputable def capLevel (k : ℝ) (e : Bool) : ℝ := if e then k else 0

structure ExteriorCapPair (P : TubeChart) where
  width : ℝ
  positive : 0<width
  small : width<1
  map : Bool → RoundDisk → Space
  emb : ∀ e, IsEmbedding (map e)
  separate : Disjoint (range (map false)) (range (map true))
  boundary : ∀ e w, map e (boundaryPoint w)=sideLoop P (capLevel width e) w
  exterior : ∀ e z, map e z∉tubeInterior P

private theorem cone_edge (v : Angle → ℝ × Angle) (cv : Continuous v) (iv : Function.Injective v)
    (a : ℝ) : ∃ f : RoundDisk → ℝ × RoundDisk, IsEmbedding f ∧
    ∀ p : Cylinder, f (diskRay p)=((1-p.1.val)*a+p.1.val*(v p.2).1,diskRay (p.1,(v p.2).2)) := by
  let F (p : Cylinder) := ((1-p.1.val)*a+p.1.val*(v p.2).1,diskRay (p.1,(v p.2).2))
  have cf : Continuous F := by
    apply Continuous.prodMk
    · try dsimp
      fun_prop
    · exact diskRay_cont.comp (continuous_fst.prodMk (continuous_snd.comp (cv.comp continuous_snd)))
  apply paste_embedding diskRay diskRay_cont diskRay_onto F cf
  rintro ⟨r,w⟩ ⟨s,b⟩
  constructor
  · intro eq
    obtain ⟨rs,z|h⟩ := (diskRay_fiber _ _).mp eq
    · change r=s at rs; change r=0 at z; subst s; subst r
      apply Prod.ext
      · simp [F]
      · exact (diskRay_fiber _ _).mpr ⟨rfl,.inl rfl⟩
    · change r=s at rs; change w=b at h; subst s; subst b; rfl
  · intro eq
    have rhs : diskRay (r,(v w).2)=diskRay (s,(v b).2) := congrArg Prod.snd eq
    obtain ⟨rs,other⟩ := (diskRay_fiber _ _).mp rhs
    change r=s at rs; subst s
    rw [diskRay_fiber]; refine ⟨rfl,?_⟩
    by_cases zero : r=0
    · exact .inl zero
    · have nz : r.val≠0 := fun h => zero (Subtype.ext h)
      have hx : (1-r.val)*a+r.val*(v w).1=(1-r.val)*a+r.val*(v b).1 := congrArg Prod.fst eq
      have hs : (v w).1=(v b).1 := mul_left_cancel₀ nz (add_left_cancel hx)
      exact .inr (iv (Prod.ext hs (other.resolve_left zero)))

private theorem edge_embedding {c : ℝ × RoundDisk → Space} (ec : IsEmbedding c) : IsEmbedding (collarEdge c) := by
  have cb : Continuous boundaryPoint := continuous_subtype_val.subtype_mk _
  have eb := (cb.isClosedEmbedding (fun _ _ eq => Subtype.ext (congrArg (fun d : RoundDisk => d.val) eq))).isEmbedding
  exact ec.comp (IsEmbedding.id.prodMap eb)

private theorem one_side (v : Angle → ℝ) (cv : Continuous v) (nv : ∀ w,v w≠0) :
    (∀ w,v w<0) ∨ ∀ w,0<v w := by
  classical
  have dim : 1<Module.rank ℝ ℂ := Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  letI : ConnectedSpace Angle := isConnected_iff_connectedSpace.mp (isConnected_sphere dim 0 zero_le_one)
  by_cases all : ∀ w,0<v w
  · exact .inr all
  · push_neg at all
    obtain ⟨w,hw⟩ := all
    left; intro b
    apply lt_of_not_ge
    intro hb
    obtain ⟨x,_,eq⟩ := isPreconnected_univ.intermediate_value (mem_univ w) (mem_univ b) cv.continuousOn
      (show 0∈Icc (v w) (v b) from ⟨hw,hb⟩)
    exact nv x eq

theorem caps_of_neat_disk (P : TubeChart) (ep : IsOpenEmbedding P) (D : NeatExteriorDisk P) :
    Nonempty (ExteriorCapPair P) := by
  obtain ⟨V,vo,core,nb⟩ := D.boundaryNeighborhood
  let F (q : ℝ × Angle) := sideLoop P q.1 q.2
  have cF : Continuous F := ep.continuous.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have near : ({0}:Set ℝ) ×ˢ (univ : Set Angle) ⊆ F ⁻¹' V := by
    rintro ⟨u,w⟩ ⟨hu,_⟩; change u=0 at hu; subst u; exact core (mem_range_self w)
  obtain ⟨Z,_,zo,_,hit,wide,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ (vo.preimage cF) near
  obtain ⟨δ,δp,ball⟩ := Metric.isOpen_iff.mp zo 0 (hit (mem_singleton _))
  let k := min (δ/2) (1/2:ℝ)
  have kp : 0<k := lt_min (half_pos δp) (by norm_num)
  have ks : k<1 := (min_le_right ..).trans_lt (by norm_num)
  have kb : k<δ := (min_le_left ..).trans_lt (half_lt_self δp)
  have vmem (e : Bool) (w : Angle) : sideLoop P (capLevel k e) w∈V := by
    cases e
    · exact core (mem_range_self w)
    · have bmem : k∈Metric.ball (0:ℝ) δ := mem_ball_zero_iff.mpr (by rwa [Real.norm_of_nonneg kp.le])
      exact sub (show (k,w)∈Z ×ˢ _ from ⟨ball bmem,wide (mem_univ w)⟩)
  have wall (e : Bool) (w : Angle) : sideLoop P (capLevel k e) w∈tubeWall P := by
    have le : |capLevel k e|≤2 := by
      cases e
      · norm_num [capLevel]
      · simp only [capLevel,if_true,abs_of_pos kp]; linarith
    have rad : ‖((2,capLevel k e):Plane)‖=2 := by change max |(2:ℝ)| |capLevel k e|=2; norm_num [max_eq_left le]
    exact ⟨(closed_iff P ep _).mpr rad.le,fun h => (rad.not_lt ((interior_iff P ep _).mp h))⟩
  let edge := collarEdge D.product
  have ee : IsEmbedding edge := edge_embedding D.emb
  have subedge (e : Bool) (w : Angle) : sideLoop P (capLevel k e) w∈range edge := nb ⟨vmem e w,wall e w⟩
  let v (e : Bool) (w : Angle) := ee.toHomeomorph.symm ⟨_,subedge e w⟩
  have ve (e : Bool) (w : Angle) : edge (v e w)=sideLoop P (capLevel k e) w :=
    congrArg Subtype.val (ee.toHomeomorph.apply_symm_apply _)
  have cv (e : Bool) : Continuous (v e) := ee.toHomeomorph.symm.continuous.comp
    ((ep.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _)
  have iv (e : Bool) : Function.Injective (v e) := by
    intro x y eq
    have h := (ve e x).symm.trans ((congrArg edge eq).trans (ve e y))
    exact congrArg (fun q : Plane × Angle => q.2) (ep.injective h)
  have v0 (w : Angle) : (v false w).1=0 := by
    have h : sideLoop P (capLevel k false) w∈range (fun z : Angle => D.product (0,boundaryPoint z)) :=
      D.rim ▸ mem_range_self w
    obtain ⟨b,hb⟩ := h
    exact congrArg Prod.fst (D.emb.injective ((ve false w).trans hb.symm))
  have vk (w : Angle) : (v true w).1≠0 := by
    intro zero
    have h : edge (v true w)∈range (fun z : Angle => D.product (0,boundaryPoint z)) :=
      ⟨(v true w).2,congrArg D.product (Prod.ext zero.symm rfl)⟩
    rw [ve,D.rim] at h
    obtain ⟨b,hb⟩ := h
    exact kp.ne' (congrArg (fun q : Plane × Angle => q.1.2) (ep.injective hb.symm))
  let w0 : Angle := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  choose f ef act using fun e => cone_edge (v e) (cv e) (iv e) (v e w0).1
  let cap (e : Bool) := D.product ∘ f e
  have boundary (e : Bool) (w : Angle) : cap e (boundaryPoint w)=sideLoop P (capLevel k e) w := by
    rw [←diskRay_one w]; change D.product (f e (diskRay (1,w)))=_
    rw [act]; simpa [collarEdge,edge,diskRay_one] using! ve e w
  have nonzero (p : Cylinder) : (f true (diskRay p)).1≠0 := by
    rw [act]
    change (1-p.1.val)*(v true w0).1+p.1.val*(v true p.2).1≠0
    obtain pos|pos := one_side (fun w => (v true w).1) (continuous_fst.comp (cv true)) vk
    · rcases p.1.property.2.lt_or_eq with lt|eq
      · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) (pos w0))
          (mul_nonpos_of_nonneg_of_nonpos p.1.property.1 (pos p.2).le)).ne
      · simpa [eq] using! vk p.2
    · rcases p.1.property.2.lt_or_eq with lt|eq
      · exact (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (pos w0))
          (mul_nonneg p.1.property.1 (pos p.2).le)).ne'
      · simpa [eq] using! vk p.2
  refine ⟨⟨k,kp,ks,cap,fun e => D.emb.comp (ef e),?_,boundary,?_⟩⟩
  · rw [disjoint_left]; rintro x ⟨z,rfl⟩ ⟨y,hy⟩
    obtain ⟨p,rfl⟩ := diskRay_onto z; obtain ⟨q,rfl⟩ := diskRay_onto y
    have h : (f true (diskRay q)).1=(f false (diskRay p)).1 := congrArg Prod.fst (D.emb.injective hy)
    apply nonzero q; rw [h,act]; simp [v0]
  · intro e z
    obtain ⟨⟨t,w⟩,rfl⟩ := diskRay_onto z
    rcases t.property.2.lt_or_eq with lt|one
    · change D.product (f e (diskRay (t,w)))∉tubeInterior P
      rw [act]; exact fun h => D.proper _ _ ((diskRay_norm _).trans_lt lt) (tubeInterior_sub P h)
    · have h : t=1 := Subtype.ext one
      subst t; rw [diskRay_one,boundary]; exact (wall e w).2

end
end TrexagonTransfer.BandAnnulus
