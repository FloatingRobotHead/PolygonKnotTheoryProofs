import TrexagonCompat
import Trefoil.CornerFootSlide

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology
noncomputable section
open private coordinate_pair from RestoreTransverseSite

private theorem feet_swap (X A B : Space) (h k : ℝ) :
    cornerWithFeet X B A k h=cornerWithFeet X A B h k := by
  unfold cornerWithFeet
  rw [union_comm (segment ℝ B _),segment_symm ℝ (edge X B k) (edge X A h)]

private theorem bridge_avoids_center {X A B : Space} (L N : Space →L[ℝ] ℝ)
    (la : L (A-X)=1) (lb : L (B-X)=0) (na : N (A-X)=0) (nb : N (B-X)=1)
    {h k : ℝ} (hp : 0<h) (kp : 0<k) :
    X∉segment ℝ (edge X A h) (edge X B k) := by
  intro mem
  obtain ⟨u,hu,eq⟩ := (segment_eq_image ℝ _ _).le mem
  have vec : ((1-u)*h) • (A-X)+(u*k) • (B-X)=0 := by
    calc _ = ((1-u) • edge X A h+u • edge X B k)-X := by unfold edge; module
         _ = 0 := sub_eq_zero.mpr eq
  have lx := congrArg L vec
  have nx := congrArg N vec
  simp only [map_add,map_smul,map_zero,la,lb,na,nb,smul_eq_mul,mul_one,mul_zero,add_zero,zero_add] at lx nx
  have a := (mul_eq_zero.mp lx).resolve_right hp.ne'
  have b := (mul_eq_zero.mp nx).resolve_right kp.ne'
  linarith

theorem move_corner_preserving_return {X A B D : Space}
    (ind : LinearIndependent ℝ ![A-X,B-X]) {d : ℝ} (far : D=X+d • (A-X))
    {R : Set Space} (closed : IsClosed R) (aR : A∈R) (bR : B∈R) (dR : D∈R)
    (safe : ∀ h∈Ioo (0:ℝ) 1, ∀ k∈Ioo (0:ℝ) 1, Disjoint (segment ℝ (edge X A h) (edge X B k)) R)
    {h k h' k' : ℝ} (hh : h∈Ioo (0:ℝ) 1) (hk : k∈Ioo (0:ℝ) 1)
    (hh' : h'∈Ioo (0:ℝ) 1) (hk' : k'∈Ioo (0:ℝ) 1) :
    ReturnPreserving R (segment ℝ A D) X (cornerWithFeet X A B h k) (cornerWithFeet X A B h' k') := by
  obtain ⟨L,N,la,lb,na,nb⟩ := coordinate_pair ind
  have ar : A=X+(1:ℝ) • (A-X) := by simp
  have first := slide_corner_foot L la lb k closed aR (fun i hi => safe i hi k hk) (segment ℝ A D)
    (.inr ⟨1,d,congrArg₂ (segment ℝ) ar far,ar ▸ aR,far ▸ dR⟩)
    (fun _ hp => bridge_avoids_center L N la lb na nb hp.1 hk.1) hh hh'
  have flat : segment ℝ A D ⊆ {x | N (x-X)=0} := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := (segment_eq_image ℝ A D).le hx
    change N ((1-u) • A+u • D-X)=0
    rw [far,show (1-u) • A+u • (X+d • (A-X))-X=(1-u+u*d) • (A-X) by module,map_smul,na,smul_zero]
  have second := slide_corner_foot N nb na h' closed bR
    (fun j hj => by rw [segment_symm ℝ (edge X B j)]; exact safe h' hh' j hj) (segment ℝ A D)
    (.inl flat) (fun _ hp => bridge_avoids_center N L nb na lb la hp.1 hh'.1) hk hk'
  rw [feet_swap X A B h' k,feet_swap X A B h' k'] at second
  exact first.trans second

private theorem bridge_in_strip {X A P : Space} {h k : ℝ} (hh : h∈Ioo (0:ℝ) 1) (hk : k∈Ioo (0:ℝ) 1)
    {x : Space} (hx : x∈segment ℝ (edge X A h) (edge X P k)) :
    ∃ a∈Ioo (0:ℝ) 1, ∃ s : ℝ, x=cornerArc X A P a s ∧ x∈movingStrip X A P a a := by
  obtain ⟨u,hu,rfl⟩ := (segment_eq_image ℝ _ _).le hx
  let p := (1-u)*h
  let q := u*k
  have pp : 0≤p := mul_nonneg (sub_nonneg.mpr hu.2) hh.1.le
  have qp : 0≤q := mul_nonneg hu.1 hk.1.le
  have size : p+q∈Ioo (0:ℝ) 1 := convex_Ioo _ _ hh hk (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
  have width : |q-p|≤p+q := abs_le.mpr ⟨by linarith,by linarith⟩
  have eq : (1-u) • edge X A h+u • edge X P k=cornerArc X A P (p+q) (q-p) := by
    simp only [cornerArc,max_eq_right width]; unfold p q edge; module
  refine ⟨p+q,size,q-p,eq,?_⟩
  change (1-u) • edge X A h+u • edge X P k∈_
  rw [eq]
  exact ⟨(p+q,q-p),⟨⟨⟨le_rfl,le_rfl⟩,abs_le.mp (width.trans size.2.le)⟩,width⟩,rfl⟩

private theorem corner_height {X A B : Space} {h k : ℝ} (hh : h∈Ioo (0:ℝ) 1) (hk : k∈Ioo (0:ℝ) 1)
    {x : Space} (hx : x∈cornerWithFeet X A B h k) :
    ∃ j : ℝ, 0<j ∧ x∈range (cornerArc X A B j) := by
  rw [←bridgeHeight_trace X A B hh hk] at hx
  obtain ⟨u,hu,rfl⟩ := hx
  have b := bridgeHeight_mem (show h∈Icc (min h k) 1 from ⟨min_le_left ..,hh.2.le⟩)
    (show k∈Icc (min h k) 1 from ⟨min_le_right ..,hk.2.le⟩) u
  exact ⟨_,(lt_min hh.1 hk.1).trans_le b.1,u,rfl⟩

private theorem corner_compact (X A B : Space) (h k : ℝ) : IsCompact (cornerWithFeet X A B h k) := by
  have comp (C D : Space) : IsCompact (segment ℝ C D) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  exact ((comp ..).union (comp ..)).union (comp ..)

set_option maxHeartbeats 1200000 in

theorem four_feet_preserving_return (X A B P Q velocity : Space) {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (cut : X=edge P Q v) (ret : X=edge A B w)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A]) {R : Set Space} (closed : IsClosed R)
    (ends : A∈R ∧ B∈R ∧ P∈R ∧ Q∈R)
    (clear : ∀ h∈Ioo (0:ℝ) 1, Disjoint (movingStrip X A P h h ∪ movingStrip X B Q h h) R)
    {a p b q a' p' b' q' : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hp : p∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (hq : q∈Ioo (0:ℝ) 1)
    (ha' : a'∈Ioo (0:ℝ) 1) (hp' : p'∈Ioo (0:ℝ) 1) (hb' : b'∈Ioo (0:ℝ) 1) (hq' : q'∈Ioo (0:ℝ) 1) :
    ∃ H : Space ≃ₜ Space, EqOn H id R ∧ H '' segment ℝ A B=segment ℝ A B ∧
      (∀ᶠ x in 𝓝 X, H x=x) ∧ H '' cornerWithFeet X A P a p=cornerWithFeet X A P a' p' ∧
      H '' cornerWithFeet X B Q b q=cornerWithFeet X B Q b' q' := by
  have basis := corner_directions_independent A B P Q X velocity hw hv ret cut ind
  have pair {V U : Space} (h : LinearIndependent ℝ ![velocity,V,U]) : LinearIndependent ℝ ![V,U] :=
    (linearIndependent_finCons.mp h).1
  have revA : B=X+((w-1)/w) • (A-X) := by
    rw [ret,show A-edge A B w=(-w) • (B-A) by unfold edge; module,smul_smul]
    rw [show (w-1)/w*(-w)=1-w by field_simp [hw.1.ne'] <;> ring]; unfold edge; module
  have revB : A=X+(w/(w-1)) • (B-X) := by
    rw [ret,show B-edge A B w=(1-w) • (B-A) by unfold edge; module,smul_smul]
    rw [show w/(w-1)*(1-w)= -w by field_simp [sub_ne_zero.mpr hw.2.ne] <;> ring]; unfold edge; module
  have separate := fun h k hp kp => (oriented_connectors_at_heights A B P Q X velocity hv hw cut ret ind h hp k kp).2.2
  let other := cornerWithFeet X B Q b q
  let first := cornerWithFeet X A P a' p'
  have left (h) (hpos : h∈Ioo (0:ℝ) 1) (k) (kpos : k∈Ioo (0:ℝ) 1) :
      Disjoint (segment ℝ (edge X A h) (edge X P k)) (R∪other) := by
    apply Set.disjoint_left.mpr
    intro x hx
    obtain ⟨s,si,u,eq,strip⟩ := bridge_in_strip hpos kpos hx
    rintro (src|opp)
    · exact Set.disjoint_left.mp (clear s si) (.inl strip) src
    · obtain ⟨j,jp,jx⟩ := corner_height hb hq opp
      exact Set.disjoint_left.mp (separate s j si.1 jp) ⟨u,eq.symm⟩ jx
  have right (h) (hpos : h∈Ioo (0:ℝ) 1) (k) (kpos : k∈Ioo (0:ℝ) 1) :
      Disjoint (segment ℝ (edge X B h) (edge X Q k)) (R∪first) := by
    apply Set.disjoint_left.mpr
    intro x hx
    obtain ⟨s,si,u,eq,strip⟩ := bridge_in_strip hpos kpos hx
    rintro (src|opp)
    · exact Set.disjoint_left.mp (clear s si) (.inr strip) src
    · obtain ⟨j,jp,jx⟩ := corner_height ha' hp' opp
      exact Set.disjoint_left.mp (separate j s jp si.1) jx ⟨u,eq.symm⟩
  obtain ⟨F,fixF,fc,fx,imF⟩ := move_corner_preserving_return (pair basis.1) revA
    (closed.union (corner_compact ..).isClosed) (.inl ends.1) (.inl ends.2.2.1) (.inl ends.2.1)
    left ha hp ha' hp'
  obtain ⟨G,fixG,gc,gx,imG⟩ := move_corner_preserving_return (pair basis.2) revB
    (closed.union (corner_compact ..).isClosed) (.inl ends.2.1) (.inl ends.2.2.2) (.inl ends.1)
    right hb hq hb' hq'
  rw [segment_symm ℝ B A] at gc
  refine ⟨F.trans G,fun x hx => (congrArg G (fixF (.inl hx))).trans (fixG (.inl hx)),?_,?_,?_,?_⟩
  · change (G ∘ F) '' _=_; rw [image_comp,fc,gc]
  · filter_upwards [fx,gx] with x hx hy; exact (congrArg G hx).trans hy
  · change (G ∘ F) '' _=_; rw [image_comp,imF]; exact EqOn.image_eq_self (fun x hx => fixG (.inr hx))
  · change (G ∘ F) '' _=_; rw [image_comp,EqOn.image_eq_self (fun x hx => fixF (.inr hx))]; exact imG

end
end Trefoil.OneHole.Extraction
