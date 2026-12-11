import TrexagonCompat
import Trefoil.SmoothingIsotopy

namespace Trefoil.Tangle
open Set
noncomputable section

private noncomputable def bridgeParameter (u v x : ℝ) := max 0 (min 1 ((x+u)/(u+v)))

noncomputable def bridgeHeight (u v x : ℝ) :=
  (1-bridgeParameter u v x)*u + bridgeParameter u v x*v

theorem continuous_bridgeHeight (u v : ℝ) : Continuous (bridgeHeight u v) := by
  unfold bridgeHeight bridgeParameter
  fun_prop

theorem bridgeHeight_mem {u v l h : ℝ} (hu : u ∈ Icc l h) (hv : v ∈ Icc l h) (x : ℝ) :
    bridgeHeight u v x ∈ Icc l h := by
  have a : 0 ≤ bridgeParameter u v x := le_max_left ..
  have b : bridgeParameter u v x ≤ 1 := max_le zero_le_one (min_le_left ..)
  exact convex_Icc l h hu hv (sub_nonneg.mpr b) a (sub_add_cancel ..)

noncomputable def cornerWithFeet (X A B : Space) (u v : ℝ) :=
  (segment ℝ A (edge X A u) ∪ segment ℝ B (edge X B v)) ∪
    segment ℝ (edge X A u) (edge X B v)

theorem edge_interval (A B : Space) {l h : ℝ} (order : l ≤ h) :
    edge A B '' Icc l h = segment ℝ (edge A B l) (edge A B h) := by
  have line : edge A B = AffineMap.lineMap A B := by
    funext x
    simp [edge,AffineMap.lineMap_apply_module]
  rw [line,← segment_eq_Icc order]
  exact image_segment ℝ _ _ _

theorem bridgeHeight_point (X A B : Space) {u v : ℝ} (hu : 0<u) (hv : 0<v)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    let x := -(1-s)*u+s*v
    cornerArc X A B (bridgeHeight u v x) x = edge (edge X A u) (edge X B v) s := by
  let abscissa (s : ℝ) := -(1-s)*u+s*v
  have pos := add_pos hu hv
  have ratio : (abscissa s+u)/(u+v)=s := by
    apply (div_eq_iff pos.ne').mpr; dsimp [abscissa]; ring
  have foot : bridgeParameter u v (abscissa s)=s := by
    simp only [bridgeParameter,ratio,min_eq_right hs.2,max_eq_right hs.1]
  have le : |abscissa s| ≤ (1-s)*u+s*v := by
    apply abs_le.mpr; dsimp [abscissa]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) hu.le,mul_nonneg hs.1 hv.le]
  change cornerArc X A B (bridgeHeight u v (abscissa s)) (abscissa s) = _
  simp only [cornerArc,bridgeHeight,foot,max_eq_right le,abscissa,edge]
  module

theorem bridgeHeight_trace (X A B : Space) {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    (fun x => cornerArc X A B (bridgeHeight u v x) x) '' Icc (-1:ℝ) 1 =
      cornerWithFeet X A B u v := by
  let curve (x : ℝ) := cornerArc X A B (bridgeHeight u v x) x
  have pos := add_pos hu.1 hv.1
  have left (x : ℝ) (hx : x ≤ -u) : curve x = edge X A (-x) := by
    have e : (x+u)/(u+v) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le
    have foot : bridgeParameter u v x = 0 := max_eq_left ((min_le_right ..).trans e)
    have neg : x ≤ 0 := by linarith [hu.1]
    simp only [curve,cornerArc,bridgeHeight,foot,sub_zero,one_mul,zero_mul,add_zero,
      abs_of_nonpos neg,max_eq_left (show u ≤ -x by linarith)]
    unfold edge; module
  have right (x : ℝ) (hx : v ≤ x) : curve x = edge X B x := by
    have e : 1 ≤ (x+u)/(u+v) := (one_le_div pos).mpr (by linarith)
    have foot : bridgeParameter u v x = 1 := by simp [bridgeParameter,min_eq_left e]
    simp only [curve,cornerArc,bridgeHeight,foot,sub_self,zero_mul,one_mul,zero_add,
      abs_of_nonneg (hv.1.le.trans hx),max_eq_left hx]
    unfold edge; module
  let abscissa (s : ℝ) := -(1-s)*u+s*v
  have bridge (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      curve (abscissa s) = edge (edge X A u) (edge X B v) s :=
    bridgeHeight_point X A B hu.1 hv.1 s hs
  have tail (Y : Space) (k : ℝ) (k1 : k ≤ 1) :
      segment ℝ Y (edge X Y k) = edge X Y '' Icc k 1 := by
    rw [segment_symm,edge_interval X Y k1]; simp [edge]
  have middle : segment ℝ (edge X A u) (edge X B v) = edge (edge X A u) (edge X B v) '' Icc 0 1 :=
    segment_eq_image ..
  change curve '' Icc (-1:ℝ) 1 = _
  rw [cornerWithFeet,tail A u hu.2.le,tail B v hv.2.le,middle]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases low : x ≤ -u
    · exact Or.inl (.inl ⟨-x,⟨by linarith,by linarith [hx.1]⟩,(left x low).symm⟩)
    by_cases high : v ≤ x
    · exact Or.inl (.inr ⟨x,⟨high,hx.2⟩,(right x high).symm⟩)
    let s := (x+u)/(u+v)
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) pos.le,(div_le_one pos).mpr (by linarith)⟩
    have xs : abscissa s = x := by dsimp [s,abscissa]; field_simp <;> ring
    exact Or.inr ⟨s,hs,xs ▸ (bridge s hs).symm⟩
  · rintro ((⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩)
    · exact ⟨-k,⟨by linarith [hk.2],by linarith [hk.1,hu.1]⟩,by
        simpa using! left (-k) (neg_le_neg hk.1)⟩
    · exact ⟨k,⟨by linarith [hk.1,hv.1],hk.2⟩,right k hk.1⟩
    · have xm : abscissa k ∈ Icc (-1:ℝ) 1 := by
        dsimp [abscissa]
        constructor <;> nlinarith [mul_nonneg hk.1 pos.le,mul_nonneg (sub_nonneg.mpr hk.2) pos.le,hu.2,hv.2]
      exact ⟨_,xm,bridge k hk⟩

open private corner_projection from Trefoil.SmoothingIsotopy

theorem labelled_bridge_motion (X A B P Q velocity : Space) {v w : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : X = edge P Q v) (ret : X = edge A B w)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A])
    {a p b q : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hp : p ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    {R : Set Space} (closed : IsClosed R)
    (clear : ∀ l h : ℝ, h < 1 → Disjoint (movingStrip X A P l h ∪ movingStrip X B Q l h) R) :
    ∃ h ∈ Ioo (0:ℝ) 1, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ t x, x ∈ R → H t x = x) ∧
      H 1 '' (cornerArc X A P h '' Icc (-1:ℝ) 1) = cornerWithFeet X A P a p ∧
      H 1 '' (cornerArc X B Q h '' Icc (-1:ℝ) 1) = cornerWithFeet X B Q b q := by
  let l := min (min a p) (min b q)
  let h := max (max a p) (max b q)
  have lp : 0 < l := lt_min (lt_min ha.1 hp.1) (lt_min hb.1 hq.1)
  have h1 : h < 1 := max_lt (max_lt ha.2 hp.2) (max_lt hb.2 hq.2)
  have am : a ∈ Icc l h := ⟨(min_le_left ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_left ..)⟩
  have pm : p ∈ Icc l h := ⟨(min_le_left ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_left ..)⟩
  have bm : b ∈ Icc l h := ⟨(min_le_right ..).trans (min_le_left ..),(le_max_left ..).trans (le_max_right ..)⟩
  have qm : q ∈ Icc l h := ⟨(min_le_right ..).trans (min_le_right ..),(le_max_right ..).trans (le_max_right ..)⟩
  have lh := am.1.trans am.2
  let early (x : ℝ) := cornerArc X A P (bridgeHeight a p x) x
  let late := cornerArc X B Q h
  have closedArc {f : ℝ → Space} (cf : Continuous f) : IsClosed (f '' Icc (-1:ℝ) 1) :=
    (isCompact_Icc.image cf).isClosed
  have ce : Continuous early := by dsimp [early,cornerArc,bridgeHeight,bridgeParameter]; fun_prop
  have cl : Continuous late := by
    change Continuous (fun x => cornerArc X B Q h x)
    unfold cornerArc
    fun_prop
  have dis (j k : ℝ) (jp : 0 < j) (kp : 0 < k) :=
    (oriented_connectors_at_heights A B P Q X velocity hv hw cut ret ind j jp k kp).2.2
  have avoidLate : Disjoint (movingStrip X A P l h) (late '' Icc (-1:ℝ) 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨j,x⟩,⟨⟨hj,_⟩,_⟩,rfl⟩ ⟨y,_,eq⟩
    exact Set.disjoint_left.mp (dis j h (lp.trans_le hj.1) (lp.trans_le lh)) ⟨x,rfl⟩ ⟨y,eq⟩
  have avoidEarly : Disjoint (movingStrip X B Q l h) (early '' Icc (-1:ℝ) 1) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨j,x⟩,⟨⟨hj,_⟩,_⟩,rfl⟩ ⟨y,_,eq⟩
    exact Set.disjoint_left.mp (dis (bridgeHeight a p y) j (lp.trans_le (bridgeHeight_mem am pm y).1)
      (lp.trans_le hj.1)) ⟨y,eq⟩ ⟨x,rfl⟩
  obtain ⟨di,dj⟩ := corner_directions_independent A B P Q X velocity hw hv ret cut ind
  obtain ⟨m,ma,mp⟩ := corner_projection _ _ _ _ di
  obtain ⟨n,nb,nq⟩ := corner_projection _ _ _ _ dj
  have safe := clear l h h1
  obtain ⟨F,fc,fi,fz,ff,fe⟩ := corner_profile_isotopy X A P m ma mp lh _
    (continuous_bridgeHeight a p) (bridgeHeight_mem am pm) (closed.union (closedArc cl))
    (disjoint_union_right.mpr ⟨safe.mono_left subset_union_left,avoidLate⟩)
  obtain ⟨G,gc,gi,gz,gf,ge⟩ := corner_profile_isotopy X B Q n nb nq lh _
    (continuous_bridgeHeight b q) (bridgeHeight_mem bm qm) (closed.union (closedArc ce))
    (disjoint_union_right.mpr ⟨safe.mono_left subset_union_right,avoidEarly⟩)
  have fixImage {M : Space ≃ₜ Space} {S : Set Space} (fix : ∀ x ∈ S, M x=x) : M '' S = S := by
    simpa using! (image_congr (g := id) fix : M '' S = id '' S)
  refine ⟨h,⟨lp.trans_le lh,h1⟩,fun t => (F t).trans (G t),gc.comp (continuous_fst.prodMk fc),
    fi.comp (continuous_fst.prodMk gi),fun x => (congrArg _ (fz x)).trans (gz x),
    fun t x hx => (congrArg _ (ff t x (Or.inl hx))).trans (gf t x (Or.inl hx)),?_,?_⟩
  · change (G 1 ∘ F 1) '' _ = _
    rw [image_comp,fe,fixImage (fun x hx => gf 1 x (Or.inr hx)),bridgeHeight_trace X A P ha hp]
  · change (G 1 ∘ F 1) '' _ = _
    rw [image_comp,fixImage (fun x hx => ff 1 x (Or.inr hx)),ge,bridgeHeight_trace X B Q hb hq]

end
end Trefoil.Tangle
