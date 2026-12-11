import TrexagonCompat
import LoopPersistence
import RestoreSpectators
import FocusCasesEditedClosures
import PhysicalWallFixedEvent

namespace Trefoil.FocusCases
open Set Metric Filter OneHole OneHole.Extraction EndpointBall
open scoped Topology
noncomputable section

private theorem flip_edge (X Y : Space) (k : ℝ) : edge Y X (1-k)=edge X Y k := by unfold edge; module

private theorem compact_closed_arc (K : AnalyticKnot) (a b : ℝ) : IsCompact (closedArc K a b) :=
  (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
    (isCompact_Icc.image (by unfold edge; fun_prop))

theorem closed_arc_persistence_fixing_chord_exterior (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (edge (K.curve a) (K.curve b) '' Icc 0 1) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧ H '' closedArc K a b=closedArc K p.1 p.2 := by
  let A := K.curve a
  let B := K.curve b
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have ne : A≠B := (curve_distinct_short K ab span).symm
  have da : A∉T := Set.disjoint_left.mp apart (show A∈edge (K.curve a) (K.curve b) '' Icc 0 1 from ⟨0,by norm_num,by simp [edge,A]⟩)
  have db : B∉T := Set.disjoint_left.mp apart (show B∈edge (K.curve a) (K.curve b) '' Icc 0 1 from ⟨1,by norm_num,by simp [edge,B]⟩)
  obtain ⟨δa,ap,awayA⟩ := Metric.mem_nhds_iff.mp (closedT.isOpen_compl.mem_nhds da)
  obtain ⟨δb,bp,awayB⟩ := Metric.mem_nhds_iff.mp (closedT.isOpen_compl.mem_nhds db)
  let η := min (min δa δb) (dist A B/3)
  have ep : 0<η := lt_min (lt_min ap bp) (div_pos (dist_pos.mpr ne) (by norm_num))
  have dis : Disjoint (ball A η) (ball B η) := ball_disjoint_ball (by
    have := min_le_right (min δa δb) (dist A B/3); dsimp [η]; linarith [show 0≤dist A B from dist_nonneg])
  have aoff {x} (hx : x∈T) : η≤dist x A := le_of_not_gt (fun h =>
    awayA (show x∈ball A δa from h.trans_le ((min_le_left ..).trans (min_le_left ..))) hx)
  have boff {x} (hx : x∈T) : η≤dist x B := le_of_not_gt (fun h =>
    awayB (show x∈ball B δb from h.trans_le ((min_le_left ..).trans (min_le_right ..))) hx)
  have outside {x} (hx : x∈T) : x∉ball A η ∪ ball B η := fun h =>
    h.elim (not_lt_of_ge (aoff hx)) (not_lt_of_ge (boff hx))
  obtain ⟨s,f,as',sf,fb,basis,sball,fball,uniform⟩ := uniform_two_end_trim K np ab span ep dis
  have orig := uniform.self_of_nhds
  obtain ⟨_,_,radiusA,radiusB,trim⟩ := orig
  obtain ⟨H₀,h₀,baseimg⟩ := trim simple
  let core := K.curve '' Icc s f
  let Q := core ∪ T
  have qclosed : IsClosed Q := (isCompact_Icc.image cf).isClosed.union closedT
  have hasQ : Q.Nonempty := ⟨_,Or.inl ⟨s,left_mem_Icc.mpr sf.le,rfl⟩⟩
  have clear : Disjoint (edge A B '' Icc 0 1) Q := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ (⟨t,ht,eq⟩|inT)
    · have h₁ := as'.trans_le ht.1
      have h₂ := ht.2.trans_lt fb
      rcases hu.1.eq_or_lt with z|lo
      · exact curve_distinct_short K h₁ (h₂.trans span) (by simpa [←z,edge,A] using! eq)
      rcases hu.2.eq_or_lt with z|hi
      · exact (curve_distinct_short K h₂ (by linarith)).symm (by simpa [z,edge,B] using! eq)
      apply Set.disjoint_left.mp simple _ (mem_image_of_mem K.curve (show t∈Icc a b from ⟨h₁.le,h₂.le⟩))
      exact ⟨1-u,⟨by linarith,by linarith⟩,(flip_edge A B u).trans eq.symm⟩
    · exact Set.disjoint_left.mp apart ⟨u,hu,rfl⟩ inT
  have radA : ∀ x∈Q, dist (K.curve s) A≤dist x A := by
    rintro _ (⟨t,ht,rfl⟩|hx)
    · exact radiusA t ht
    · exact (show dist _ A<η from sball).le.trans (aoff hx)
  have radB : ∀ x∈Q, dist (K.curve f) B≤dist x B := by
    rintro _ (⟨t,ht,rfl⟩|hx)
    · exact radiusB t ht
    · exact (show dist _ B<η from fball).le.trans (boff hx)
  have move := TrimmedMotion.move_both_trimmed_ends A (K.curve s) B (K.curve f) Q qclosed hasQ basis
    (curve_distinct_short K as' (by linarith)) (curve_distinct_short K fb (by linarith)).symm radA radB clear
  have cp : Continuous (fun p : ℝ × ℝ => (K.curve p.1,K.curve p.2)) := (cf.comp continuous_fst).prodMk (cf.comp continuous_snd)
  filter_upwards [uniform,(cp.continuousAt (x:=(a,b))) move] with p clipped moved
  intro simple'
  obtain ⟨_,_,_,_,clip⟩ := clipped
  obtain ⟨J,jfix,jimg⟩ := clip simple'
  obtain ⟨L,lfix,linear⟩ := moved
  have segment (X Y X' Y' : Space) (hh : ∀ t∈Icc (0:ℝ) 1,L (edge X Y t)=edge X' Y' t) :
      L '' (edge X Y '' Icc (0:ℝ) 1)=edge X' Y' '' Icc 0 1 := by
    rw [image_image]; exact Set.image_congr hh
  have reverse (X Y X' Y' : Space) (hh : ∀ t∈Icc (0:ℝ) 1,L (edge X Y t)=edge X' Y' t) :
      ∀ t∈Icc (0:ℝ) 1,L (edge Y X t)=edge Y' X' t := by
    intro t ht
    have h := hh (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rwa [flip_edge Y X t,flip_edge Y' X' t] at h
  have lm : L '' core=core := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; rwa [lfix _ (Or.inl hy)]
    · intro hx; exact ⟨x,hx,lfix _ (Or.inl hx)⟩
  have lifted : L '' trimmedLoop K a s f b=trimmedLoop K p.1 s f p.2 := by
    change L '' ((edge A (K.curve s) '' Icc 0 1 ∪ core ∪ edge (K.curve f) B '' Icc 0 1) ∪
      edge B A '' Icc 0 1)=_
    simp only [image_union,lm]
    rw [segment A (K.curve s) (K.curve p.1) (K.curve s) (fun t ht => (linear t ht).1),
      segment (K.curve f) B (K.curve f) (K.curve p.2) (reverse _ _ _ _ (fun t ht => (linear t ht).2.2)),
      segment B A (K.curve p.2) (K.curve p.1) (reverse _ _ _ _ (fun t ht => (linear t ht).2.1))]
    rfl
  refine ⟨(H₀.trans L).trans J.symm,?_,?_⟩
  · intro x hx
    change J.symm (L (H₀ x))=x
    rw [h₀ _ (outside hx),lfix _ (Or.inr hx)]
    exact J.symm_apply_eq.mpr (jfix _ (outside hx)).symm
  · change (fun x => J.symm (L (H₀ x))) '' _=_
    rw [←image_image (g:=J.symm) (f:=fun x => L (H₀ x)),←image_image (g:=L) (f:=H₀),baseimg,lifted,←jimg]
    rw [image_image]; simp

noncomputable def removedCutSource (K : AnalyticKnot) (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ) : Set Space :=
  ⋃ i∈(F : Set ℝ), K.curve '' Ioo (cuts i).1 (cuts i).2

private theorem source_injective_short (K : AnalyticKnot) {a b : ℝ} (short : b<a+1) :
    InjOn K.curve (Icc a b) := by
  intro x hx y hy eq
  rcases lt_trichotomy x y with lt|same|gt
  · exact (curve_distinct_short K lt (by linarith [hx.1,hy.2]) eq.symm).elim
  · exact same
  · exact (curve_distinct_short K gt (by linarith [hy.1,hx.2]) eq).elim

private theorem return_disjoint_removed (K : AnalyticKnot) {a b : ℝ}
    (ab : a<b) (short : b<a+1) (simple : simpleClosure K a b)
    (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (inside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<b) :
    Disjoint (returnEdge K a b) (removedCutSource K F cuts) := by
  have inj := source_injective_short K short
  apply disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ deleted
  obtain ⟨i,hi,v,hv,eq⟩ := mem_iUnion₂.mp deleted
  have av : a<v := (inside i hi).1.trans hv.1
  have vb : v<b := hv.2.trans (inside i hi).2
  rcases hu.1.eq_or_lt with zero|positive
  · have same : v=b := inj ⟨av.le,vb.le⟩ (right_mem_Icc.mpr ab.le) (by simpa [←zero,edge] using! eq)
    exact vb.ne same
  rcases hu.2.eq_or_lt with one|less
  · have same : v=a := inj ⟨av.le,vb.le⟩ (left_mem_Icc.mpr ab.le) (by simpa [one,edge] using! eq)
    exact av.ne' same
  exact disjoint_left.mp simple ⟨u,⟨positive,less⟩,eq.symm⟩ ⟨v,⟨av.le,vb.le⟩,rfl⟩

theorem multiShortcut_eq_removed_source (K : AnalyticKnot) {a b : ℝ}
    (ab : a<b) (short : b<a+1) (simple : simpleClosure K a b)
    (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (inside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<b) :
    multiShortcut K a b F cuts =
      (closedArc K a b \ removedCutSource K F cuts) ∪ ⋃ i∈(F : Set ℝ), cutEdge K (cuts i) := by
  have inj := source_injective_short K short
  have clear := return_disjoint_removed K ab short simple F cuts inside
  apply congrArg (fun S : Set Space => S ∪ ⋃ i∈(F : Set ℝ), cutEdge K (cuts i))
  ext x
  constructor
  · rintro (⟨t,⟨ht,keep⟩,rfl⟩|ret)
    · refine ⟨Or.inl ⟨t,ht,rfl⟩,?_⟩
      intro del
      obtain ⟨i,hi,u,hu,eq⟩ := mem_iUnion₂.mp del
      have ut : u=t := inj ⟨(inside i hi).1.le.trans hu.1.le,hu.2.le.trans (inside i hi).2.le⟩ ht eq
      exact keep i hi (ut ▸ hu)
    · exact ⟨Or.inr ret,disjoint_left.mp clear ret⟩
  · rintro ⟨(⟨t,ht,rfl⟩|ret),kept⟩
    · refine Or.inl ⟨t,⟨ht,?_⟩,rfl⟩
      intro i hi h
      exact kept (mem_iUnion₂.mpr ⟨i,hi,t,h,rfl⟩)
    · exact Or.inr ret

theorem multiShortcut_image_of_fixed_cuts {K : AnalyticKnot} {a b c d : ℝ}
    (ab : a<b) (short : b<a+1) (simple : simpleClosure K a b)
    (cd : c<d) (short' : d<c+1) (simple' : simpleClosure K c d)
    (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (inside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<b)
    (inside' : ∀ i∈F, c<(cuts i).1 ∧ (cuts i).2<d)
    (H : Space ≃ₜ Space) (maps : H '' closedArc K a b=closedArc K c d)
    (fixed : ∀ i∈F, ∀ x∈cutArc K (cuts i) ∪ cutEdge K (cuts i), H x=x) :
    H '' multiShortcut K a b F cuts=multiShortcut K c d F cuts := by
  have rm : ∀ x∈removedCutSource K F cuts,H x=x := by
    intro x hx
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_iUnion₂.mp hx
    exact fixed i hi _ (Or.inl ⟨u,Ioo_subset_Icc_self hu,rfl⟩)
  have ins : ∀ x∈⋃ i∈(F : Set ℝ),cutEdge K (cuts i),H x=x := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact fixed i hi x (Or.inr hx)
  have diff : H '' (closedArc K a b \ removedCutSource K F cuts)=
      closedArc K c d \ removedCutSource K F cuts := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,notrm⟩,rfl⟩
      refine ⟨maps ▸ mem_image_of_mem H hy,?_⟩
      intro inrm
      have same : H y=y := H.injective (rm _ inrm)
      exact notrm (same ▸ inrm)
    · rintro ⟨hx,notrm⟩
      obtain ⟨y,hy,rfl⟩ := maps.symm ▸ hx
      refine ⟨y,⟨hy,?_⟩,rfl⟩
      intro inrm
      exact notrm ((rm y inrm).symm ▸ inrm)
  have edges : H '' (⋃ i∈(F : Set ℝ),cutEdge K (cuts i))=
      ⋃ i∈(F : Set ℝ),cutEdge K (cuts i) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [ins y hy]
    · intro hx
      exact ⟨x,hx,ins x hx⟩
  rw [multiShortcut_eq_removed_source K ab short simple F cuts inside,
    multiShortcut_eq_removed_source K cd short' simple' F cuts inside',image_union,diff,edges]

theorem paired_closures_persistence {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (leftSimple : simpleClosure K a l) (rightSimple : simpleClosure K r b)
    (apart : Disjoint (closedArc K a l) (closedArc K r b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve a) (K.curve l) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve r) (K.curve b) '' Icc 0 1) T) :
    ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)),
      simpleClosure K z.1.1 z.1.2 → simpleClosure K z.2.1 z.2.2 →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧
        H '' closedArc K a l=closedArc K z.1.1 z.1.2 ∧
        H '' closedArc K r b=closedArc K z.2.1 z.2.2 := by
  obtain ⟨U,V,openU,openV,intoU,intoV,disjointUV⟩ := normal_separation
    (compact_closed_arc K a l).isClosed (compact_closed_arc K r b).isClosed apart
  have forward (x y : ℝ) : edge (K.curve x) (K.curve y) '' Icc 0 1 ⊆ closedArc K x y := by
    rintro _ ⟨u,hu,rfl⟩
    exact Or.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,flip_edge _ _ u⟩
  have clearU : Disjoint (edge (K.curve a) (K.curve l) '' Icc 0 1) (T ∪ Uᶜ) :=
    disjoint_union_right.mpr ⟨leftClear,disjoint_left.mpr (fun _ hx hn => hn (intoU (forward a l hx)))⟩
  have clearV : Disjoint (edge (K.curve r) (K.curve b) '' Icc 0 1) (T ∪ Vᶜ) :=
    disjoint_union_right.mpr ⟨rightClear,disjoint_left.mpr (fun _ hx hn => hn (intoV (forward r b hx)))⟩
  have first := closed_arc_persistence_fixing_chord_exterior K np al (by linarith) leftSimple
    (closedT.union openU.isClosed_compl) clearU
  have second := closed_arc_persistence_fixing_chord_exterior K np rb (by linarith) rightSimple
    (closedT.union openV.isClosed_compl) clearV
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) first,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) second] with z first second
  intro left right
  obtain ⟨H,fixH,mapH⟩ := first left
  obtain ⟨J,fixJ,mapJ⟩ := second right
  have Hinside : ∀ x∈closedArc K a l,H x∈U := by
    intro x hx
    by_contra out
    have eq : H x=x := H.injective (fixH _ (Or.inr out))
    exact out (eq.symm ▸ intoU hx)
  have Jleft : ∀ x∈closedArc K a l,J (H x)=H x := by
    intro x hx
    exact fixJ _ (Or.inr (disjoint_left.mp disjointUV (Hinside x hx)))
  have Hright : ∀ x∈closedArc K r b,H x=x := by
    intro x hx
    exact fixH x (Or.inr (disjoint_left.mp disjointUV.symm (intoV hx)))
  refine ⟨H.trans J,?_,?_,?_⟩
  · intro x hx
    change J (H x)=x
    rw [fixH x (Or.inl hx),fixJ x (Or.inl hx)]
  · change (fun x => J (H x)) '' closedArc K a l=_
    exact (image_congr Jleft).trans mapH
  · change (fun x => J (H x)) '' closedArc K r b=_
    exact (image_congr (fun x hx => congrArg J (Hright x hx))).trans mapJ

theorem paired_edited_closures_persistence {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (leftSimple : simpleClosure K a l) (rightSimple : simpleClosure K r b)
    (apart : Disjoint (closedArc K a l) (closedArc K r b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve a) (K.curve l) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve r) (K.curve b) '' Icc 0 1) T)
    (F J : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (insideF : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<l)
    (insideJ : ∀ i∈J, r<(cuts i).1 ∧ (cuts i).2<b)
    (localF : ∀ i∈F, cutArc K (cuts i) ∪ cutEdge K (cuts i) ⊆ T)
    (localJ : ∀ i∈J, cutArc K (cuts i) ∪ cutEdge K (cuts i) ⊆ T) :
    ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), ∀ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧
        (∀ F' : Finset ℝ, F'⊆F →
          H '' multiShortcut K a l F' cuts=multiShortcut K z.1.1 z.1.2 F' cuts) ∧
        (∀ J' : Finset ℝ, J'⊆J →
          H '' multiShortcut K r b J' cuts=multiShortcut K z.2.1 z.2.2 J' cuts) := by
  have move := paired_closures_persistence np al lr rb short leftSimple rightSimple apart
    closedT leftClear rightClear
  have boundsF : ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)),
      ∀ i∈F, z.1.1<(cuts i).1 ∧ (cuts i).2<z.1.2 := by
    apply F.eventually_all.mpr
    intro i hi
    have first : ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), z.1.1<(cuts i).1 :=
      (isOpen_lt continuous_fst.fst continuous_const).mem_nhds (insideF i hi).1
    have last : ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), (cuts i).2<z.1.2 :=
      (isOpen_lt continuous_const continuous_fst.snd).mem_nhds (insideF i hi).2
    exact first.and last
  have boundsJ : ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)),
      ∀ i∈J, z.2.1<(cuts i).1 ∧ (cuts i).2<z.2.2 := by
    apply J.eventually_all.mpr
    intro i hi
    have first : ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), z.2.1<(cuts i).1 :=
      (isOpen_lt continuous_snd.fst continuous_const).mem_nhds (insideJ i hi).1
    have last : ∀ᶠ z : Marks in 𝓝 ((a,l),(r,b)), (cuts i).2<z.2.2 :=
      (isOpen_lt continuous_const continuous_snd.snd).mem_nhds (insideJ i hi).2
    exact first.and last
  filter_upwards [move,boundsF,boundsJ] with z motion boundsF boundsJ
  intro G cut
  obtain ⟨H,fixed,left,right⟩ := motion cut.firstSimple cut.secondSimple
  refine ⟨H,fixed,?_,?_⟩
  · intro F' subset
    exact multiShortcut_image_of_fixed_cuts al (by linarith) leftSimple
      cut.order.1 (by linarith [cut.order.2.1,cut.order.2.2.1,cut.order.2.2.2]) cut.firstSimple F' cuts
      (fun i hi => insideF i (subset hi)) (fun i hi => boundsF i (subset hi)) H left
      (fun i hi x hx => fixed x (localF i (subset hi) hx))
  · intro J' subset
    exact multiShortcut_image_of_fixed_cuts rb (by linarith) rightSimple
      cut.order.2.2.1 (by linarith [cut.order.1,cut.order.2.1,cut.order.2.2.2]) cut.secondSimple J' cuts
      (fun i hi => insideJ i (subset hi)) (fun i hi => boundsJ i (subset hi)) H right
      (fun i hi x hx => fixed x (localJ i (subset hi) hx))

theorem fixed_mark_splittings_of_frequent_good_cuts {K : AnalyticKnot} (np : ¬LiesInPlane K)
    {a l r b : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (leftSimple : simpleClosure K a l) (rightSimple : simpleClosure K r b)
    (apart : Disjoint (closedArc K a l) (closedArc K r b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve a) (K.curve l) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve r) (K.curve b) '' Icc 0 1) T)
    (F J : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (insideF : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<l)
    (insideJ : ∀ i∈J, r<(cuts i).1 ∧ (cuts i).2<b)
    (localF : ∀ i∈F, cutArc K (cuts i) ∪ cutEdge K (cuts i) ⊆ T)
    (localJ : ∀ i∈J, cutArc K (cuts i) ∪ cutEdge K (cuts i) ⊆ T)
    (frequent : ∃ᶠ z : Marks in 𝓝 ((a,l),(r,b)),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      ∀ F' : Finset ℝ, F'⊆F → ∀ J' : Finset ℝ, J'⊆J →
        SphereSeparated (multiShortcut K z.1.1 z.1.2 F' cuts)
          (multiShortcut K z.2.1 z.2.2 J' cuts)) :
    ∀ F' : Finset ℝ, F'⊆F → ∀ J' : Finset ℝ, J'⊆J →
      ∃ (Q : Space ≃ₜ Space) (R : ℝ), 0<R ∧
        MapsTo Q (multiShortcut K a l F' cuts) (ball 0 R) ∧
        MapsTo Q (multiShortcut K r b J' cuts) (closedBall 0 R)ᶜ := by
  have nearby := paired_edited_closures_persistence np al lr rb short leftSimple rightSimple apart
    closedT leftClear rightClear F J cuts insideF insideJ localF localJ
  obtain ⟨z,⟨⟨G,cut⟩,split⟩,move⟩ := (frequent.and_eventually nearby).exists
  obtain ⟨H,_,left,right⟩ := move G cut
  intro F' subsetF J' subsetJ
  obtain ⟨Q,R,positive,inside,outside⟩ := split F' subsetF J' subsetJ
  refine ⟨H.trans Q,R,positive,?_,?_⟩
  · intro x hx
    exact inside ((left F' subsetF) ▸ mem_image_of_mem H hx)
  · intro x hx
    exact outside ((right J' subsetJ) ▸ mem_image_of_mem H hx)

theorem event_mark_protected_motion {K : AnalyticKnot} (np : ¬LiesInPlane K)
    (E : Event K) {i : ℝ} (hi : i∈E.D.sites)
    (leftSimple : simpleClosure K E.a (E.D.cut i).1)
    (rightSimple : simpleClosure K (E.D.cut i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut i).1) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve (E.D.cut i).2) (K.curve E.b) '' Icc 0 1) T)
    (rooms : ∀ j∈E.D.sites, j≠i → E.D.room j⊆T) :
    ∀ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E i), ∀ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G →
      ∃ H : Space ≃ₜ Space, (∀ x∈T, H x=x) ∧
        (∀ J : Finset ℝ, J ⊆ E.D.earlierSites i →
          H '' multiShortcut K E.a (E.D.cut i).1 J E.D.cut =
            multiShortcut K z.1.1 z.1.2 J E.D.cut) ∧
        (∀ F : Finset ℝ, F ⊆ E.D.laterSites i →
          H '' multiShortcut K (E.D.cut i).2 E.b F E.D.cut =
            multiShortcut K z.2.1 z.2.2 F E.D.cut) := by
  have Lb : E.L<E.b := E.times.2.1.trans E.times.2.2.1
  obtain ⟨al,li,ir,rL⟩ := E.D.order i hi
  have short : E.b<E.a+1 := E.times.2.2.2.1.trans
    (E.times.2.2.2.2.1.trans E.times.2.2.2.2.2)
  have localLeft : ∀ j∈E.D.earlierSites i,
      cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j) ⊆ T := by
    intro j hj
    obtain ⟨jD,ji⟩ := Finset.mem_filter.mp hj
    exact (union_subset (E.D.localArc j jD) (E.D.localEdge j jD)).trans (rooms j jD ji.ne)
  have localRight : ∀ j∈E.D.laterSites i,
      cutArc K (E.D.cut j) ∪ cutEdge K (E.D.cut j) ⊆ T := by
    intro j hj
    obtain ⟨jD,ij⟩ := Finset.mem_filter.mp hj
    exact (union_subset (E.D.localArc j jD) (E.D.localEdge j jD)).trans (rooms j jD ij.ne')
  exact paired_edited_closures_persistence np al (li.trans ir) (rL.trans Lb) short
    leftSimple rightSimple apart closedT leftClear rightClear
    (E.D.earlierSites i) (E.D.laterSites i) E.D.cut
    (E.D.earlierSites_cut_bounds hi) (E.D.laterSites_cut_bounds hi Lb.le) localLeft localRight

theorem event_mark_spectator_splittings {K : AnalyticKnot} (np : ¬LiesInPlane K)
    (E : Event K) {i : ℝ} (hi : i∈E.D.sites)
    (leftSimple : simpleClosure K E.a (E.D.cut i).1)
    (rightSimple : simpleClosure K (E.D.cut i).2 E.b)
    (apart : Disjoint (closedArc K E.a (E.D.cut i).1) (closedArc K (E.D.cut i).2 E.b))
    {T : Set Space} (closedT : IsClosed T)
    (leftClear : Disjoint (edge (K.curve E.a) (K.curve (E.D.cut i).1) '' Icc 0 1) T)
    (rightClear : Disjoint (edge (K.curve (E.D.cut i).2) (K.curve E.b) '' Icc 0 1) T)
    (rooms : ∀ j∈E.D.sites, j≠i → E.D.room j⊆T)
    (frequent : ∃ᶠ z : Marks in 𝓝 (PhysicalWall.eventMarks E i),
      (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
        PhysicalWall.EverySpectatorEditSplits K i E z) :
    PhysicalWall.EverySpectatorEditSplits K i E (PhysicalWall.eventMarks E i) := by
  have near := event_mark_protected_motion np E hi leftSimple rightSimple apart
    closedT leftClear rightClear rooms
  obtain ⟨z,⟨⟨G,cut⟩,split⟩,motion⟩ := (frequent.and_eventually near).exists
  obtain ⟨H,_,left,right⟩ := motion G cut
  intro F J f j
  have Fsub : F⊆E.D.laterSites i := fun k hk => Finset.mem_filter.mpr (f k hk)
  have Jsub : J⊆E.D.earlierSites i := fun k hk => Finset.mem_filter.mpr (j k hk)
  obtain ⟨Q,R,positive,inside,outside⟩ := split F J f j
  refine ⟨H.trans Q,R,positive,?_,?_⟩
  · intro x hx
    exact inside ((right F Fsub) ▸ mem_image_of_mem H hx)
  · intro x hx
    exact outside ((left J Jsub) ▸ mem_image_of_mem H hx)

theorem pulled_back_sphere_fixed_on_rooms (H Q : Space ≃ₜ Space) {T : Set Space}
    (fixed : ∀ x∈T,H x=x) : ∀ x∈T,(H.trans Q) x=Q x := by
  intro x hx
  change Q (H x)=Q x
  rw [fixed x hx]

end
end Trefoil.FocusCases
