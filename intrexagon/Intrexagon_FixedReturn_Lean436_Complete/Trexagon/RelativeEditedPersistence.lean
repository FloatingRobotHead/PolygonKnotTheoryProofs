import TrexagonCompat
import LoopPersistence
import RestoreSpectators

namespace Trefoil.OneHole.Extraction
open Set Metric Filter EndpointBall
open scoped Topology
open private flip_edge from LoopPersistence
noncomputable section

theorem closed_arc_relative_persistence_fixing_chord_clear (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b : ℝ}
    (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b) {T : Set Space}
    (closedT : IsClosed T) (apart : Disjoint (edge (K.curve b) (K.curve a) '' Icc (0:ℝ) 1) T) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space, (∀ x∈T,H x=x) ∧ H '' closedArc K a b=closedArc K p.1 p.2 := by
  let A := K.curve a
  let B := K.curve b
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have ne : A≠B := (curve_distinct_short K ab span).symm
  have da : A∉T := Set.disjoint_left.mp apart (⟨1,by simp,by simp [A,edge]⟩)
  have db : B∉T := Set.disjoint_left.mp apart (⟨0,by simp,by simp [B,edge]⟩)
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
    · apply Set.disjoint_left.mp apart _ inT
      exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,flip_edge A B u⟩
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

noncomputable def spectatorSupport (K : AnalyticKnot) (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ) : Set Space :=
  ⋃ i∈(F:Set ℝ), cutArc K (cuts i) ∪ cutEdge K (cuts i)

noncomputable def removedSource (K : AnalyticKnot) (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ) : Set Space :=
  ⋃ i∈(F:Set ℝ), K.curve '' Ioo (cuts i).1 (cuts i).2

noncomputable def installedChords (K : AnalyticKnot) (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ) : Set Space :=
  ⋃ i∈(F:Set ℝ), cutEdge K (cuts i)

theorem spectatorSupport_compact (K : AnalyticKnot) (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ) :
    IsCompact (spectatorSupport K F cuts) := by
  apply F.finite_toSet.isCompact_biUnion
  intro i _
  apply IsCompact.union
  · exact isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous
  · exact isCompact_Icc.image (by unfold edge; fun_prop)

private theorem curve_injOn_short (K : AnalyticKnot) {a b : ℝ} (span : b<a+1) :
    InjOn K.curve (Icc a b) := by
  intro x hx y hy same
  rcases lt_trichotomy x y with less|equal|greater
  · exact ((curve_distinct_short K less (by linarith [hy.2,hx.1])) same.symm).elim
  · exact equal
  · exact ((curve_distinct_short K greater (by linarith [hx.2,hy.1])) same).elim

theorem multiShortcut_as_deletion (K : AnalyticKnot) {a b : ℝ}
    (span : b<a+1) (simple : simpleClosure K a b) (F : Finset ℝ)
    (cuts : ℝ → ℝ × ℝ)
    (inside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<b) :
    multiShortcut K a b F cuts =
      (closedArc K a b \ removedSource K F cuts) ∪ installedChords K F cuts := by
  have injective := curve_injOn_short K span
  have closure_clear : Disjoint (returnEdge K a b) (removedSource K F cuts) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ source
    obtain ⟨i,hi,s,hs,eq⟩ := mem_iUnion₂.mp source
    have actual : s∈Ioo a b := ⟨(inside i hi).1.trans hs.1,hs.2.trans (inside i hi).2⟩
    rcases hu.1.eq_or_lt with zero|positive
    · have eq' : K.curve s=K.curve b := by simpa [←zero,edge] using! eq
      exact curve_distinct_short K actual.2 (by linarith [actual.1]) eq'.symm
    rcases hu.2.eq_or_lt with one|upper
    · have eq' : K.curve s=K.curve a := by simpa [one,edge] using! eq
      exact curve_distinct_short K actual.1 (by linarith [actual.2]) eq'
    exact Set.disjoint_left.mp simple ⟨u,⟨positive,upper⟩,rfl⟩
      ⟨s,Ioo_subset_Icc_self actual,eq⟩
  ext x
  constructor
  · rintro ((⟨s,⟨hs,kept⟩,rfl⟩|ret)|chords)
    · refine Or.inl ⟨Or.inl ⟨s,hs,rfl⟩,?_⟩
      intro cut
      obtain ⟨i,hi,u,hu,same⟩ := mem_iUnion₂.mp cut
      have ui : u∈Icc a b :=
        ⟨((inside i hi).1.trans hu.1).le,(hu.2.trans (inside i hi).2).le⟩
      have eq : u=s := injective ui hs same
      exact kept i hi (eq ▸ hu)
    · exact Or.inl ⟨Or.inr ret,Set.disjoint_left.mp closure_clear ret⟩
    · exact Or.inr chords
  · rintro (⟨original,notRemoved⟩|chords)
    · rcases original with ⟨s,hs,rfl⟩|ret
      · refine Or.inl (Or.inl ⟨s,⟨hs,?_⟩,rfl⟩)
        intro i hi inside
        exact notRemoved (mem_iUnion₂.mpr ⟨i,hi,s,inside,rfl⟩)
      · exact Or.inl (Or.inr ret)
    · exact Or.inr chords

private theorem fixed_image_of_subset {H : Space ≃ₜ Space} {S T : Set Space}
    (fixed : ∀ x∈T,H x=x) (within : S⊆T) : H '' S=S := by
  simpa using! (image_congr (f:=⇑H) (g:=id) (fun x hx => fixed x (within hx)))

theorem multiShortcut_relative_persistence (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a b : ℝ} (ab : a<b) (span : b<a+1) (simple : simpleClosure K a b)
    (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (inside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<b)
    {T : Set Space} (closedT : IsClosed T)
    (clear : Disjoint (returnEdge K a b) (T ∪ spectatorSupport K F cuts)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), simpleClosure K p.1 p.2 →
      ∃ H : Space ≃ₜ Space,
        (∀ x∈T ∪ spectatorSupport K F cuts,H x=x) ∧
        H '' multiShortcut K a b F cuts=multiShortcut K p.1 p.2 F cuts := by
  have source := closed_arc_relative_persistence_fixing_chord_clear K np ab span simple
    (closedT.union (spectatorSupport_compact K F cuts).isClosed) clear
  have nearInside : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      ∀ i∈F,p.1<(cuts i).1 ∧ (cuts i).2<p.2 := by
    apply (eventually_all_finite F.finite_toSet).mpr
    intro i hi
    exact ((continuous_fst.continuousAt (x:=(a,b))).eventually_lt_const (inside i hi).1).and
      ((continuous_snd.continuousAt (x:=(a,b))).eventually_const_lt (inside i hi).2)
  have nearSpan : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),p.2<p.1+1 :=
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const)).mem_nhds span
  filter_upwards [source,nearInside,nearSpan] with p transport inside' span'
  intro simple'
  obtain ⟨H,fixed,maps⟩ := transport simple'
  refine ⟨H,fixed,?_⟩
  rw [multiShortcut_as_deletion K span simple F cuts inside,
    multiShortcut_as_deletion K span' simple' F cuts inside',image_union,
    image_diff H.injective,maps]
  have removed : H '' removedSource K F cuts = removedSource K F cuts := by
    apply fixed_image_of_subset fixed
    rintro _ source
    obtain ⟨i,hi,s,hs,rfl⟩ := mem_iUnion₂.mp source
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,Or.inl ⟨s,Ioo_subset_Icc_self hs,rfl⟩⟩)
  have installed : H '' installedChords K F cuts=installedChords K F cuts := by
    apply fixed_image_of_subset fixed
    intro x hx
    obtain ⟨i,hi,edge⟩ := mem_iUnion₂.mp hx
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi,Or.inr edge⟩)
  rw [removed,installed]

private theorem multiShortcut_subset_support (K : AnalyticKnot) (a b : ℝ)
    (F : Finset ℝ) (cuts : ℝ → ℝ × ℝ) :
    multiShortcut K a b F cuts ⊆ closedArc K a b ∪ installedChords K F cuts := by
  rintro x ((⟨s,hs,rfl⟩|chord)|installed)
  · exact Or.inl (Or.inl ⟨s,hs.1,rfl⟩)
  · exact Or.inl (Or.inr chord)
  · exact Or.inr installed

private theorem installedChords_compact (K : AnalyticKnot) (F : Finset ℝ)
    (cuts : ℝ → ℝ × ℝ) : IsCompact (installedChords K F cuts) := by
  apply F.finite_toSet.isCompact_biUnion
  intro i _
  exact isCompact_Icc.image (by unfold edge; fun_prop)

theorem nearby_simple_edited_pairs_nonsplit (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a l r b : ℝ} (al : a<l) (spanFirst : l<a+1) (rb : r<b) (spanSecond : b<r+1)
    (firstSimple : simpleClosure K a l) (secondSimple : simpleClosure K r b)
    (F J : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (firstInside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<l)
    (secondInside : ∀ i∈J, r<(cuts i).1 ∧ (cuts i).2<b)
    (firstClear : Disjoint (returnEdge K a l) (spectatorSupport K F cuts))
    (secondClear : Disjoint (returnEdge K r b) (spectatorSupport K J cuts))
    (apart : Disjoint (closedArc K a l ∪ installedChords K F cuts)
      (closedArc K r b ∪ installedChords K J cuts))
    (nonsplit : ¬SphereSeparated (multiShortcut K a l F cuts) (multiShortcut K r b J cuts)) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 →
      simpleClosure K p.2.1 p.2.2 →
      ¬SphereSeparated (multiShortcut K p.1.1 p.1.2 F cuts)
        (multiShortcut K p.2.1 p.2.2 J cuts) := by
  obtain ⟨U,V,ou,ov,intoU,intoV,uv⟩ := normal_separation
    ((compact_source_loop K a l).union (installedChords_compact K F cuts)).isClosed
    ((compact_source_loop K r b).union (installedChords_compact K J cuts)).isClosed apart
  have clearFirst : Disjoint (returnEdge K a l) (Uᶜ ∪ spectatorSupport K F cuts) := by
    apply disjoint_union_right.mpr
    exact ⟨Set.disjoint_left.mpr (fun x hx outside => outside (intoU (Or.inl (Or.inr hx)))),firstClear⟩
  have clearSecond : Disjoint (returnEdge K r b) (Vᶜ ∪ spectatorSupport K J cuts) := by
    apply disjoint_union_right.mpr
    exact ⟨Set.disjoint_left.mpr (fun x hx outside => outside (intoV (Or.inl (Or.inr hx)))),secondClear⟩
  have first := multiShortcut_relative_persistence K np al spanFirst firstSimple F cuts firstInside
    ou.isClosed_compl clearFirst
  have second := multiShortcut_relative_persistence K np rb spanSecond secondSimple J cuts secondInside
    ov.isClosed_compl clearSecond
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) first,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) second] with p left right
  intro simpleLeft simpleRight sep
  obtain ⟨H,fixedH,imageH⟩ := left simpleLeft
  obtain ⟨G,fixedG,imageG⟩ := right simpleRight
  have firstIn : multiShortcut K a l F cuts ⊆ U :=
    (multiShortcut_subset_support K a l F cuts).trans intoU
  have secondIn : multiShortcut K r b J cuts ⊆ V :=
    (multiShortcut_subset_support K r b J cuts).trans intoV
  obtain ⟨D,ρ,ρp,inFirst,outSecond⟩ := sep
  apply nonsplit
  refine ⟨(H.trans G).trans D,ρ,ρp,?_,?_⟩
  · intro x hx
    have imageIn : H x∈U := by
      by_contra out
      have same : H x=x := H.injective (fixedH _ (Or.inl out))
      exact out (same.symm ▸ firstIn hx)
    change D (G (H x))∈_
    rw [fixedG _ (Or.inl (Set.disjoint_left.mp uv imageIn))]
    exact inFirst (imageH ▸ mem_image_of_mem _ hx)
  · intro x hx
    change D (G (H x))∈_
    rw [fixedH _ (Or.inl (Set.disjoint_left.mp uv.symm (secondIn hx)))]
    exact outSecond (imageG ▸ mem_image_of_mem _ hx)

theorem edited_pair_split_of_frequent_private_cuts (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a l r b : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (firstSimple : simpleClosure K a l) (secondSimple : simpleClosure K r b)
    (F J : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (firstInside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<l)
    (secondInside : ∀ i∈J, r<(cuts i).1 ∧ (cuts i).2<b)
    (firstClear : Disjoint (returnEdge K a l) (spectatorSupport K F cuts))
    (secondClear : Disjoint (returnEdge K r b) (spectatorSupport K J cuts))
    (apart : Disjoint (closedArc K a l ∪ installedChords K F cuts)
      (closedArc K r b ∪ installedChords K J cuts))
    (nearby : ∃ᶠ p : Marks in 𝓝 ((a,l),(r,b)),
      (∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧
      SphereSeparated (multiShortcut K p.1.1 p.1.2 F cuts)
        (multiShortcut K p.2.1 p.2.2 J cuts)) :
    SphereSeparated (multiShortcut K a l F cuts) (multiShortcut K r b J cuts) := by
  by_contra notSplit
  have persistent := nearby_simple_edited_pairs_nonsplit K np al (by linarith) rb (by linarith) firstSimple secondSimple
    F J cuts firstInside secondInside firstClear secondClear apart notSplit
  obtain ⟨p,⟨⟨G,cut⟩,split⟩,no⟩ := (nearby.and_eventually persistent).exists
  exact no cut.firstSimple cut.secondSimple split

theorem edited_pair_split_of_frequent_private_cuts_reversed (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a l r b : ℝ} (al : a<l) (lr : l<r) (rb : r<b) (span : b<a+1)
    (firstSimple : simpleClosure K a l) (secondSimple : simpleClosure K r b)
    (F J : Finset ℝ) (cuts : ℝ → ℝ × ℝ)
    (firstInside : ∀ i∈F, a<(cuts i).1 ∧ (cuts i).2<l)
    (secondInside : ∀ i∈J, r<(cuts i).1 ∧ (cuts i).2<b)
    (firstClear : Disjoint (returnEdge K a l) (spectatorSupport K F cuts))
    (secondClear : Disjoint (returnEdge K r b) (spectatorSupport K J cuts))
    (apart : Disjoint (closedArc K a l ∪ installedChords K F cuts)
      (closedArc K r b ∪ installedChords K J cuts))
    (nearby : ∃ᶠ p : Marks in 𝓝 ((a,l),(r,b)),
      (∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G) ∧
      SphereSeparated (multiShortcut K p.2.1 p.2.2 J cuts)
        (multiShortcut K p.1.1 p.1.2 F cuts)) :
    SphereSeparated (multiShortcut K r b J cuts) (multiShortcut K a l F cuts) := by
  by_contra notSplit
  have persistent := nearby_simple_edited_pairs_nonsplit K np rb (by linarith) al (by linarith)
    secondSimple firstSimple J F cuts secondInside firstInside secondClear firstClear apart.symm notSplit
  have swap : Continuous (fun p : Marks => (p.2,p.1)) :=
    continuous_snd.prodMk continuous_fst
  have atOriginal := (swap.continuousAt (x:=((a,l),(r,b)))).eventually persistent
  obtain ⟨p,⟨⟨G,cut⟩,split⟩,no⟩ := (nearby.and_eventually atOriginal).exists
  exact no cut.secondSimple cut.firstSimple split

end
end Trefoil.OneHole.Extraction
