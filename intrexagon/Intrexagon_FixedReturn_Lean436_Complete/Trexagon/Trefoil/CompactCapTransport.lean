import TrexagonCompat
import Trefoil.ArcReplacement

namespace Trefoil.Cap
open Set Metric Filter Topology
open scoped Topology
noncomputable section

theorem compact_cap_motion {S V U : Set Space} (compact : IsCompact S)
    {X Y : Space} (hx : X∈S) (hy : Y∈S) (p : Space →L[ℝ] ℝ)
    (order : p X<p Y) (inj : InjOn p S) (onto : p '' S=Icc (p X) (p Y))
    (cv : Convex ℝ V) (sub : S⊆V) (inU : V⊆U) (opened : IsOpen U) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time×Space => H z.1 z.2) ∧
      Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ τ x, x∉U ∨ p x∉Ioo (p X) (p Y) → H τ x=x) ∧
      H 1 '' S=segment ℝ X Y := by
  let I := Icc (p X) (p Y)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let h (s : S) : I := ⟨p s,by change p s∈Icc _ _; rw [←onto]; exact mem_image_of_mem p s.property⟩
  have sur : Function.Surjective h := by
    intro v
    obtain ⟨x,mx,eq⟩ := (show v.val∈p '' S from onto.symm ▸ v.property)
    exact ⟨⟨x,mx⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective h ⟨fun x y eq => Subtype.ext (inj x.property y.property (congrArg Subtype.val eq)),sur⟩
  have ce : Continuous e := (p.continuous.comp continuous_subtype_val).subtype_mk _
  let E := ce.homeoOfEquivCompactToT2
  let clip := projIcc (p X) (p Y) order.le
  let f (s : ℝ) : Space := (E.symm (clip s)).val
  have cf : Continuous f := continuous_subtype_val.comp (E.symm.continuous.comp (LipschitzWith.projIcc order.le).continuous)
  have inS (s : ℝ) : f s∈S := (E.symm (clip s)).property
  have height (s : ℝ) (hs : s∈I) : p (f s)=s := by
    have eq := congrArg Subtype.val (E.apply_symm_apply (clip s))
    exact eq.trans (congrArg Subtype.val (projIcc_of_mem _ hs))
  have span : f '' I=S := by
    apply Subset.antisymm (by rintro _ ⟨s,_,rfl⟩; exact inS s)
    intro x xS
    have m : p x∈I := by change p x∈Icc _ _; rw [←onto]; exact mem_image_of_mem p xS
    exact ⟨p x,m,inj (inS _) xS (height _ m)⟩
  have left : f (p X)=X := inj (inS _) hx (height _ ⟨le_rfl,order.le⟩)
  have right : f (p Y)=Y := inj (inS _) hy (height _ ⟨order.le,le_rfl⟩)
  obtain ⟨r,rp,small⟩ := compact.isBounded.subset_ball_lt 0 (0:Space)
  have apart : Disjoint (graphChordTrack f p (p X) (p Y)) Uᶜ := by
    apply disjoint_left.mpr
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ out
    apply out
    apply inU
    let w := (p (f u)-p (f (p X)))/(p (f (p Y))-p (f (p X)))
    have wmem : w∈Icc (0:ℝ) 1 := by
      dsimp [w]
      rw [left,right,height u hu]
      exact ⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr order.le),
        (div_le_one (sub_pos.mpr order)).mpr (sub_le_sub_right hu.2 _)⟩
    have inner : edge (f (p X)) (f (p Y)) w∈V :=
      cv (sub (inS _)) (sub (inS _)) (sub_nonneg.mpr wmem.2) wmem.1 (sub_add_cancel ..)
    exact cv (sub (inS _)) inner (sub_nonneg.mpr hv.2) hv.1 (sub_add_cancel ..)
  obtain ⟨H,hc,hi,h0,fix,img,_⟩ := replace_graph_marked_off_track f cf order p
    (fun u hu v hv lt => by change p (f u)<p (f v); rw [height _ hu,height _ hv]; exact lt)
    0 (4*r) (by positivity) (fun u _ => by
      rw [show 4*r/4=r by ring]; exact ball_subset_closedBall (small (inS u))) opened.isClosed_compl apart
  refine ⟨H,hc,hi,h0,?_,?_⟩
  · rintro τ x (out|outside)
    · exact fix τ x (Or.inr out)
    · by_cases low : p x≤p X
      · exact fix τ x (Or.inl (Or.inr (Or.inl (left.symm ▸ low))))
      · have high : p Y≤p x := le_of_not_gt (fun lt => outside ⟨lt_of_not_ge low,lt⟩)
        exact fix τ x (Or.inl (Or.inr (Or.inr (right.symm ▸ high))))
  · rw [←span]
    simpa only [left,right,segment_eq_image] using! img

theorem straighten_two_legs (L R : C(Time,Space)) (p : Space →L[ℝ] ℝ)
    (join : L 1=R 1) (mono : StrictMono (p ∘ L)) (anti : StrictAnti (p ∘ R))
    {V U : Set Space} (cv : Convex ℝ V) (left : range L⊆V) (right : range R⊆V)
    (inU : V⊆U) (opened : IsOpen U) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time×Space => H z.1 z.2) ∧
      Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ τ x, x∉U ∨ p x∉Ioo (p (L 0)) (p (R 0)) → H τ x=x) ∧
      H 1 '' (range L ∪ range R)=segment ℝ (L 0) (R 0) := by
  have mixed (s t : Time) (eq : p (L s)=p (R t)) : L s=R t := by
    have a : p (L s)≤p (L 1) := mono.monotone (show s≤(1:Time) from s.property.2)
    have b : p (R 1)≤p (R t) := anti.antitone (show t≤(1:Time) from t.property.2)
    have m := congrArg p join
    have ls : s=1 := mono.injective (show p (L s)=p (L 1) by linarith)
    have rt : t=1 := anti.injective (show p (R t)=p (R 1) by linarith)
    simpa only [ls,rt] using! join
  have inj : InjOn p (range L ∪ range R) := by
    rintro _ (⟨s,rfl⟩|⟨s,rfl⟩) _ (⟨t,rfl⟩|⟨t,rfl⟩) eq
    · exact congrArg L (mono.injective eq)
    · exact mixed s t eq
    · exact (mixed t s eq.symm).symm
    · exact congrArg R (anti.injective eq)
  have lr : p (L 0)<p (R 0) := (mono (show (0:Time)<1 from zero_lt_one)).trans
    (by simpa only [Function.comp_apply,join] using! anti (show (0:Time)<1 from zero_lt_one))
  have interval : p '' (range L ∪ range R)=Icc (p (L 0)) (p (R 0)) := by
    apply Subset.antisymm
    · rintro _ ⟨_,(⟨s,rfl⟩|⟨s,rfl⟩),rfl⟩
      · exact ⟨mono.monotone s.property.1,(mono.monotone (show s≤(1:Time) from s.property.2)).trans
          (by simpa only [Function.comp_apply,join] using! anti.antitone (show (0:Time)≤1 from zero_le_one))⟩
      · exact ⟨(show p (L 0)≤p (R 1) by rw [←join]; exact mono.monotone zero_le_one).trans
          (anti.antitone s.property.2),anti.antitone s.property.1⟩
    · have connected := IsPreconnected.union (L 1) (mem_range_self 1)
          (show L 1∈range R by rw [join]; exact mem_range_self 1)
          (isPreconnected_range L.continuous) (isPreconnected_range R.continuous)
      have conn := connected.image p p.continuous.continuousOn
      exact conn.ordConnected.out (mem_image_of_mem p (Or.inl (mem_range_self 0)))
        (mem_image_of_mem p (Or.inr (mem_range_self 0)))
  exact compact_cap_motion ((isCompact_range L.continuous).union (isCompact_range R.continuous))
    (Or.inl (mem_range_self 0)) (Or.inr (mem_range_self 0)) p lr inj interval cv (union_subset left right) inU opened

end
end Trefoil.Cap
