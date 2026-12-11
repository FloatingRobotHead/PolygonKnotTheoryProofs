import TrexagonCompat
import TransferProgress
import AlignedSpectatorClearance

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section

theorem disjoint_near_shift {S T : Set Space} (hs : IsClosed S) (ht : IsCompact T)
    (apart : Disjoint S T) (M : Space) : ∀ᶠ t in 𝓝 (0:ℝ), Disjoint S (shifted M t '' T) := by
  have c : Continuous (fun q : ℝ × Space => shifted M q.1 q.2) := by unfold shifted; fun_prop
  have away : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y∈T, shifted M t y∈Sᶜ := by
    apply ht.eventually_forall_of_forall_eventually
    intro y hy
    apply c.continuousAt.eventually (hs.isOpen_compl.mem_nhds ?_)
    simpa [shifted] using! (show y∉S from fun h => Set.disjoint_left.mp apart h hy)
  filter_upwards [away] with t good
  apply Set.disjoint_left.mpr
  rintro _ h ⟨y,hy,rfl⟩
  exact good y hy h

theorem restore_displaced_hits {S T B C S' T' : Set Space} (M : Space)
    (s : IsCompact S) (t : IsCompact T) (b : IsCompact B) (c : IsCompact C)
    (orig : Disjoint S T) (moving : S' ⊆ S∪B) (stationary : T' ⊆ T∪C)
    (early : Disjoint (radial B) (T∪C)) (late : Disjoint (radial S) C)
    (sc : IsCompact S') (tc : IsCompact T') (sn : S'.Nonempty)
    (apart : Disjoint S' T') (linked : ¬SphereSeparated S' T') :
    ∃ δ>0, ∀ ε∈Ioo (0:ℝ) δ, Disjoint S (shifted M ε '' T) ∧
      ∃ r∈Icc (0:ℝ) 1, ∃ x∈S, ∃ y∈T, r • x=shifted M ε y := by
  obtain ⟨d,dp,hit⟩ := displaced_radial_hit sc tc sn apart linked M
  have safe := (disjoint_near_shift s.isClosed t orig M).and
    ((disjoint_near_shift (radial_compact b).isClosed (t.union c) early M).and
      (disjoint_near_shift (radial_compact s).isClosed c late M))
  obtain ⟨δ,δp,near⟩ := Metric.mem_nhds_iff.mp safe
  refine ⟨min d δ,lt_min dp δp,?_⟩
  intro ε he
  obtain ⟨ds,de,dl⟩ := near (show ε∈ball (0:ℝ) δ by
    simpa [Real.dist_eq,abs_of_pos he.1] using! he.2.trans_le (min_le_right d δ))
  obtain ⟨r,hr,x,hx,y,hy,eq⟩ := hit ε ⟨he.1,he.2.trans_le (min_le_left d δ)⟩
  have hy' := stationary hy
  have xs : x∈S := by
    rcases moving hx with h|bx
    · exact h
    · exact (Set.disjoint_left.mp de ⟨(r,x),⟨hr,bx⟩,rfl⟩ ⟨y,hy',eq.symm⟩).elim
  have yt : y∈T := by
    rcases hy' with h|cy
    · exact h
    · exact (Set.disjoint_left.mp dl ⟨(r,x),⟨hr,xs⟩,rfl⟩ ⟨y,cy,eq.symm⟩).elim
  exact ⟨ds,r,hr,x,xs,y,yt,eq⟩

private theorem translated_sweep (a : Space) (U : Set Space) :
    radial ((Homeomorph.subRight a) '' U) ⊆ (Homeomorph.subRight a) '' AlignedCut.sweep a U := by
  rintro _ ⟨⟨r,_⟩,⟨hr,⟨x,hx,rfl⟩⟩,rfl⟩
  refine ⟨_,⟨r,hr,x,hx,rfl⟩,?_⟩
  change (1-r) • a+r • x-a=r • (x-a)
  module

theorem compact_source_loop (K : AnalyticKnot) (a l : ℝ) : IsCompact (closedArc K a l) :=
  (isCompact_Icc.image (K.analytic.contDiff (n:=1)).continuous).union
    (isCompact_Icc.image (show Continuous (edge (K.curve l) (K.curve a)) by unfold edge; fun_prop))

theorem restored_extraction {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (P : PrivateCut K a l r b G) {B C S' T' : Set Space}
    (bC : IsCompact B) (cC : IsCompact C)
    (moving : S' ⊆ closedArc K a l∪B) (stationary : T' ⊆ closedArc K r b∪C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C)
    (sc : IsCompact S') (tc : IsCompact T') (sn : S'.Nonempty)
    (apart : Disjoint S' T') (linked : ¬SphereSeparated S' T') :
    SideHit K a l r b ∨ ∃ δ∈Ioc (0:ℝ) 1, ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε := by
  let H := Homeomorph.subRight (K.curve a)
  let S := closedArc K a l
  let T := closedArc K r b
  have mc : H '' S' ⊆ H '' S ∪ H '' B := by rw [←image_union]; exact image_mono moving
  have st : H '' T' ⊆ H '' T ∪ H '' C := by rw [←image_union]; exact image_mono stationary
  have ec : Disjoint (radial (H '' B)) (H '' T ∪ H '' C) := by
    rw [←image_union]
    exact ((disjoint_image_iff H.injective).mpr early).mono_left (translated_sweep _ _)
  have lc : Disjoint (radial (H '' S)) (H '' C) :=
    ((disjoint_image_iff H.injective).mpr late).mono_left (translated_sweep _ _)
  have ns : ¬SphereSeparated (H '' S') (H '' T') := by
    rintro ⟨D,r,rp,in₁,out₂⟩
    exact linked ⟨H.trans D,r,rp,fun x hx => in₁ (mem_image_of_mem _ hx),fun x hx => out₂ (mem_image_of_mem _ hx)⟩
  apply extraction_of_displaced_hits P.order.1 P.order.2.2.1
  exact restore_displaced_hits _
    ((compact_source_loop K a l).image H.continuous) ((compact_source_loop K r b).image H.continuous)
    (bC.image H.continuous) (cC.image H.continuous) ((disjoint_image_iff H.injective).mpr P.disjointLoops)
    mc st ec lc (sc.image H.continuous) (tc.image H.continuous) (sn.image H)
    ((disjoint_image_iff H.injective).mpr apart) ns

private theorem edited_loop_properties (K : AnalyticKnot) (a b : ℝ) (F : Finset ℝ)
    (cuts : ℝ → ℝ × ℝ) (B : Set Space) (inside : ∀ i ∈ F, cutEdge K (cuts i) ⊆ B) :
    IsCompact (multiShortcut K a b F cuts) ∧ (multiShortcut K a b F cuts).Nonempty ∧
      multiShortcut K a b F cuts ⊆ closedArc K a b ∪ B := by
  have c := (K.analytic.contDiff (n:=1)).continuous
  have kept : IsCompact {x∈Icc a b | ∀ i∈F, x∉Ioo (cuts i).1 (cuts i).2} := by
    have eq : {x∈Icc a b | ∀ i∈F, x∉Ioo (cuts i).1 (cuts i).2} =
        Icc a b ∩ ⋂ i∈F, (Ioo (cuts i).1 (cuts i).2)ᶜ := by ext; simp
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_biInter (fun _ _ => isOpen_Ioo.isClosed_compl))
  have ec (x y : Space) : IsCompact (edge x y '' Icc 0 1) :=
    isCompact_Icc.image (show Continuous (edge x y) by unfold edge; fun_prop)
  refine ⟨((kept.image c).union (ec _ _)).union (F.finite_toSet.isCompact_biUnion (fun _ _ => ec _ _)),
    ⟨K.curve b,Or.inl (Or.inr ⟨0,by simp,by simp [edge]⟩)⟩,?_⟩
  rintro x ((⟨u,hu,rfl⟩|ret)|edit)
  · exact Or.inl (Or.inl ⟨u,hu.1,rfl⟩)
  · exact Or.inl (Or.inr ret)
  · obtain ⟨i,hi,here⟩ := mem_iUnion₂.mp edit
    exact Or.inr (inside i hi here)

private theorem in_own_sweep (o : Space) (S : Set Space) : S ⊆ AlignedCut.sweep o S := by
  intro x hx
  exact ⟨1,by simp,x,hx,by simp⟩

theorem restored_resolved_spectators {K : AnalyticKnot} {a l r b anchor L R : ℝ}
    {G : GoodCut K} (P : PrivateCut K a l r b G) (D : ResolvedSweep K anchor L R)
    (F J : Finset ℝ) (useF : F⊆D.sites) (useJ : J⊆D.sites)
    {B C : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (boundF : ∀ i∈F, D.room i ⊆ B) (boundJ : ∀ i∈J,D.room i ⊆ C)
    (early : Disjoint (AlignedCut.sweep (K.curve a) B) (closedArc K r b ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a l)) C)
    (linked : ¬SphereSeparated (multiShortcut K a l F D.cut) (multiShortcut K r b J D.cut)) :
    SideHit K a l r b ∨ ∃ δ∈Ioc (0:ℝ) 1, ∀ ε∈Ioo (0:ℝ) δ, CurvedHit K a l r b ε := by
  obtain ⟨sc,sn,moving⟩ := edited_loop_properties K a l F D.cut B (fun i hi =>
    (D.localEdge i (useF hi)).trans (boundF i hi))
  obtain ⟨tc,_,stationary⟩ := edited_loop_properties K r b J D.cut C (fun i hi =>
    (D.localEdge i (useJ hi)).trans (boundJ i hi))
  have bc := early.mono_left (in_own_sweep _ _)
  have lc := late.mono_left (in_own_sweep _ _)
  have apart := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨P.disjointLoops,lc⟩,bc⟩
  exact restored_extraction P bC cC moving stationary early late sc tc sn (apart.mono moving stationary) linked

private theorem compact_site_balls {F : Set Space} (fin : F.Finite) (ε : ℝ) : IsCompact (AlignedCut.balls ε F) := by
  have eq : AlignedCut.balls ε F = ⋃ x ∈ F, closedBall x ε := by
    ext z
    simp [AlignedCut.balls]
  rw [eq]
  exact fin.isCompact_biUnion (fun _ _ => isCompact_closedBall ..)

theorem aligned_spectator_extraction {f : ℝ → Space} (hf : Continuous f) {d : Space}
    (height : Space →ₗ[ℝ] ℝ) (hd : 0 < height d)
    (support : ∀ u ∈ Icc (0:ℝ) 1, height (f u) ≤ height d)
    (order : Aligned f d) {cut p : ℝ}
    (hc : cut ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (hit : f cut=p • d)
    (early late : Finset ℝ) (he : ∀ x∈early,x∈Ico 0 p) (hl : ∀ x∈late,x∈Ioc p 1) :
    ∃ ε>0, ∀ {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K} (_ : PrivateCut K a l r b G),
      ‖K.curve a‖≤ε → closedArc K a l ⊆ AlignedCut.balls ε (leftLoop f d cut p) →
      closedArc K r b ⊆ AlignedCut.balls ε (rightLoop f d cut p) →
      ∀ S' T' : Set Space,
      S' ⊆ closedArc K a l ∪ AlignedCut.balls ε ((fun x : ℝ => x • d) '' (early:Set ℝ)) →
      T' ⊆ closedArc K r b ∪ AlignedCut.balls ε ((fun x : ℝ => x • d) '' (late:Set ℝ)) →
      IsCompact S' → IsCompact T' → S'.Nonempty → Disjoint S' T' → ¬SphereSeparated S' T' →
      SideHit K a l r b ∨ ∃ δ∈Ioc (0:ℝ) 1, ∀ t∈Ioo (0:ℝ) δ, CurvedHit K a l r b t := by
  obtain ⟨ε,pos,clear⟩ := AlignedCut.simultaneous_spectator_clearance hf height hd support order hc hp hit early late he hl
  refine ⟨ε,pos,?_⟩
  intro K a l r b G P center left right S' T' moving stationary sc tc sn apart ns
  obtain ⟨ec,lc⟩ := clear _ _ _ center left right
  exact restored_extraction P (compact_site_balls (early.finite_toSet.image _) _)
    (compact_site_balls (late.finite_toSet.image _) _) moving stationary ec lc sc tc sn apart ns

end
end Trefoil.OneHole.Extraction
