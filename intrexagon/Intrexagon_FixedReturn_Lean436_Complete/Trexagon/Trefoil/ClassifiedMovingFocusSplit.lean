import TrexagonCompat
import Trefoil.AlignedExactFocusSplit
import Trefoil.FocalPhysicalBranches
import RegularDevelopableAffine

namespace Trefoil.OneHole.Extraction.RegressionHit
open Set Filter Metric Cone FocusCases OneHole Tangle PhysicalWall
open scoped Topology
open private inverted_of_unaligned from PhysicalWallTransition
noncomputable section

variable {K : AnalyticKnot} {a t i : ℝ} {D : ContactRuling K a t}

noncomputable def RecurringSplitLoss (K : AnalyticKnot) (a t : ℝ) : Prop :=
  ∃ j∈physicalSites K a t, ∀ ρ>0, ∃ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
    LocalizedLoss K a t j ρ E ∧ C.i=j ∧ ExactPrivateCuts E.D ∧
    SphereSeparated (C.componentTrace E.b true) (C.componentTrace E.b false) ∧
    ∃ (Q : Space ≃ₜ Space) (r l u : ℝ), 0<r ∧ l∈Ioo E.p E.b ∧ u∈Ioo E.b E.q ∧
      IsUnknot (E.D.family l) ∧ ¬IsUnknot (E.D.family u) ∧
      ∀ s∈({l,u}:Set ℝ), MapsTo Q (C.componentTrace s true) (ball 0 r) ∧
        MapsTo Q (C.componentTrace s false) (closedBall 0 r)ᶜ ∧
        bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          C.componentTrace s false ∪ C.componentTrace s true

theorem recurring_of_aligned (D : ContactRuling K a t) (ha : a∈Ico (0:ℝ) 1)
    (ex : Exposed K a) (good : GoodPlaneAnchor K a)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (loss : LossAtAllScales K a t i) (aligned : Aligned (source K a t) (axis K a t)) :
    RecurringSplitLoss K a t := by
  obtain ⟨j,site,all⟩ := aligned_exact_physical_split D ha ex good kn nh loss aligned
  refine ⟨j,site,?_⟩
  intro ρ pos
  obtain ⟨E,C,loc,active,cuts,split⟩ := all ρ pos
  exact ⟨E,C,loc,active,cuts,split,C.same_sphere_on_both_resolutions_label true split⟩

private theorem at_focus (G : RegressionHit D.tracking) {s : ℝ} (hs : s∈Ioo a t)
    (span : t<a+1) (same : K.curve s=K.curve G.u) : s=G.u := by
  rcases lt_trichotomy s G.u with less|eq|more
  · exact False.elim (curve_distinct_short K less (by linarith [G.inTurn.2,hs.1]) same.symm)
  · exact eq
  · exact False.elim (curve_distinct_short K more (by linarith [G.inTurn.1,hs.2]) same)

theorem regular_of_unretained (G : RegressionHit D.tracking) (ex : Exposed K a)
    (turn : t∈Ioo a (a+1)) (terminal : G.u≠t) (absent : G.u∉physicalSites K a t) :
    Nonempty (RegularDevelopableGeometry (affineKnot K G.chordFrame) a t G.z (-1) 2) := by
  let F := G.chordFrame
  let J := affineKnot K F
  have ap : J.curve a=0 := by
    have eq : J.curve a=toSpace (0,0,0) := by simpa [J,F,affineKnot,edge] using! G.chordFrame_edge 0
    rw [eq]; ext k; fin_cases k <;> rfl
  have tp : J.curve t=toSpace (1,0,0) := by simpa [J,F,affineKnot,edge] using! G.chordFrame_edge 1
  have coord (x : ℝ) : curvatureLevel G.z (-1) 2 x=G.z := by unfold curvatureLevel; ring
  obtain ⟨H,_,germs⟩ := G.chordFrame_germs D
  have off (s x : ℝ) (hs : s∈Ioo a t) (hx : x∈Ioo (0:ℝ) 1)
      (hit : J.curve s=toSpace (x,0,0)) : x≠G.z := by
    intro eq
    have orig : K.curve s=edge (K.curve a) (K.curve t) x :=
      F.injective (hit.trans (G.chordFrame_edge x).symm)
    have same : s=G.u := G.at_focus hs turn.2 (by rw [orig,eq,G.onLine])
    exact absent (same ▸ (show s∈physicalSites K a t from ⟨hs,x,hx,orig⟩))
  have nz := (G.terminal_iff_fraction_one D turn).not.mp terminal
  obtain ⟨T⟩ := germs t 1 tp (Ne.symm nz)
  refine ⟨⟨ap,by norm_num,(G.positive_fraction D ex).ne',by intro e; apply nz; linarith,
    by rw [coord]; exact T,?_,?_⟩⟩
  · intro s hs x hx hit
    rw [coord]
    exact germs s x hit (off s x hs hx hit)
  · intro s hs
    obtain ⟨x,hx,point⟩ := hs.2
    have v : J.curve s=toSpace (x,0,0) := by
      change (affineKnot K F).curve s=_
      rw [point]
      change edge (F (K.curve a)) (F (K.curve t)) x=_
      rw [edge_affine_frame]
      exact G.chordFrame_edge x
    have level : J.curve s 0=x := congrArg (fun z : Space => z 0) v
    change G.z + -1*J.curve s 0≠0
    rw [level]
    intro e
    exact off s x hs.1 hx v (by linarith)

theorem unretained_excludes_loss (G : RegressionHit D.tracking)
    (ha : a∈Ico (0:ℝ) 1) (ex : Exposed K a) (turn : t∈Ioo a (a+1))
    (terminal : G.u≠t) (absent : G.u∉physicalSites K a t) :
    ¬LossAtAllScales K a t i := by
  obtain ⟨reg⟩ := G.regular_of_unretained ex turn terminal absent
  intro loss
  obtain ⟨E,h⟩ := loss 1 zero_lt_one
  exact reg.excludes_localized_loss_original G.chordFrame ha turn ex i 1 E h

theorem recurring_split_or_favorable_inversion (G : RegressionHit D.tracking)
    (ha : a∈Ico (0:ℝ) 1) (ex : Exposed K a) (good : GoodPlaneAnchor K a)
    (kn : ¬IsUnknot (range K.curve)) (nh : ¬HasTrefoilHexagon K)
    (loss : LossAtAllScales K a t i) :
    RecurringSplitLoss K a t ∨
      (G.u∈physicalSites K a t ∧ ∃ H : FocalHit (affineKnot K G.chordFrame) G.u G.z,
        0<H.vertical 0 ∧ Inverted (source K a t) (axis K a t)) := by
  classical
  have ht := loss.in_source_turn
  by_cases aligned : Aligned (source K a t) (axis K a t)
  · exact Or.inl (recurring_of_aligned D ha ex good kn nh loss aligned)
  by_cases terminal : G.u=t
  · exact False.elim (aligned (G.endpoint_alignment_original D terminal ha ht nh))
  by_cases site : G.u∈physicalSites K a t
  swap
  · exact False.elim (G.unretained_excludes_loss ha ex ht terminal site loss)
  obtain ⟨x,hx,hit⟩ := site.2
  have coord : x=G.z := by
    have h := congrArg G.chordFrame (hit.symm.trans G.onLine)
    rw [G.chordFrame_edge,G.chordFrame_edge] at h
    exact congrArg (fun v : Space => v 0) h
  have inner : G.z∈Ioo (0:ℝ) 1 := coord ▸ hx
  obtain ⟨⟨H⟩,⟨A⟩,all⟩ := G.chordFrame_germs D
  have term : (affineKnot K G.chordFrame).curve t=toSpace (1,0,0) := by
    simpa [edge] using! G.chordFrame_edge 1
  obtain ⟨T⟩ := all t 1 term inner.2.ne'
  rcases lt_or_gt_of_ne H.exits with adverse|favorable
  · let geom : FocalInteriorGeometry (affineKnot K G.chordFrame) a t G.u :=
      ⟨1,G.z,inner,site.1,A,T,H,adverse,fun s x _ _ ne pt => all s x pt ne⟩
    exact False.elim (aligned (geom.aligned_original ha ht nh))
  · exact Or.inr ⟨site,H,favorable,order_inversion aligned⟩
where
  order_inversion (h : ¬Aligned (source K a t) (axis K a t)) :
      Inverted (source K a t) (axis K a t) := by
    exact inverted_of_unaligned (sub_ne_zero.mpr D.distinct.symm) h

end
end Trefoil.OneHole.Extraction.RegressionHit
