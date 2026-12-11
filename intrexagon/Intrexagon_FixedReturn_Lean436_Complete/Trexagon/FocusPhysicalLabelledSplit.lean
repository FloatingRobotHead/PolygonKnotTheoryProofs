import TrexagonCompat
import FocusPhysicalSplitTransfer

noncomputable section
namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology
local instance : Fact (0<(3:ℝ)) := ⟨by norm_num⟩

variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

theorem central_private_split_near_terminal_label (first : Bool)
    (split : SphereSeparated (C.centralPrivateTrace first) (C.centralPrivateTrace (!first))) :
    ∀ᶠ u in 𝓝 (1:ℝ),
      SphereSeparated (C.centralBalancedTrace u first) (C.centralBalancedTrace u (!first)) := by
  cases first
  · exact C.central_private_split_near_terminal split
  · have atOne : SphereSeparated (C.centralBalancedTrace 1 true) (C.centralBalancedTrace 1 false) := by
      simpa only [C.centralBalancedTrace_terminal] using! split
    exact OneHole.split_near_truncation
      (E.D.editedSource '' Icc (E.D.cut C.i).2 E.b)
      (E.D.editedSource '' Icc E.a (E.D.cut C.i).1)
      (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v)
      (K.curve E.b) (K.curve E.a)
      (K.curve (E.D.cut C.i).2) (K.curve (E.D.cut C.i).1) atOne

theorem central_smoothing_split_of_private_closures_label (first : Bool)
    (caps : ∀ (e : Bool) (t : Time), C.endCap E.b (face e) t =
      edge (E.D.editedSource (C.sourceFoot E.b e))
        (edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)) (t : ℝ))
    (split : SphereSeparated (C.centralPrivateTrace first) (C.centralPrivateTrace (!first)))
    (clear : ∀ u∈Ioo C.centralUpperFraction 1,
      let X := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v
      Disjoint (movingStrip X (K.curve E.a) (K.curve (E.D.cut C.i).1) C.centralLowerFraction u ∪
        movingStrip X (K.curve E.b) (K.curve (E.D.cut C.i).2) C.centralLowerFraction u)
        C.centralEditedExterior) :
    SphereSeparated (C.componentTrace E.b first) (C.componentTrace E.b (!first)) := by
  have above : ∀ᶠ u in 𝓝[<] (1:ℝ), C.centralUpperFraction<u :=
    (eventually_gt_nhds C.central_fraction_interval.2.2).filter_mono nhdsWithin_le_nhds
  have below : ∀ᶠ u in 𝓝[<] (1:ℝ), u<1 := self_mem_nhdsWithin
  have near := (C.central_private_split_near_terminal_label first split).filter_mono
    (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  obtain ⟨u,⟨lower,upper⟩,atU⟩ := ((above.and below).and near).exists
  obtain ⟨H,_,_,_,_,_,images⟩ := C.central_smoothing_to_balanced caps lower.le
    C.centralEditedExterior_isCompact.isClosed (Subset.refl _) (clear u ⟨lower,upper⟩)
  obtain ⟨Q,r,rp,inside,outside⟩ := atU
  refine ⟨(H 1).trans Q,r,rp,?_,?_⟩
  · intro x hx
    exact inside ((images first) ▸ mem_image_of_mem (H 1) hx)
  · intro x hx
    exact outside ((images (!first)) ▸ mem_image_of_mem (H 1) hx)

theorem fixed_sphere_near_event_label (first : Bool) (Q : Space ≃ₜ Space) (r : ℝ)
    (inside : MapsTo Q (C.componentTrace E.b first) (ball 0 r))
    (outside : MapsTo Q (C.componentTrace E.b (!first)) (closedBall 0 r)ᶜ) :
    ∀ᶠ s in 𝓝 E.b, MapsTo Q (C.componentTrace s first) (ball 0 r) ∧
      MapsTo Q (C.componentTrace s (!first)) (closedBall 0 r)ᶜ ∧
      (s≠E.b → bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
        C.componentTrace s false ∪ C.componentTrace s true) := by
  obtain ⟨d,dp,cont,trace⟩ := C.physical_smoothing_movie
  let X := Icc (E.b-d) (E.b+d)
  let b : X := ⟨E.b,by constructor <;> linarith⟩
  have keep (e : Bool) (U : Set Space) (op : IsOpen U) (atb : MapsTo Q (C.componentTrace E.b e) U) :
      ∀ᶠ s : X in 𝓝 b, ∀ z : AddCircle (3:ℝ), Q (C.smoothingCircle s e z)∈U := by
    have c : Continuous (fun p : X × AddCircle (3:ℝ) => Q (C.smoothingCircle p.1 e p.2)) :=
      Q.continuous.comp (cont e)
    have near : ∀ᶠ s : X in 𝓝 b, ∀ z∈(univ : Set (AddCircle (3:ℝ))), Q (C.smoothingCircle s e z)∈U := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro z _
      have point := (trace E.b b.property).1 e |>.2
      exact c.continuousAt.eventually (op.mem_nhds (atb (point ▸ mem_range_self z)))
    simpa using! near
  have safe := (keep first _ isOpen_ball inside).and
    (keep (!first) _ isClosed_closedBall.isOpen_compl outside)
  obtain ⟨ε,ep,valid⟩ := Metric.mem_nhds_iff.mp safe
  filter_upwards [ball_mem_nhds E.b (lt_min dp ep)] with s hs
  have close : dist s E.b<min d ε := hs
  have inI : s∈Icc (E.b-d) (E.b+d) := by
    have distance := close.trans_le (min_le_left ..)
    rw [Real.dist_eq,abs_lt] at distance
    exact ⟨by linarith [distance.1],by linarith [distance.2]⟩
  obtain ⟨left,right⟩ := valid (show (⟨s,inI⟩ : X)∈ball b ε from close.trans_le (min_le_right ..))
  obtain ⟨slice,_,surgery⟩ := trace s inI
  rw [←(slice first).2,←(slice (!first)).2]
  refine ⟨fun _ ⟨z,hz⟩ => hz ▸ left z,fun _ ⟨z,hz⟩ => hz ▸ right z,?_⟩
  intro distinct
  simpa only [(slice false).2,(slice true).2] using! surgery distinct

theorem same_sphere_on_both_resolutions_label (first : Bool)
    (split : SphereSeparated (C.componentTrace E.b first) (C.componentTrace E.b (!first))) :
    ∃ (Q : Space ≃ₜ Space) (r x y : ℝ), 0<r ∧ x∈Ioo E.p E.b ∧ y∈Ioo E.b E.q ∧
      IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
      ∀ s∈({x,y}:Set ℝ), MapsTo Q (C.componentTrace s first) (ball 0 r) ∧
        MapsTo Q (C.componentTrace s (!first)) (closedBall 0 r)ᶜ ∧
        bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s)=
          C.componentTrace s false ∪ C.componentTrace s true := by
  obtain ⟨Q,r,rp,inside,outside⟩ := split
  have near := C.fixed_sphere_near_event_label first Q r inside outside
  obtain ⟨_,_,pb,bq,_,_⟩ := E.times
  have left : ∀ᶠ s in 𝓝[<] E.b, s∈Ioo E.p E.b :=
    ((eventually_gt_nhds pb).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have right : ∀ᶠ s in 𝓝[>] E.b, s∈Ioo E.b E.q :=
    (show ∀ᶠ s in 𝓝[>] E.b, E.b<s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds bq).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,lx⟩ := (left.and (near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨y,hy,ry⟩ := (right.and (near.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨Q,r,x,y,rp,hx,hy,E.before x hx,E.after y hy,?_⟩
  intro s hs
  rcases hs with eq|eq
  · change s=x at eq
    subst s
    exact ⟨lx.1,lx.2.1,lx.2.2 hx.2.ne⟩
  · change s=y at eq
    subst s
    exact ⟨ry.1,ry.2.1,ry.2.2 hy.1.ne'⟩

end Trefoil.Tangle.MarkedCrossingChart
