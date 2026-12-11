import TrexagonCompat
import Trefoil.IsolatedCappedStrips

namespace Trefoil.OneHole.Extraction
open Set Metric Filter Tangle
open scoped Topology
noncomputable section

noncomputable def cappedTail (K : AnalyticKnot) (r f b : ℝ) : Set Space :=
  K.curve '' Icc r f ∪ edge (K.curve f) (K.curve b) '' Icc 0 1

noncomputable def cappedClosure (K : AnalyticKnot) (r f b : ℝ) : Set Space :=
  cappedTail K r f b ∪ edge (K.curve b) (K.curve r) '' Icc 0 1

open private strand_on_face from MarkedChordSmoothingMovie

private theorem corner_in_return_or_ball {K : AnalyticKnot} {E : CrossingWindow K}
    (C : MarkedCrossingChart E) {a t ε : ℝ} (loc : LocalizedLoss K a t C.i ε E) (e : Bool) :
    let l := (E.D.cut C.i).1
    let r := (E.D.cut C.i).2
    let X := edge (K.curve l) (K.curve r) C.v
    let A := K.curve (if e then E.b else E.a)
    let P := K.curve (if e then r else l)
    cornerWithFeet X A P (C.radius/(if e then 1-C.w else C.w)) (C.radius/(if e then 1-C.v else C.v)) ⊆
      segment ℝ (K.curve E.a) (K.curve E.b) ∪ ball (K.curve C.i) ε := by
  let R := segment ℝ (K.curve E.a) (K.curve E.b)
  let W := ball (K.curve C.i) ε
  let z := MarkedCrossingChart.face e
  have m := C.marks.self_of_nhds z
  have markF := m.2.2.1
  have markR := m.2.2.2
  change C.box E.b (z.val,0)=edge _ _ (C.fixedMark E.b z) at markF
  change C.box E.b (z.val,crossingStrand _ z)=edge _ _ (C.returnFoot E.b e) at markR
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let f := edge P Q (C.fixedMark E.b z)
  let g := edge (K.curve E.a) (K.curve E.b) (C.returnFoot E.b e)
  change C.box E.b (z.val,0)=f at markF
  change C.box E.b (z.val,crossingStrand _ z)=g at markR
  have fw : f∈W := markF ▸ loc.support C.i (C.cylinder_in_room.self_of_nhds z 0 (by simp))
  have size : ‖crossingStrand (C.height E.b) z‖≤1 := by
    rw [show z=MarkedCrossingChart.face e from rfl,strand_on_face]; cases e <;> norm_num [norm_div]
  have gw : g∈W := markR ▸ loc.support C.i (C.cylinder_in_room.self_of_nhds z _ size)
  have gr : g∈R := by
    rw [show R=edge (K.curve E.a) (K.curve E.b) '' Icc 0 1 from segment_eq_image ..]
    exact mem_image_of_mem _ (Ioo_subset_Icc_self m.2.1)
  have ord := E.D.order C.i C.site
  have lr := (ord.2.1.trans ord.2.2.1).le
  have pw : P∈W := loc.support _ (E.D.localArc _ C.site ⟨_,left_mem_Icc.mpr lr,rfl⟩)
  have qw : Q∈W := loc.support _ (E.D.localArc _ C.site ⟨_,right_mem_Icc.mpr lr,rfl⟩)
  have bound {A B : Space} (inA : A∈R) (inB : B∈W) :
      (segment ℝ A g ∪ segment ℝ B f) ∪ segment ℝ g f ⊆ R ∪ W :=
    union_subset (union_subset (((convex_segment ..).segment_subset inA gr).trans subset_union_left)
      (((convex_ball _ _).segment_subset inB fw).trans subset_union_right))
      (((convex_ball _ _).segment_subset gw fw).trans subset_union_right)
  obtain ⟨_,pf,af,qf,bf⟩ := C.central_attachment_fractions
  cases e
  · dsimp only [Bool.false_eq_true,↓reduceIte,cornerWithFeet]
    simp only [Bool.false_eq_true,if_false]
    rw [←af,←pf]; exact bound (left_mem_segment ..) pw
  · dsimp only [↓reduceIte,cornerWithFeet]
    simp only [if_true]
    rw [←bf,←qf]; exact bound (right_mem_segment ..) qw

open private lower_side attachment_abscissa from Trefoil.CentralPrivateSmoothing
open private fixed_image edge_reversed from SplitnessTransfer
open private motion_of_bounded_displacement from Trefoil.PrivateCutMotion

private theorem motion_of_ball_support (J : Space ≃ₜ Space) (o : Space) {η : ℝ} (ep : 0<η)
    (away : ∀ x∉ball o η, J x=x) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
      Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧ H 1=J := by
  apply motion_of_bounded_displacement J (M:=2*η)
  intro x
  by_cases inside : x∈ball o η
  · have stays : J x∈ball o η := by
      by_contra outside; exact outside ((J.injective (away _ outside)).symm ▸ inside)
    rw [←dist_eq_norm]
    calc
      _ ≤ dist (J x) o+dist x o := dist_triangle_right ..
      _ ≤ _ := by linarith [mem_ball.mp stays,mem_ball.mp inside]
  · simp [away x inside,ep.le]

structure PreparedCap (K : AnalyticKnot) (a l r f b t η : ℝ) : Prop where
  firstSimple : simpleClosure K a l
  before : r<f
  after : f<b
  frame : LinearIndependent ℝ ![K.curve r-K.curve b,K.curve f-K.curve b]
  side : Disjoint (edge (K.curve b) (K.curve r) '' Ioo 0 1) (K.curve '' Icc r f)
  radial : ∀ u∈Icc r f, dist (K.curve f) (K.curve b) ≤ dist (K.curve u) (K.curve b)
  nearby : ∀ᶠ q : ℝ × ℝ in 𝓝 (r,b), simpleClosure K q.1 q.2 →
    ∃ J : Space ≃ₜ Space, (∀ x∉ball (K.curve t) η, J x=x) ∧
      J '' closedArc K q.1 q.2=cappedClosure K q.1 f q.2 ∧ MapsClosureChord J K q.1 q.2 q.1 q.2

theorem isolated_capped_smoothing_with_private_data (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (obs : SiteObservation K a t i) {tol : ℝ} (tp : 0<tol) :
    ∃ f∈Ioo (max i (t-tol)) t, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → PreparedCap K E.a (E.D.cut i).1 (E.D.cut i).2 f E.b t tol ∧
      ∃ C : MarkedCrossingChart E, C.i=i ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
          Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K E.a (E.D.cut i).1=range (C.smoothingCircle E.b false) ∧
          H 1 '' cappedClosure K (E.D.cut i).2 f E.b=range (C.smoothingCircle E.b true) ∧
          ∀ e u, H 1 (C.privateAttachment ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)) e u)=
            C.endCap E.b (MarkedCrossingChart.face e) u := by
  classical
  have separation : 0<dist (K.curve i) (K.curve t) := dist_pos.mpr
    (curve_distinct_short K site.1.2 (by linarith [site.1.1])).symm
  let η := min tol (dist (K.curve i) (K.curve t)/3)
  have ep : 0<η := lt_min tp (by positivity)
  obtain ⟨f,hf,d,dp,cap⟩ := terminal_cap_clear_with_frame K span site ep
  have isf := (le_max_left i (t-η)).trans_lt hf.1
  obtain ⟨δ,δp,init⟩ := sectors_clear_before_terminal_trim K span site single anchor obs isf hf.2
  let ε := min η (min d δ)
  have εp : 0<ε := lt_min ep (lt_min dp δp)
  have hd : ε≤d := (min_le_right ..).trans (min_le_left ..)
  have hδ : ε≤δ := (min_le_right ..).trans (min_le_right ..)
  have balls : Disjoint (ball (K.curve i) ε) (ball (K.curve t) η) := ball_disjoint_ball (by
    linarith [min_le_left η (min d δ),min_le_right tol (dist (K.curve i) (K.curve t)/3)])
  refine ⟨f,⟨max_lt isf (by linarith [(le_max_right i (t-η)).trans_lt hf.1,min_le_left tol (dist (K.curve i) (K.curve t)/3)]),hf.2⟩,ε,εp,?_⟩
  intro E loc fan
  obtain ⟨C,ci,trace⟩ := MarkedCrossingChart.single_site_chart_circles loc single fan
  subst i
  obtain ⟨rf,fb,frame,radial,⟨J,jfar,jfix,jedge,jcap⟩,privateNear,capMiss⟩ := cap E (loc.mono hd)
  obtain ⟨v,hv,w,hw,hit,rest⟩ := init E (loc.mono hδ)
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve E.b
  let P := K.curve l
  let Q := K.curve r
  let X := edge P Q v
  let S := K.curve '' Icc E.a l
  let T := cappedTail K r f E.b
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have closed : IsClosed (S ∪ T) := (isCompact_Icc.image cf).isClosed.union
    ((isCompact_Icc.image cf).isClosed.union (isCompact_Icc.image (by unfold edge; fun_prop)).isClosed)
  have clear (g h : ℝ) (hm : h<1) : Disjoint
      (stripWithSide X A P g h ∪ stripWithSide X B Q g h) (S ∪ T) := by
    change Disjoint _ (S ∪ (_ ∪ _))
    rw [←union_assoc]; exact disjoint_union_right.mpr ⟨rest g h hm,capMiss v (Ioo_subset_Icc_self hv) g h hm⟩
  have sideClear := clear 0 0 zero_lt_one
  have nearbyOrder : ∀ᶠ q : ℝ × ℝ in 𝓝 (r,E.b), q.1<f ∧ f<q.2 :=
    (isOpen_lt continuous_fst continuous_const).inter (isOpen_lt continuous_const continuous_snd) |>.mem_nhds ⟨rf,fb⟩
  constructor
  · refine ⟨?_,rf,fb,frame,?_,radial,?_⟩
    · apply Set.disjoint_left.mpr
      intro x hx hS
      obtain ⟨u,hu,eq⟩ := hx
      have rev : edge A P (1-u)=x := (EndpointBall.revEdge A P u).trans eq
      exact Set.disjoint_left.mp sideClear (.inl (.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,rev⟩)) (.inl hS)
    · exact sideClear.mono (subset_union_right.trans subset_union_right) (subset_union_left.trans subset_union_right)
    · filter_upwards [privateNear,nearbyOrder] with q works ord
      intro simple
      obtain ⟨D,outside,fix,closing,capImage⟩ := works simple
      refine ⟨D,fun x out => outside x (fun inside => out (ball_subset_ball (min_le_left ..) inside)),?_,?_⟩
      · unfold closedArc shortcut cappedClosure cappedTail
        rw [←Icc_union_Icc_eq_Icc ord.1.le ord.2.le,image_union,image_union,image_union,capImage,
          fixed_image D (K.curve '' Icc q.1 f) (fun _ ⟨u,hu,eq⟩ => eq ▸ fix u hu),
          fixed_image D (edge (K.curve q.2) (K.curve q.1) '' Icc 0 1) (fun _ ⟨u,hu,eq⟩ => eq ▸ closing u hu)]
      · intro u hu
        simpa only [EndpointBall.revEdge] using! closing (1-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have center : edge P Q C.v=X := C.center_eq_of_hit hv hw hit
  have ind := E.D.transverse C.i C.site E.b loc.active.2
  obtain ⟨frac,pf,af,qf,bf⟩ := C.central_attachment_fractions
  rw [center] at pf af qf bf
  let a₀ := C.radius/C.w
  let b₀ := C.radius/C.v
  let a₁ := C.radius/(1-C.w)
  let b₁ := C.radius/(1-C.v)
  have a0 : a₀∈Ioo (0:ℝ) 1 := frac _ (by simp)
  have b0 : b₀∈Ioo (0:ℝ) 1 := frac _ (by simp)
  have a1 : a₁∈Ioo (0:ℝ) 1 := frac _ (by simp)
  have b1 : b₁∈Ioo (0:ℝ) 1 := frac _ (by simp)
  have prof {u v : ℝ} (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1) (x : ℝ) : bridgeHeight u v x∈Ioc (0:ℝ) 1 :=
    let h := bridgeHeight_mem (show u∈Icc (min u v) 1 from ⟨min_le_left ..,hu.2.le⟩)
      (show v∈Icc (min u v) 1 from ⟨min_le_right ..,hv.2.le⟩) x
    ⟨(lt_min hu.1 hv.1).trans_le h.1,h.2⟩
  obtain ⟨F,cf',if',fz,keep,m₀,m₁⟩ := labelled_terminal_bridge_motion X A B P Q _ hv hw rfl hit ind
    (bridgeHeight a₀ b₀) (bridgeHeight a₁ b₁) (continuous_bridgeHeight ..) (continuous_bridgeHeight ..)
    (prof a0 b0) (prof a1 b1) closed clear
  obtain ⟨im₀,mark₀⟩ := lower_side a0 b0 (F 1) m₀
  obtain ⟨im₁,mark₁⟩ := lower_side a1 b1 (F 1) m₁
  obtain ⟨early,late⟩ := C.sourceWithConnector_eq_corners
  rw [center] at early late
  have lf : l≤f := (E.D.order C.i C.site).2.1.le.trans isf.le
  have ar : E.a≤r := ((E.D.order C.i C.site).1.trans
    ((E.D.order C.i C.site).2.1.trans (E.D.order C.i C.site).2.2.1)).le
  have js : J '' S=S := fixed_image _ _ (fun x ⟨s,hs,eq⟩ => eq ▸ jfix s ⟨hs.1,hs.2.trans lf⟩)
  have jt : J '' (K.curve '' Icc r E.b)=T := by
    rw [←Icc_union_Icc_eq_Icc rf.le fb.le,image_union,image_union,jcap]
    congr 1; exact fixed_image _ _ (fun x ⟨s,hs,eq⟩ => eq ▸ jfix s ⟨ar.trans hs.1,hs.2⟩)
  have keeps (x) (hx : x∈segment ℝ A B ∪ ball (K.curve C.i) ε) : J x=x := by
    rcases hx with chord|atSite
    · rw [segment_symm,segment_eq_image] at chord
      obtain ⟨u,hu,rfl⟩ := chord; exact jedge u hu
    · exact jfar x (Set.disjoint_left.mp balls atSite)
  have fixes (e) := corner_in_return_or_ball C loc e
  have fix0 : ∀ x∈cornerWithFeet X A P a₀ b₀, J x=x := by
    intro x hx; apply keeps; apply fixes false
    change x∈cornerWithFeet (edge P Q C.v) A P a₀ b₀; rwa [center]
  have fix1 : ∀ x∈cornerWithFeet X B Q a₁ b₁, J x=x := by
    intro x hx; apply keeps; apply fixes true
    change x∈cornerWithFeet (edge P Q C.v) B Q a₁ b₁; rwa [center]
  obtain ⟨G,cg,ig,gz,gj⟩ := motion_of_ball_support J (K.curve t) ep jfar
  let H (s : Time) := (F s).trans (G s).symm
  have transfer {U V : Set Space} (eq : F 1 '' U=J '' V) : H 1 '' U=V := by
    change ((G 1).symm ∘ (F 1)) '' U=V
    rw [gj,image_comp,eq,image_image]; simp
  refine ⟨C,rfl,H,ig.comp (continuous_fst.prodMk cf'),if'.comp (continuous_fst.prodMk cg),?_,?_,?_,?_⟩
  · intro x; apply (G 0).symm_apply_eq.mpr; exact (fz x).trans (gz x).symm
  · apply transfer
    change F 1 '' (S ∪ edge P A '' Icc 0 1)=_
    rw [image_union,fixed_image _ _ (fun x hx => keep 1 x (.inl hx)),edge_reversed P A,im₀,
      (trace false).1,early,image_union,js,fixed_image _ _ fix0]
  · apply transfer
    change F 1 '' (T ∪ edge B Q '' Icc 0 1)=_
    rw [image_union,fixed_image _ _ (fun x hx => keep 1 x (.inr hx)),im₁,
      (trace true).1,late,image_union,jt,fixed_image _ _ fix1]
  · intro e u
    apply (G 1).symm_apply_eq.mpr
    have capIn : C.endCap E.b (MarkedCrossingChart.face e) u∈ball (K.curve C.i) ε := by
      apply loc.support C.i
      apply C.cylinder_in_room.self_of_nhds
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1,strand_on_face]
      cases e <;> norm_num [norm_div] <;> linarith [u.property.2]
    change F 1 _=G 1 (C.endCap E.b (MarkedCrossingChart.face e) u)
    rw [gj,jfar _ (Set.disjoint_left.mp balls capIn),(trace e).2]
    cases e
    · rw [pf,af]; exact mark₀ u
    · rw [qf,bf]; exact mark₁ u

theorem isolated_capped_closures_realize_smoothing (K : AnalyticKnot) {a t i : ℝ}
    (span : t<a+1) (site : i∈physicalSites K a t) (single : ∀ j∈physicalSites K a t, j=i)
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (obs : SiteObservation K a t i) {tol : ℝ} (tp : 0<tol) :
    ∃ f∈Ioo (max i (t-tol)) t, ∃ ε>0, ∀ E : CrossingWindow K, LocalizedLoss K a t i ε E →
      Slide.SourceFan K E.a E.b → ∃ C : MarkedCrossingChart E, C.i=i ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun p : Time × Space => H p.1 p.2) ∧
          Continuous (fun p : Time × Space => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K E.a (E.D.cut i).1=range (C.smoothingCircle E.b false) ∧
          H 1 '' cappedClosure K (E.D.cut i).2 f E.b=range (C.smoothingCircle E.b true) ∧
          ∀ e u, H 1 (C.privateAttachment ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)) e u)=
            C.endCap E.b (MarkedCrossingChart.face e) u := by
  obtain ⟨f,hf,ε,ep,data⟩ := isolated_capped_smoothing_with_private_data K span site single anchor obs tp
  exact ⟨f,hf,ε,ep,fun E loc fan => (data E loc fan).2⟩

end
end Trefoil.OneHole.Extraction
