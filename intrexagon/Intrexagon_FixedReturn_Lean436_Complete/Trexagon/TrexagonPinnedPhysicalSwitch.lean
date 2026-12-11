import TrexagonCompat
import TrexagonSpectatorPinning
import TrexagonNarrowSwitch

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Filter Metric Topology Trefoil Trefoil.DirectSlab
noncomputable section

private noncomputable def onUnit {F : SplitEdge} {V : XYZ ≃ₜ XYZ} {r α β : ℝ}
    (w : EdgeWindow F V r α) (small : β ≤ α) (frame : Space ≃ₜ XYZ)
    (arc : ℝ → Space) (coord : ∀ s, frame (arc s) = F.point s)
    (start : F.start = 0) (finish : F.finish = 1) :
    MonotoneWindow (physicalSlabChart frame V) arc (-β) β := by
  have heights (s) : height (physicalSlabChart frame V) (arc s) = (V (F.point s)).1 := by
    change (V (frame (arc s))).1 = _
    rw [coord]
  refine { lo := w.lo, hi := w.hi, interval := w.before.le.trans w.after.le,
           within := by simpa [←start,←finish] using! w.within,
           increasing := ?_, covers := ?_, localizes := ?_ }
  · intro a ha b hb ab
    simpa only [heights] using! w.increasing ha hb ab
  · simpa only [heights] using! And.intro (w.covers.1.trans (neg_le_neg small)) (small.trans w.covers.2)
  · intro s hs hz
    apply w.localizes s (by simpa [start,finish] using! hs)
    rw [heights] at hz
    exact ⟨(neg_le_neg small).trans hz.1,hz.2.trans small⟩

structure PhysicalSlabData (src ret : ℝ → Space) (site : ℝ) where
  chart : Cylinder ≃ₜ Space
  width : ℝ
  width_pos : 0 < width
  sourceWindow : MonotoneWindow chart src (-width) width
  returnWindow : MonotoneWindow chart ret (-width) width
  siteInside : site ∈ Ioo sourceWindow.lo sourceWindow.hi
  siteHeight : height chart (src site) ∈ Ioo (-width) width
  anchorOut : height chart (ret 0) ∉ Icc (-width) width
  terminalOut : height chart (ret 1) ∉ Icc (-width) width
  unique : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, src s = ret t →
    height chart (ret t) ∈ Icc (-width) width → s = site
  room : Set Space
  roomOpen : IsOpen room
  sourceInside : MapsTo src (Icc sourceWindow.lo sourceWindow.hi) room
  linear : Space →L[ℝ] ℝ
  offset : ℝ
  affine : ∀ p ∈ room, height chart p = linear p + offset
  positive : ∀ t ∈ Icc sourceWindow.lo sourceWindow.hi, 0 < linear (deriv src t)

theorem prepare_physical_switch
    (frame : Space ≃ₜ XYZ) (src : ℝ → Space)
    (smooth : ContDiff ℝ 1 src) (inj : InjOn src (Icc 0 1))
    (H X : Space →L[ℝ] ℝ) (h₀ x₀ : ℝ)
    (hCoord : ∀ p, (frame p).1 = H p + h₀) (xCoord : ∀ p, (frame p).2.1 = X p + x₀)
    {site c : ℝ} (s0 : 0<site) (s1 : site<1) (c0 : 0<c) (c1 : c<1)
    (anchor : frame (src 0) = (0,(-c,0))) (terminal : frame (src 1) = (0,(1-c,0)))
    (center : frame (src site) = 0) (velocity : 0 < H (deriv src site))
    (meet : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      frame (src s) = (0,(t-c,0)) → s=site ∧ t=c)
    (early : ∀ s ∈ Icc 0 site, (frame (src s)).1 ≤ 0)
    (late : ∀ s ∈ Icc site 1, 0 ≤ (frame (src s)).1)
    : Nonempty (PhysicalSlabData src (fun t : ℝ => frame.symm (0,(t-c,0))) site) := by
  let ret (t : ℝ) := frame.symm (0,(t-c,0))
  let F : SplitEdge := {
    point := fun t => frame (src t), start := 0, active := site, finish := 1,
    before := s0, after := s1, continuous := (frame.continuous.comp smooth.continuous).continuousOn,
    injective := fun _ ha _ hb eq => inj ha hb (frame.injective eq), centered := center }
  let G := straightReturn c c0 c1
  have cr : Continuous ret := by
    dsimp [ret]
    fun_prop
  have coords (s) : frame (ret s) = G.point s := frame.apply_symm_apply _
  let D : EdgeSpeeds F := {
    dh := fun t => H (deriv src t), dx := fun t => X (deriv src t),
    heightCont := (H.continuous.comp (smooth.continuous_deriv (by norm_num))).continuousAt,
    axisCont := (X.continuous.comp (smooth.continuous_deriv (by norm_num))).continuousAt,
    tangent := .of_forall fun t => by
      have d := (smooth.differentiable (by norm_num) t).hasDerivAt
      constructor
      · exact ((H.hasFDerivAt.comp_hasDerivAt t d).add_const h₀).congr_of_eventuallyEq
          (.of_forall fun s => hCoord (src s))
      · exact ((X.hasFDerivAt.comp_hasDerivAt t d).add_const x₀).congr_of_eventuallyEq
          (.of_forall fun s => xCoord (src s)) }
  have lo (p : XYZ) (hp : p ∈ F.early ∪ G.early) : p.1 ≤ 0 := by
    rcases hp with ⟨s,hs,rfl⟩|⟨s,_,rfl⟩
    · exact early _ hs
    · exact le_rfl
  have hi (p : XYZ) (hp : p ∈ F.late ∪ G.late) : 0 ≤ p.1 := by
    rcases hp with ⟨s,hs,rfl⟩|⟨s,_,rfl⟩
    · exact late _ hs
    · exact le_rfl
  have far : (F.point F.start).2 ≠ 0 := by
    change (frame (src 0)).2 ≠ 0
    rw [anchor]
    intro he
    have h := congrArg Prod.fst he
    change -c=0 at h
    linarith
  have start : F.point F.start = G.point G.start := by
    simpa [F,G,straightReturn] using! anchor
  obtain ⟨η,_,_,⟨WF,of',af,mf,m,mp,positive⟩,⟨WG,og,ag,mg,_⟩⟩ :=
    common_positive_tilt D (returnSpeeds c c0 c1) velocity rfl one_pos
  obtain ⟨r,rp,V,_,core,nl,pu⟩ := separated_split_edges F G start terminal meet far lo hi η
    ⟨WF,of',af,mf⟩ ⟨WG,og,ag,mg⟩
  obtain ⟨a,ap,w,iw⟩ := exists_edge_window_inside F rp core (fun p hp => nl p (Or.inl hp))
    (fun p hp => pu p (Or.inl hp)) of' af mf
  obtain ⟨b,bp,v,iv⟩ := exists_edge_window_inside G rp core (fun p hp => nl p (Or.inr hp))
    (fun p hp => pu p (Or.inr hp)) og ag mg
  let α := min a b
  have αp : 0 < α := lt_min ap bp
  let chart := physicalSlabChart frame V
  let ws := onUnit w (show α ≤ a from min_le_left ..) frame src (fun _ => rfl) rfl rfl
  let wr := onUnit v (show α ≤ b from min_le_right ..) frame ret coords rfl rfl
  have ng : (-α) ≤ α := by linarith
  have coreH : (V (0:XYZ)).1=0 := by rw [core _ (by simpa using! rp.le)]; simp
  have level : height chart (src site) = 0 := by
    change (V (frame (src site))).1=0
    rw [center,coreH]
  have active : site ∈ Ioo ws.lo ws.hi := ⟨w.before,w.after⟩
  have uniq (s) (hs : s ∈ Icc (0:ℝ) 1) (t) (ht : t ∈ Icc (0:ℝ) 1)
      (eq : src s = ret t) (lev : height chart (ret t) ∈ Icc (-α) α) : s=site := by
    have sw := ws.localizes s hs (eq ▸ lev)
    have tw := wr.localizes t ht lev
    have raw : frame (src s) = (0,(t-c,0)) := (congrArg frame eq).trans (coords t)
    exact (meet s (iw sw).2 t (iv tw).2 raw).1
  let O : Set Space := {p | ‖(frame p).2‖ < r}
  have op : IsOpen O := isOpen_lt ((continuous_norm.comp continuous_snd).comp frame.continuous) continuous_const
  have room : MapsTo src (Icc ws.lo ws.hi) O := fun t ht => w.core t ht
  let L := H + η • X
  let offset := h₀ + η*x₀
  have formula (p : Space) : (frame p).1 + η*(frame p).2.1 = L p + offset := by
    rw [hCoord,xCoord]
    simp only [L,offset,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have affine (p : Space) (hp : p ∈ O) : height chart p = L p + offset := by
    change (V (frame p)).1 = _
    exact (core (frame p) (le_of_lt hp)).trans (formula p)
  have dpos (t : ℝ) (ht : t ∈ Icc ws.lo ws.hi) : 0 < L (deriv src t) := by
    have good := mp.trans (positive t (iw ht).1)
    have d := (smooth.differentiable (by norm_num) t).hasDerivAt
    have dc := (L.hasFDerivAt.comp_hasDerivAt t d).add_const offset
    have eq : HasDerivAt (tiltedHeight F η) (L (deriv src t)) t :=
      dc.congr_of_eventuallyEq (.of_forall fun s => formula (src s))
    rwa [←eq.deriv]
  have ao : height chart (ret 0) ∉ Icc (-α) α := fun h =>
    (lt_irrefl (0:ℝ)) (iv (wr.localizes 0 ⟨le_rfl,zero_le_one⟩ h)).2.1
  have zo : height chart (ret 1) ∉ Icc (-α) α := fun h =>
    (lt_irrefl (1:ℝ)) (iv (wr.localizes 1 ⟨zero_le_one,le_rfl⟩ h)).2.2
  exact ⟨⟨chart,α,αp,ws,wr,active,(by rw [level]; exact ⟨neg_lt_zero.mpr αp,αp⟩),
    ao,zo,uniq,O,op,room,L,offset,affine,dpos⟩⟩

theorem pinned_physical_switch
    (frame : Space ≃ₜ XYZ) (src : ℝ → Space) (normal : Space)
    (smooth : ContDiff ℝ 1 src) (inj : InjOn src (Icc 0 1))
    (H X : Space →L[ℝ] ℝ) (h₀ x₀ : ℝ)
    (hCoord : ∀ p, (frame p).1 = H p + h₀) (xCoord : ∀ p, (frame p).2.1 = X p + x₀)
    {site c : ℝ} (s0 : 0<site) (s1 : site<1) (c0 : 0<c) (c1 : c<1)
    (anchor : frame (src 0) = (0,(-c,0))) (terminal : frame (src 1) = (0,(1-c,0)))
    (center : frame (src site) = 0) (velocity : 0 < H (deriv src site))
    (meet : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
      frame (src s) = (0,(t-c,0)) → s=site ∧ t=c)
    (early : ∀ s ∈ Icc 0 site, (frame (src s)).1 ≤ 0)
    (late : ∀ s ∈ Icc site 1, 0 ≤ (frame (src s)).1)
    {W : Set ℝ} (allowed : W ∈ 𝓝 site)
    (normalChart : ∀ s ∈ W, ∀ t ∈ Icc (0:ℝ) 1, ∀ k : ℝ,
      frame (src s + k • normal) = (0,(t-c,0)) → k=0) :
    let ret := fun t : ℝ => frame.symm (0,(t-c,0))
    ∃ Q : ContDiffBump site, tsupport Q ⊆ W ∧
      ∀ᶠ d : ℝ in 𝓝 0, d ≠ 0 →
        AmbientIsotopic (ret '' Icc 0 1 ∪ displaced src normal Q d '' Icc 0 1)
          (ret '' Icc 0 1 ∪ displaced src normal Q (-d) '' Icc 0 1) := by
  obtain ⟨D⟩ := prepare_physical_switch frame src smooth inj H X h₀ x₀ hCoord xCoord
    s0 s1 c0 c1 anchor terminal center velocity meet early late
  let ret (t : ℝ) := frame.symm (0,(t-c,0))
  have cr : Continuous ret := by dsimp [ret]; fun_prop
  exact narrow_switch_at_contact (neg_le_self D.width_pos.le) src ret normal D.sourceWindow
    D.returnWindow smooth cr.continuousOn D.siteInside D.siteHeight allowed
    (fun s hs t ht k eq => normalChart s hs t ht k ((congrArg frame eq).trans (frame.apply_symm_apply _)))
    D.unique D.roomOpen D.sourceInside D.linear D.offset D.affine D.positive

end
end TrexagonTransfer.MarkedBandBall.DirectPin
