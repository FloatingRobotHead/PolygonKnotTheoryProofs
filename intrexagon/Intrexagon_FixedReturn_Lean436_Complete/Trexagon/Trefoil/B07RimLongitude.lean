import TrexagonCompat
import Trefoil.B07SurgeryDisks

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
open private retract retract_at retract_far retract_chart expand_fixed from Trefoil.B07AnnulusExterior
open private orient orientedChart oriented_open oriented_trace orient_twice from Trefoil.B07SurgeryDisks

theorem exterior_filling_of_rim_split (P : TubeChart) (ep : IsOpenEmbedding P)
    (split : SphereSeparated (range (track P 2)) (range (track P 0))) : ExteriorFilling P := by
  obtain ⟨W,r,_,inside,outside⟩ := split
  let f (p : Cylinder) := W.symm (p.1.val • W (track P 2 p.2))
  have ct : Continuous (track P 2) := ep.continuous.comp (continuous_const.prodMk continuous_id)
  have cf : Continuous f := W.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul (W.continuous.comp (ct.comp continuous_snd)))
  have safe (p : Cylinder) : f p∉range (track P 0) := by
    rintro ⟨w,eq⟩
    apply outside (mem_range_self w)
    rw [eq,show W (f p)=p.1.val • W (track P 2 p.2) from W.apply_symm_apply _]
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul,Real.norm_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans
      (mem_ball_zero_iff.mp (inside (mem_range_self p.2))).le
  have cR : Continuous (retract P ∘ f) := continuous_iff_continuousAt.mpr
    (fun p => (retract_at P ep (safe p)).comp cf.continuousAt)
  obtain ⟨g,cg,hg⟩ := fill_from_cone (retract P ∘ f) cR (fun w v => by simp [Function.comp_def,f])
  refine ⟨g,cg,fun w => ?_,fun z => ?_⟩
  · rw [←diskRay_one w,hg]
    change retract P (f (1,w))=track P 2 w
    rw [show f (1,w)=track P 2 w by simp [f]]
    unfold track; rw [retract_chart P ep,expand_fixed]
    change 2≤max |(2:ℝ)| |(0:ℝ)|; norm_num
  · obtain ⟨p,rfl⟩ := diskRay_onto z
    rw [hg]; exact retract_far P ep (safe p)

private noncomputable def halfWidth : (Plane × Angle) ≃ₜ (Plane × Angle) where
  toFun := fun p => ((p.1.1/2,p.1.2),p.2)
  invFun := fun p => ((2*p.1.1,p.1.2),p.2)
  left_inv := by rintro ⟨⟨x,y⟩,w⟩; simp; ring
  right_inv := by rintro ⟨⟨x,y⟩,w⟩; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem resize_at_rim {f : Cylinder → Space} {L : Bool → Set Space}
    (U : AnnulusTube f) (rims : ∀ e, range (fun w : Angle => f (face e,w))=L e) (i : Bool)
    (split : SphereSeparated (L i) (L (!i))) :
    ∃ P : TubeChart, IsOpenEmbedding P ∧ ExteriorFilling P ∧
      range (track P 2)=L i ∧ range (track P 0)=L (!i) ∧
      ∀ p : Cylinder, f p∈tubeInterior P ↔ p.1≠face i := by
  let P := orientedChart U i ∘ halfWidth
  have ep : IsOpenEmbedding P := (oriented_open U i).comp halfWidth.isOpenEmbedding
  have trace (t : Time) (w : Angle) : track P (2*t.val) w=f (orient i t,w) := by
    change orientedChart U i (((2*t.val)/2,0),w)=_
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    exact oriented_trace U i t w
  have atOne (w : Angle) : track P 2 w=f (face i,w) := by
    simpa [orient,face] using! trace 1 w
  have atZero (w : Angle) : track P 0 w=f (face (!i),w) := by
    cases i <;> simpa [orient,face] using! trace 0 w
  have hi : range (track P 2)=L i := (congrArg range (funext atOne)).trans (rims i)
  have ho : range (track P 0)=L (!i) := (congrArg range (funext atZero)).trans (rims (!i))
  refine ⟨P,ep,exterior_filling_of_rim_split P ep (hi ▸ ho ▸ split),hi,ho,?_⟩
  rintro ⟨t,w⟩
  have back : track P (2*(orient i t).val) w=f (t,w) := by rw [trace,orient_twice]
  rw [←back]
  change P ((2*(orient i t).val,0),w)∈tubeInterior P ↔ t≠face i
  rw [interior_iff P ep]
  change max |2*(orient i t).val| |(0:ℝ)| < 2 ↔ _
  have nn := (orient i t).property.1
  have pos : 0≤2*(orient i t).val := by linarith
  rw [abs_of_nonneg pos,abs_zero,max_eq_left pos]
  have endpt : orient i (face i)=1 := by cases i <;> simp [orient,face]
  constructor
  · intro lt eq
    rw [eq,endpt] at lt; norm_num at lt
  · intro other
    have ne : (orient i t).val≠1 := by
      intro eq
      have same : orient i t=orient i (face i) := endpt ▸ (Subtype.ext eq : orient i t=1)
      exact other ((orient_twice i t).symm.trans ((congrArg (orient i) same).trans (orient_twice i (face i))))
    have below := lt_of_le_of_ne (orient i t).property.2 ne
    linarith

theorem tube_at_selected_rim {B : Square → Space} {L : Bool → Set Space}
    (a : MarkedAnnulus B L) (U : AnnulusTube a.map) (i : Bool)
    (split : SphereSeparated (L i) (L (!i))) :
    ∃ P : TubeChart, IsOpenEmbedding P ∧ ExteriorFilling P ∧
      range (track P 2)=L i ∧ range (track P 0)=L (!i) ∧
      ∀ p : Cylinder, a.map p∈tubeInterior P ↔ p.1≠face i :=
  resize_at_rim U a.rims i split

structure AnnulusNeighborhood (K : Set Space) (L : Bool → Set Space) where
  chart : TubeChart
  openEmb : IsOpenEmbedding chart
  middle : range (fun p : Cylinder => track chart p.1.val p.2)=K
  rims : ∀ j, range (track chart (face j).val)=L j

noncomputable def AnnulusNeighborhood.ofTube {B : Square → Space} {L : Bool → Set Space}
    (a : MarkedAnnulus B L) (U : AnnulusTube a.map) : AnnulusNeighborhood (range a.map) L where
  chart := U.chart
  openEmb := U.openEmb
  middle := congrArg range (funext (fun p => U.trace p.1 p.2))
  rims := fun j => (congrArg range (funext (U.trace (face j)))).trans (a.rims j)

theorem tube_at_rim_of_neighborhood {B : Square → Space} {L : Bool → Set Space}
    (a : MarkedAnnulus B L) (N : AnnulusNeighborhood (range a.map) L) (i : Bool)
    (split : SphereSeparated (L i) (L (!i))) :
    ∃ P : TubeChart, IsOpenEmbedding P ∧ ExteriorFilling P ∧
      range (track P 2)=L i ∧ range (track P 0)=L (!i) ∧
      ∀ p : Cylinder, a.map p∈tubeInterior P ↔ p.1≠face i := by
  let f (p : Cylinder) := track N.chart p.1.val p.2
  let U : AnnulusTube f := ⟨N.chart,N.openEmb,fun _ _ => rfl⟩
  obtain ⟨P,ep,fill,hi,ho,inTube⟩ := resize_at_rim U N.rims i split
  refine ⟨P,ep,fill,hi,ho,?_⟩
  intro p
  obtain ⟨q,eq⟩ : a.map p∈range f := N.middle ▸ mem_range_self p
  have chartEnd : f q∈L i ↔ q.1=face i := by
    rw [←N.rims i]
    constructor
    · rintro ⟨w,h⟩
      exact Subtype.ext (congrArg (fun s : Plane × Angle => s.1.1) (N.openEmb.injective h.symm))
    · intro h; exact ⟨q.2,congrArg (fun t : Time => track N.chart t.val q.2) h.symm⟩
  have givenEnd : a.map p∈L i ↔ p.1=face i := by
    rw [←a.rims i]
    constructor
    · rintro ⟨w,h⟩; exact congrArg Prod.fst (a.emb.injective h.symm)
    · intro h; exact ⟨p.2,congrArg a.map (Prod.ext h.symm rfl)⟩
  rw [eq] at chartEnd
  rw [←eq,inTube]
  exact not_congr (chartEnd.symm.trans givenEnd)

theorem exterior_contact_on_band {P : TubeChart} {B : Square → Space} {L : Bool → Set Space}
    {a : MarkedAnnulus B L} {i : Bool} (rim : range (track P 2)=L i)
    (interior : ∀ p : Cylinder, a.map p∈tubeInterior P ↔ p.1≠face i)
    {D : Set Space} (covers : range (track P 2) ⊆ D) (clear : Disjoint D (tubeInterior P)) :
    L i⊆D ∧ Disjoint (L (!i)) D ∧
    (∀ p : Cylinder, a.map p∈D ↔ p.1=face i) ∧ (∀ p : Square, B p∈D ↔ p.1=face i) := by
  have inc : L i⊆D := rim ▸ covers
  have contact (p : Cylinder) : a.map p∈D ↔ p.1=face i := by
    constructor
    · intro h; by_contra other; exact disjoint_left.mp clear h ((interior p).mpr other)
    · rintro eq; apply inc
      rw [←a.rims i]
      exact ⟨p.2,congrArg a.map (Prod.ext eq.symm rfl)⟩
  refine ⟨inc,?_,contact,?_⟩
  · rw [←a.rims (!i),disjoint_left]
    rintro _ ⟨w,rfl⟩ hit
    have impossible := (contact (face (!i),w)).mp hit
    cases i <;> norm_num [face] at impossible
  · intro p; rw [←a.band p]; exact contact (p.1,halfAngle false p.2)

theorem selected_disk_of_neat_dehn (dehn : NeatDehnLemma)
    {B : Square → Space} {L : Bool → Set Space} (a : MarkedAnnulus B L)
    (U : AnnulusTube a.map) (i : Bool) (split : SphereSeparated (L i) (L (!i))) :
    ∃ d : RoundDisk → Space, IsEmbedding d ∧ range (d ∘ boundaryPoint)=L i ∧
      Disjoint (L (!i)) (range d) ∧ (∀ p : Cylinder, a.map p∈range d ↔ p.1=face i) ∧
      ∀ p : Square, B p∈range d ↔ p.1=face i := by
  obtain ⟨P,ep,fill,rim,_,interior⟩ := tube_at_selected_rim a U i split
  obtain ⟨c⟩ := dehn P ep fill
  let d (z : RoundDisk) := c.product (0,z)
  have emb : IsEmbedding d := c.emb.comp (isEmbedding_prodMkRight (0:ℝ))
  have covers : range (track P 2) ⊆ range d := by
    rw [←c.rim]; rintro _ ⟨w,rfl⟩; exact ⟨boundaryPoint w,rfl⟩
  have clear : Disjoint (range d) (tubeInterior P) := by
    rw [disjoint_left]; rintro _ ⟨z,rfl⟩ member
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with lt|eq
    · exact c.proper 0 z lt (tubeInterior_sub P member)
    · let w : Angle := ⟨z.val,mem_sphere_zero_iff_norm.mpr eq⟩
      have wall : d z∈range (track P 2) := by rw [←c.rim]; exact ⟨w,rfl⟩
      obtain ⟨v,hv⟩ := wall
      rw [←hv] at member
      simp [track,interior_iff P ep,Prod.norm_def] at member
  obtain ⟨_,other,onA,onB⟩ := exterior_contact_on_band rim interior covers clear
  exact ⟨d,emb,c.rim.trans rim,other,onA,onB⟩

end
end TrexagonTransfer.BandAnnulus
