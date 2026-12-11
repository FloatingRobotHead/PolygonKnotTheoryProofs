import TrexagonCompat
import Trefoil.B07WallCollar

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle
noncomputable section

abbrev ClosedExterior (P : TubeChart) := (tubeInterior P)ᶜ

structure ExteriorDiskProduct (P : TubeChart) where
  chart : ℝ × RoundDisk → ClosedExterior P
  emb : IsEmbedding chart
  face : ∀ p, (chart p).val∈tubeClosed P ↔ ‖p.2.val‖=1
  rim : range (fun w : Angle => (chart (0,boundaryPoint w)).val)=range (track P 2)

private noncomputable def edgeInDisk (p : ℝ × Angle) := (p.1,boundaryPoint p.2)

private theorem edgeInDisk_emb : IsEmbedding edgeInDisk := by
  have cb : Continuous boundaryPoint := continuous_subtype_val.subtype_mk _
  have eb := (cb.isClosedEmbedding (fun _ _ eq => Subtype.ext (congrArg (fun q : RoundDisk => q.val) eq))).isEmbedding
  exact IsEmbedding.id.prodMap eb

private noncomputable def edgeOnWall {P : TubeChart} (c : ExteriorDiskProduct P) (p : ℝ × Angle) : tubeWall P :=
  ⟨(c.chart (edgeInDisk p)).val,(c.face _).mpr (mem_sphere_zero_iff_norm.mp p.2.property),
    (c.chart (edgeInDisk p)).property⟩

private theorem edgeOnWall_emb {P : TubeChart} (c : ExteriorDiskProduct P) : IsEmbedding (edgeOnWall c) :=
  by
    apply (IsEmbedding.subtypeVal (X:=Space) (p:=fun y => y∈tubeWall P)).of_comp_iff.mp
    change IsEmbedding ((Subtype.val : ClosedExterior P → Space) ∘ c.chart ∘ edgeInDisk)
    exact IsEmbedding.subtypeVal.comp (c.emb.comp edgeInDisk_emb)

private theorem edgeOnWall_open {P : TubeChart} (c : ExteriorDiskProduct P) (op : IsOpenMap c.chart) :
    IsOpenEmbedding (edgeOnWall c) := by
  let inc (y : tubeWall P) : ClosedExterior P := ⟨y.val,y.property.2⟩
  have eq : range (edgeOnWall c)=inc ⁻¹' range c.chart := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩; exact ⟨edgeInDisk a,rfl⟩
    · rintro ⟨p,h⟩
      have mem : (c.chart p).val∈tubeClosed P := by rw [h]; exact y.property.1
      let w : Angle := ⟨p.2.val,mem_sphere_zero_iff_norm.mpr ((c.face p).mp mem)⟩
      exact ⟨(p.1,w),Subtype.ext (congrArg (fun u : ClosedExterior P => u.val) h)⟩
  refine ⟨edgeOnWall_emb c,?_⟩
  rw [eq]; exact (op.isOpen_range).preimage (continuous_subtype_val.subtype_mk _)

private noncomputable def innerParam (p : ℝ × RoundDisk) : ℝ × ℂ := (p.1,p.2.val)
private noncomputable def outerParam (p : ℝ × WidePlane) : ℝ × ℂ := (p.1,p.2.val)

private theorem cylinder_closed {s : Set ℂ} (cs : IsClosed s) :
    IsClosedEmbedding (fun p : ℝ × s => (p.1,p.2.val)) := by
  refine ⟨IsEmbedding.id.prodMap IsEmbedding.subtypeVal,?_⟩
  have eq : range (fun p : ℝ × s => (p.1,p.2.val))=Prod.snd ⁻¹' s := by
    ext x; exact ⟨fun ⟨p,h⟩ => h ▸ p.2.property,fun h => ⟨(x.1,⟨x.2,h⟩),rfl⟩⟩
  rw [eq]; exact cs.preimage continuous_snd

private noncomputable def radialParams : ℝ × WidePlane ≃ₜ (ℝ × Angle) × Passage :=
  ((Homeomorph.refl ℝ).prodCongr outsidePolar.symm).trans (Homeomorph.prodAssoc _ _ _).symm

theorem extend_exterior_product {P : TubeChart} (ep : IsOpenEmbedding P) (c : ExteriorDiskProduct P) :
    ∃ C : ℝ × ℂ → Space, Continuous C ∧ Function.Injective C ∧
      (IsOpenMap c.chart → IsOpenEmbedding C) ∧
      ∀ (t : ℝ) (z : RoundDisk), C (t,z.val)=(c.chart (t,z)).val := by
  let b := (wallChart P ep).symm ∘ edgeOnWall c
  have eb : IsEmbedding b := (wallChart P ep).symm.isEmbedding.comp (edgeOnWall_emb c)
  have bval (u : ℝ × Angle) : wallPoint P (b u)=(edgeOnWall c u).val :=
    congrArg Subtype.val ((wallChart P ep).apply_symm_apply (edgeOnWall c u))
  let g : ℝ × WidePlane → tubeClosed P := inwardChart P ep ∘ Prod.map b id ∘ radialParams
  have eg : IsEmbedding g := (inwardChart_open P ep).isEmbedding.comp
    ((eb.prodMap IsEmbedding.id).comp radialParams.isEmbedding)
  have og (op : IsOpenMap c.chart) : IsOpenMap g :=
    ((inwardChart_open P ep).comp ((((wallChart P ep).symm.isOpenEmbedding.comp
      (edgeOnWall_open c op)).prodMap IsOpenEmbedding.id).comp radialParams.isOpenEmbedding)).isOpenMap
  have ej : IsClosedEmbedding innerParam := cylinder_closed isClosed_closedBall
  have ek : IsClosedEmbedding outerParam := cylinder_closed (isClosed_le continuous_const continuous_norm)
  have cov (x : ℝ × ℂ) : x∈range innerParam ∨ x∈range outerParam := by
    rcases le_total ‖x.2‖ 1 with h|h
    · exact .inl ⟨(x.1,⟨x.2,mem_closedBall_zero_iff.mpr h⟩),rfl⟩
    · exact .inr ⟨(x.1,⟨x.2,h⟩),rfl⟩
  have intOpen : IsOpen (tubeInterior P) := ep.isOpenMap _ (isOpen_ball.prod isOpen_univ)
  have closedT : IsClosed (tubeClosed P) := (((isCompact_closedBall (0:Plane) 2).prod
    (isCompact_univ (X:=Angle))).image ep.continuous).isClosed
  have coverT (y : Space) : y∈ClosedExterior P ∨ y∈tubeClosed P := by
    by_cases h : y∈tubeInterior P
    · exact .inr (tubeInterior_sub P h)
    · exact .inl h
  have exterior (y : ℝ × WidePlane) : (g y).val∈ClosedExterior P ↔ ‖y.2.val‖=1 := by
    change ¬(inwardChart P ep (b (radialParams y).1,(radialParams y).2)).val∈tubeInterior P ↔ _
    rw [inwardChart_interior,not_lt]
    exact ⟨fun h => le_antisymm h y.2.property,fun h => h.le⟩
  have agree (x : ℝ × RoundDisk) (y : ℝ × WidePlane) (eq : innerParam x=outerParam y) :
      (c.chart x).val=(g y).val := by
    obtain ⟨t,z⟩ := x; obtain ⟨s,v⟩ := y
    have ts : t=s := congrArg Prod.fst eq
    subst s
    have zv : z.val=v.val := congrArg Prod.snd eq
    have one : ‖v.val‖=1 := le_antisymm (zv ▸ mem_closedBall_zero_iff.mp z.property) v.property
    let w : Angle := ⟨v.val,mem_sphere_zero_iff_norm.mpr one⟩
    have ang : (outsidePolar.symm v).1=w := by
      apply Subtype.ext; change ‖v.val‖⁻¹ • v.val=v.val; rw [one,inv_one,one_smul]
    have zv' : z=boundaryPoint w := Subtype.ext zv
    change (c.chart (t,z)).val=P (‖v.val‖⁻¹ • (b (t,(outsidePolar.symm v).1)).1.val,
      (b (t,(outsidePolar.symm v).1)).2)
    rw [one,inv_one,one_smul,ang,zv']; exact (bval (t,w)).symm
  have first (x : ℝ × RoundDisk) (h : (c.chart x).val∈tubeClosed P) :
      innerParam x∈range outerParam :=
    ⟨(x.1,⟨x.2.val,((c.face x).mp h).ge⟩),rfl⟩
  have second (y : ℝ × WidePlane) (h : (g y).val∈ClosedExterior P) :
      outerParam y∈range innerParam :=
    ⟨(y.1,⟨y.2.val,mem_closedBall_zero_iff.mpr ((exterior y).mp h).le⟩),rfl⟩
  have seam (x : ℝ × RoundDisk) (y : ℝ × WidePlane) :
      innerParam x=outerParam y ↔ (c.chart x).val=(g y).val := by
    refine ⟨agree x y,fun h => ?_⟩
    obtain ⟨v,hv⟩ := second y (h ▸ (c.chart x).property)
    have vx := c.emb.injective (Subtype.ext ((agree v y hv).trans h.symm))
    exact vx ▸ hv
  obtain ⟨C,cc,ic,oc,on1,_⟩ := paste_exterior_charts ej ek cov intOpen.isClosed_compl
    closedT coverT c.emb eg seam first second
  exact ⟨C,cc,ic,fun op => oc op (og op),fun t z => on1 (t,z)⟩

noncomputable def RelativeDehnLemma : Prop := ∀ P : TubeChart, IsOpenEmbedding P → ExteriorFilling P →
  ∃ c : ExteriorDiskProduct P, IsOpenMap c.chart

theorem ExteriorDiskProduct.neat {P : TubeChart} (c : ExteriorDiskProduct P)
    (op : IsOpenMap c.chart) : Nonempty (NeatExteriorDisk P) := by
  obtain ⟨V,ov,inV⟩ := isOpen_induced_iff.mp (edgeOnWall_open c op).isOpen_range
  refine ⟨⟨fun p => (c.chart p).val,IsEmbedding.subtypeVal.comp c.emb,c.rim,?_,V,ov,?_,?_⟩⟩
  · intro u z small hit
    exact small.ne ((c.face (u,z)).mp hit)
  · intro x hx
    rw [←c.rim] at hx
    obtain ⟨w,rfl⟩ := hx
    have mem : edgeOnWall c (0,w) ∈ range (edgeOnWall c) := mem_range_self _
    rw [←inV] at mem
    exact mem
  · rintro x ⟨xv,xw⟩
    let y : tubeWall P := ⟨x,xw⟩
    have mem : y∈range (edgeOnWall c) := inV ▸ (show y∈Subtype.val ⁻¹' V from xv)
    obtain ⟨p,hp⟩ := mem
    exact ⟨p,congrArg (fun u : tubeWall P => u.val) hp⟩

theorem neat_dehn_of_relative (dehn : RelativeDehnLemma) : NeatDehnLemma := by
  intro P ep fill
  obtain ⟨c,op⟩ := dehn P ep fill
  exact c.neat op

theorem tame_longitude_of_relative_dehn (dehn : RelativeDehnLemma) : TameLongitudeLemma := by
  intro P ep fill
  obtain ⟨c,op⟩ := dehn P ep fill
  obtain ⟨C,_,_,oc,acts⟩ := extend_exterior_product ep c
  refine ⟨C,oc op,?_,?_⟩
  · have eq (w : Angle) : C (0,w.val)=(c.chart (0,boundaryPoint w)).val := acts 0 (boundaryPoint w)
    exact (congrArg range (funext eq)).trans c.rim
  · rw [disjoint_left]
    rintro _ ⟨⟨t,z⟩,h,rfl⟩ hit
    obtain ⟨zero,le⟩ := h
    let v : RoundDisk := ⟨z,mem_closedBall_zero_iff.mpr le⟩
    exact (c.chart (t,v)).property ((acts t v) ▸ hit)

end
end TrexagonTransfer.BandAnnulus
