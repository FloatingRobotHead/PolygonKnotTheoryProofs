import TrexagonCompat
import Trefoil.B07CollaredFilling
import Trefoil.B07PolyhedralPair

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section

structure SphericalSpanningDisk (K : Set AmbientThreeSphere) (b : Square → AmbientThreeSphere)
    (L : Bool → Set AmbientThreeSphere) where
  map : Disk → AmbientThreeSphere
  emb : IsEmbedding map
  boundary : range (map ∘ rimIn)=K
  contact : ∀ u, b u∈range map ↔ End u.2
  chart : Plane × Angle → AmbientThreeSphere
  openEmb : IsOpenEmbedding chart
  middle : range (fun q : Cylinder => chart ((q.1.val,0),q.2))=range map ∪ range b
  rims : ∀ e, range (fun w : Angle => chart (((face e).val,0),w))=L e

noncomputable def SphericalSpanningDiskSupply : Prop :=
  ∀ (o : AmbientThreeSphere) (K : Set AmbientThreeSphere) (b : Square → AmbientThreeSphere)
    (a : Bool → AddCircle (3:ℝ) → AmbientThreeSphere) (i : Bool), SphericalBandPresentation o K b a i → PolyhedralBandCharts K b →
      Nonempty (SphericalSpanningDisk K b (fun e => range (a e)))

private theorem lift_through_open_chart {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {j : Y → Z} (ej : IsOpenEmbedding j) (h : X → Z) (eh : IsEmbedding h)
    (sub : range h⊆range j) :
    ∃ g : X → Y, (∀ x, j (g x)=h x) ∧ IsEmbedding g ∧ (IsOpenEmbedding h → IsOpenEmbedding g) := by
  let g (x : X) := (ej.isEmbedding.toHomeomorph).symm ⟨h x,sub (mem_range_self x)⟩
  have action (x) : j (g x)=h x := congrArg Subtype.val
    (ej.isEmbedding.toHomeomorph.apply_symm_apply ⟨h x,sub (mem_range_self x)⟩)
  have comp : j ∘ g=h := funext action
  have eg : IsEmbedding g := ej.isEmbedding.of_comp_iff.mp (comp ▸ eh)
  refine ⟨g,action,eg,fun op => ⟨eg,?_⟩⟩
  have eq : range g=j ⁻¹' range h := by
    ext y
    exact ⟨fun ⟨x,e⟩ => ⟨x,(action x).symm.trans (congrArg j e)⟩,
      fun ⟨x,e⟩ => ⟨x,ej.injective ((action x).trans e)⟩⟩
  rw [eq]; exact op.isOpen_range.preimage ej.continuous

private theorem tube_omits_point (c : Plane × Angle → AmbientThreeSphere) (ec : IsEmbedding c) :
    ∃ p, p∉range c := by
  by_contra! everyone
  have all : range c=univ := eq_univ_of_forall everyone
  letI : CompactSpace AmbientThreeSphere := isCompact_iff_compactSpace.mp (isCompact_sphere ..)
  have comp : IsCompact (univ : Set (Plane × Angle)) := ec.isCompact_iff.mpr
    (by rw [image_univ,all]; exact isCompact_univ)
  let w : Angle := ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  let x (v : Plane × Angle) := v.1.1
  have onto : Function.Surjective x := fun t => ⟨((t,0),w),rfl⟩
  have bad := comp.image (show Continuous x from continuous_fst.comp continuous_fst)
  rw [image_univ,onto.range_eq] at bad
  exact noncompact_univ ℝ bad

theorem spanning_disk_from_sphere (o : AmbientThreeSphere) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    (d : SphericalSpanningDisk (finitePoint o '' S) (finitePoint o ∘ J ∘ coord)
      (fun e => range (finitePoint o ∘ A e))) :
    ∃ D : AvoidingDisk S (J ∘ coord), Nonempty (AnnulusNeighborhood
      (range D.map ∪ range (J ∘ coord)) (fun e => range (A e))) := by
  let j := finitePoint o
  let B := J ∘ coord
  let K := range B ∪ S
  have ej : IsOpenEmbedding j := finitePoint_openEmbedding o
  obtain ⟨F,_,_,_,imageS⟩ := std.unknot
  have compactS : IsCompact S := (F 1).isCompact_image.mp (imageS ▸ compact_roundCircle)
  have compactK : IsCompact K := (isCompact_range std.band_embedded.continuous).union compactS
  have connected := compactified_complement o compactK (banded_complement_connected J std.unknot)
  have unionIn : range d.map ∪ range (j ∘ B) ⊆ range d.chart := by
    rw [←d.middle]; rintro _ ⟨q,rfl⟩; exact mem_range_self _
  have marked : j '' K ⊆ range d.chart := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with ⟨q,rfl⟩|hs
    · exact unionIn (.inr (mem_range_self q))
    · have jx : j x∈range (d.map ∘ rimIn) := by
        rw [d.boundary]; exact mem_image_of_mem j hs
      obtain ⟨z,hz⟩ := jx
      exact unionIn (.inl ⟨rimIn z,hz⟩)
  obtain ⟨p,hp⟩ := tube_omits_point d.chart d.openEmb.isEmbedding
  have source : o∉j '' K := fun h => ((finitePoint_range o).le (image_subset_range _ _ h)) rfl
  have target : p∉j '' K := fun h => hp (marked h)
  have sample : j (B (0,0))∈j '' K := mem_image_of_mem j (.inl (mem_range_self _))
  obtain ⟨H,support,_,clear,fix,send⟩ := move_in_spherical_open
    (compactK.image ej.continuous).isClosed.isOpen_compl connected
    (o:=j (B (0,0))) (fun h => h sample) source target
  let k := H ∘ j
  have ek : IsOpenEmbedding k := H.isOpenEmbedding.comp ej
  have fixed {x : Space} (hx : x∈K) : k x=j x :=
    fix (fun hs => clear hs (mem_image_of_mem j hx))
  have tubeFinite : range d.chart ⊆ range k := by
    intro y hy
    have off : H.symm y≠o := by
      intro eq
      have e : y=p := (H.symm_apply_eq.mp eq).trans send
      exact hp (e ▸ hy)
    obtain ⟨x,hx⟩ := (finitePoint_range o).symm ▸ (show H.symm y∈({o}ᶜ:Set AmbientThreeSphere) from off)
    exact ⟨x,H.apply_eq_iff_eq_symm_apply.mpr hx⟩
  obtain ⟨D,hd,ed,_⟩ := lift_through_open_chart ek d.map d.emb
    (fun _ hx => tubeFinite (unionIn (.inl hx)))
  obtain ⟨C,hc,_,oc⟩ := lift_through_open_chart ek d.chart d.openEmb.isEmbedding tubeFinite
  have onB (q : Square) : k (B q)=j (B q) := fixed (.inl (mem_range_self q))
  have onD (x : Space) : x∈range D ↔ k x∈range d.map :=
    ⟨fun ⟨z,h⟩ => ⟨z,(hd z).symm.trans (congrArg k h)⟩,
      fun ⟨z,h⟩ => ⟨z,ek.injective ((hd z).trans h)⟩⟩
  have onS : k '' S=j '' S := image_congr (fun _ h => fixed (.inr h))
  have rangeB : range (k ∘ B)=range (j ∘ B) := congrArg range (funext onB)
  have rangeD : range (k ∘ D)=range d.map := congrArg range (funext hd)
  have boundary : range (D ∘ rimIn)=S := by
    apply ek.injective.image_injective
    rw [←range_comp,onS,←d.boundary]
    exact congrArg range (funext (fun w => hd (rimIn w)))
  let disk : AvoidingDisk S B := ⟨D,ed,boundary,fun q => by rw [onD,onB]; exact d.contact q⟩
  have mid : range (fun q : Cylinder => track C q.1.val q.2)=range D ∪ range B := by
    apply ek.injective.image_injective
    rw [image_union,←range_comp,←range_comp,←range_comp,rangeD,rangeB,←d.middle]
    exact congrArg range (funext (fun q => hc ((q.1.val,0),q.2)))
  have link : range (A false)∪range (A true)⊆K := by
    rw [←std.forward_surgery]
    rintro _ (⟨s,_⟩|⟨q,_,rfl⟩)
    · exact .inr s
    · exact .inl (mem_range_self q)
  have onA (e : Bool) (w) : k (A e w)=j (A e w) := by
    apply fixed; cases e
    · exact link (.inl (mem_range_self w))
    · exact link (.inr (mem_range_self w))
  refine ⟨disk,⟨⟨C,oc d.openEmb,mid,fun e => ?_⟩⟩⟩
  apply ek.injective.image_injective
  rw [←range_comp,←range_comp,show range (k ∘ A e)=range (j ∘ A e) from congrArg range (funext (onA e)),←d.rims e]
  exact congrArg range (funext (fun w => hc (((face e).val,0),w)))

theorem tubed_spanning_disks_of_spherical (disks : SphericalSpanningDiskSupply) :
    TubedSpanningDiskSupply := by
  let o : AmbientThreeSphere := ⟨EuclideanSpace.single (0 : Fin 4) (1:ℝ),by
    simp [mem_sphere_zero_iff_norm]⟩
  intro J S A i std rails
  have sphere := compactified_presentation o J std rails
  obtain ⟨d⟩ := disks o _ _ _ i sphere (polyhedral_band_charts sphere)
  exact spanning_disk_from_sphere o J std d

theorem manuscript_of_spherical_disks_and_collared_dehn (disks : SphericalSpanningDiskSupply)
    (dehn : CollaredDehnLemma) : Manuscript.ManuscriptClaim :=
  manuscript_of_collared_dehn (tubed_spanning_disks_of_spherical disks) dehn

end
end TrexagonTransfer.BandAnnulus
