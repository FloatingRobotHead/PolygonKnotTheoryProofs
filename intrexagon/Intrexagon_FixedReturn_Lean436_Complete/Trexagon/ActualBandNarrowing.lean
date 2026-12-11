import TrexagonCompat
import SmoothPhysicalBand
import BandNarrowingSurgery

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private strand_in_disk nonvanishing_strand from CrossingBands

private theorem physicalBandFlatten_axis (box : (ℝ × ℂ) ≃ₜ Space)
    (k : ℝ) (nz : k≠0) (z : ℝ) :
    physicalBandFlatten box k nz (box (z,0))=RectanglePush.point z 0 := by
  change (Cone.sourceSlabChart 0 0 1 (by norm_num)).symm
    (bandFlatten k nz (box.symm (box (z,0))))=_
  rw [Homeomorph.symm_apply_apply]
  ext j
  fin_cases j <;> simp [bandFlatten,Cone.sourceSlabChart,RectanglePush.point]

private theorem physicalBand_unit {k : ℝ} (small : |k|<1/4) (p : Time × Time) :
    ‖(p.2:ℂ)*crossingStrand k p.1‖≤1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.2.property.1]
  exact mul_le_one₀ p.2.property.2 (norm_nonneg _) (strand_in_disk small p.1).le

private theorem physicalBand_trace {box : (ℝ × ℂ) ≃ₜ Space} {k : ℝ}
    (nz : k≠0) (small : |k|<1/4) {S : Set Space}
    (trace : ∀ z : Time, ∀ y : ℂ, ‖y‖≤1 →
      (box (z.val,y)∈S ↔ y=0 ∨ y=crossingStrand k z)) :
    ∀ p : Time × Time, (box ∘ chordBand k) p∈S ↔ p.2=0 ∨ p.2=1 := by
  rintro ⟨z,u⟩
  change box (z.val,(u:ℂ)*crossingStrand k z)∈S ↔ _
  rw [trace z _ (physicalBand_unit small (z,u))]
  constructor
  · rintro (eq|eq)
    · exact Or.inl (Subtype.ext (Complex.ofReal_injective
        ((mul_eq_zero.mp eq).resolve_right (nonvanishing_strand nz z))))
    · exact Or.inr (Subtype.ext (Complex.ofReal_injective
        (mul_right_cancel₀ (nonvanishing_strand nz z) (eq.trans (one_mul _).symm))))
  · rintro (rfl|rfl) <;> simp

namespace MarkedCrossingChart
variable {K : AnalyticKnot} {E : OneHole.Event K} (C : MarkedCrossingChart E.toCrossingWindow)

noncomputable def narrowingRemote (s : ℝ) : Set Space :=
  (K.curve '' E.D.retainedParams s ∪ spectatorEdges E.D C.i) ∪
    edge (K.curve E.a) (K.curve s) '' Icc 0 1

theorem narrowingRemote_compact (s : ℝ) : IsCompact (C.narrowingRemote s) := by
  apply IsCompact.union
  · apply IsCompact.union
    · exact (E.D.compact_params s).image ((K.analytic.contDiff (n:=1)).continuous)
    · apply (E.D.sites.erase C.i).finite_toSet.isCompact_biUnion
      intro j _
      exact isCompact_Icc.image (show Continuous (edge (K.curve (E.D.cut j).1)
        (K.curve (E.D.cut j).2)) by unfold edge; fun_prop)
  · exact isCompact_Icc.image (by unfold edge; fun_prop)

theorem actual_band_narrowing (geometry : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝[≠] E.b,
      let B := C.box s ∘ chordBand (C.height s)
      Topology.IsEmbedding B ∧ ∀ q : Time, q.val<1 →
        let N := narrowBand B q
        let S := bandKnot (bandOutside B (E.D.family s) ∪ lowerBandCaps B q) N
        Topology.IsEmbedding N ∧ AmbientIsotopic (E.D.family s) S ∧
          bandSmoothing N S=bandSmoothing B (E.D.family s) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 :=
    C.height.continuous.abs.continuousAt.eventually_lt_const
      (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.local_tangle,C.cylinder_trace.filter_mono nhdsWithin_le_nhds,
    C.marks.filter_mono nhdsWithin_le_nhds,geometry.nearby.filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds] with s model trace marks geom small
  have nz : C.height s≠0 := by
    intro zero
    let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
    have vanishes : crossingStrand (C.height s) mid=0 := by
      rw [zero]; apply Complex.ext <;> norm_num [crossingStrand,mid]
    obtain ⟨H,_,_,move,_⟩ := model
    have e := (move mid).2
    rw [vanishes] at e
    have impossible := congrArg Prod.snd (e.symm.trans (move mid).1)
    simp [halfTurn] at impossible
  let B := C.box s ∘ chordBand (C.height s)
  have embedded : Topology.IsEmbedding B := (C.box s).isEmbedding.comp (chordBand_isEmbedding nz)
  have bandTrace := physicalBand_trace nz small trace
  refine ⟨embedded,?_⟩
  intro q qsmall
  let flat := physicalBandFlatten (C.box s) (C.height s) nz
  let remote := flat '' C.narrowingRemote s
  have closed : IsClosed remote := ((C.narrowingRemote_compact s).image flat.continuous).isClosed
  have clear : Disjoint (RectanglePush.rectangle q.val) remote := by
    apply Set.disjoint_left.mpr
    rintro _ rect ⟨y,hy,rfl⟩
    let z : Time := ⟨flat y 0,rect.2.1⟩
    let u : Time := ⟨flat y 1,rect.2.2.1,rect.2.2.2.trans q.property.2⟩
    have uone : u.val<1 := rect.2.2.2.trans_lt qsmall
    have eq : flat y=flatBand (z,u) := by
      ext j
      fin_cases j
      · rfl
      · rfl
      · exact rect.1
    have original : y=B (z,u) := flat.injective
      (eq.trans (physicalBandFlatten_rectangle (C.box s) (C.height s) nz (z,u)).symm)
    rw [original] at hy
    rcases hy with other|returning
    · exact Set.disjoint_left.mp geom.1
        ⟨(z.val,(u:ℂ)*crossingStrand (C.height s) z),
          ⟨z.property,by simpa using! physicalBand_unit small (z,u)⟩,rfl⟩ other
    · have same := (geom.2 z _ (physicalBand_unit small (z,u))).1 returning
      have one : u.val=1 := Complex.ofReal_injective
        (mul_right_cancel₀ (nonvanishing_strand nz z) (same.trans (one_mul _).symm))
      exact uone.ne one
  have covered : flat '' (bandOutside B (E.D.family s) ∪ bandRail B 1) ⊆
      remote ∪ RectanglePush.baseTails := by
    rintro _ ⟨x,hx,rfl⟩
    rcases hx with outside|⟨z,rfl⟩
    · have membership :
          (x∈K.curve '' E.D.retainedParams s ∨
            x∈edge (K.curve s) (K.curve E.a) '' Icc 0 1) ∨ x∈E.D.segments := outside.1
      rcases membership with (source|returning)|cuts
      · exact Or.inl ⟨x,Or.inl (Or.inl source),rfl⟩
      · obtain ⟨t,ht,rfl⟩ := returning
        refine Or.inl ⟨_,Or.inr ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩,rfl⟩
        unfold edge
        module
      · obtain ⟨j,hj,cut⟩ := mem_iUnion₂.mp cuts
        by_cases same : j=C.i
        · subst j
          obtain ⟨t,ht,rfl⟩ := cut
          let z : ℝ := (1-(t-C.v-C.shift s)/C.radius)/2
          have parameter : C.v+C.shift s+C.radius*(1-2*z)=t := by
            dsimp [z]
            field_simp [C.positive.ne'] <;> ring
          have axis := geometry.globalAxis s z
          rw [parameter] at axis
          have off : z∉Icc (0:ℝ) 1 := by
            intro hz
            apply outside.2
            refine ⟨(⟨z,hz⟩,0),?_⟩
            simpa [B,chordBand] using! axis
          have tail : z≤0 ∨ 1≤z := by
            by_cases low : z≤0
            · exact Or.inl low
            · exact Or.inr (le_of_not_gt fun high => off ⟨le_of_lt (lt_of_not_ge low),high.le⟩)
          have value : flat (edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) t)=
              RectanglePush.point z 0 := by
            rw [←axis]
            exact physicalBandFlatten_axis (C.box s) (C.height s) nz z
          right
          rw [value]
          exact ⟨rfl,rfl,tail⟩
        · exact Or.inl ⟨x,Or.inl (Or.inr
            (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨same,hj⟩,cut⟩)),rfl⟩
    · have onReturn : B (z,1)∈edge (K.curve E.a) (K.curve s) '' Icc 0 1 := by
        refine ⟨_,Ioo_subset_Icc_self (marks z).2.1,?_⟩
        simpa [B,chordBand] using! (marks z).2.2.2.symm
      exact Or.inl ⟨_,Or.inr onReturn,rfl⟩
  have move := physical_band_narrowing (C.box s) (C.height s) nz q
    (bandOutside B (E.D.family s)) closed clear covered
  have original : bandKnot (bandOutside B (E.D.family s)) B=E.D.family s :=
    bandKnot_bandOutside B (E.D.family s) bandTrace
  rw [original] at move
  exact ⟨narrowBand_embedding B embedded q qsmall,move,
    narrowBand_surgery_unchanged B embedded.injective (E.D.family s) q⟩

end MarkedCrossingChart
end
end Trefoil.Tangle
