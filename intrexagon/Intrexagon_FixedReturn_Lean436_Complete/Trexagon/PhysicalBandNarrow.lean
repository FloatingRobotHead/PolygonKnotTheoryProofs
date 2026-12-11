import TrexagonCompat
import PhysicalBandPush

namespace Trefoil.Tangle
open Set
open scoped Topology
noncomputable section

noncomputable def raisedWidth (q u : Time) : Time :=
  ⟨q.val+(1-q.val)*u.val,by
    constructor
    · nlinarith [q.property.1,q.property.2,u.property.1]
    · nlinarith [q.property.2,u.property.2]⟩

theorem raisedWidth_continuous (q : Time) : Continuous (raisedWidth q) := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] theorem raisedWidth_zero (q : Time) : raisedWidth q 0=q := by
  apply Subtype.ext
  simp [raisedWidth]

@[simp] theorem raisedWidth_one (q : Time) : raisedWidth q 1=1 := by
  apply Subtype.ext
  simp [raisedWidth]

theorem raisedWidth_range (q : Time) : range (raisedWidth q)=Icc q 1 := by
  ext u
  constructor
  · rintro ⟨v,rfl⟩
    constructor
    · change q.val≤q.val+(1-q.val)*v.val
      nlinarith [q.property.2,v.property.1]
    · exact (raisedWidth q v).property.2
  · intro hu
    by_cases atOne : q=1
    · subst q
      have same : u=1 := le_antisymm hu.2 hu.1
      exact ⟨0,by simpa using! same.symm⟩
    · have positive : 0<1-q.val := by
        apply sub_pos.mpr
        exact lt_of_le_of_ne q.property.2 (fun eq => atOne (Subtype.ext eq))
      let v : Time := ⟨(u.val-q.val)/(1-q.val),
        div_nonneg (sub_nonneg.mpr hu.1) positive.le,
        (div_le_one positive).mpr (by linarith [u.property.2])⟩
      refine ⟨v,Subtype.ext ?_⟩
      change q.val+(1-q.val)*((u.val-q.val)/(1-q.val))=u.val
      field_simp [positive.ne'] <;> ring

noncomputable def narrowBand (B : Time × Time → Space) (q : Time) (p : Time × Time) : Space :=
  B (p.1,raisedWidth q p.2)

noncomputable def bandRail (B : Time × Time → Space) (u : Time) : Set Space :=
  range (fun z : Time => B (z,u))

noncomputable def bandCaps (B : Time × Time → Space) : Set Space :=
  range (fun u : Time => B (0,u)) ∪ range (fun u : Time => B (1,u))

noncomputable def lowerBandCaps (B : Time × Time → Space) (q : Time) : Set Space :=
  ((fun u : Time => B (0,u)) '' Icc 0 q) ∪ ((fun u : Time => B (1,u)) '' Icc 0 q)

noncomputable def bandKnot (outside : Set Space) (B : Time × Time → Space) : Set Space :=
  outside∪bandRail B 0∪bandRail B 1

noncomputable def bandSmoothed (outside : Set Space) (B : Time × Time → Space) : Set Space :=
  outside∪bandCaps B

@[simp] theorem narrowBand_rail_zero (B : Time × Time → Space) (q : Time) :
    bandRail (narrowBand B q) 0=bandRail B q := by
  simp [bandRail,narrowBand]

@[simp] theorem narrowBand_rail_one (B : Time × Time → Space) (q : Time) :
    bandRail (narrowBand B q) 1=bandRail B 1 := by
  simp [bandRail,narrowBand]

theorem narrowBand_embedding (B : Time × Time → Space) (embedded : Topology.IsEmbedding B)
    (q : Time) (qsmall : q.val<1) : Topology.IsEmbedding (narrowBand B q) := by
  apply embedded.comp
  apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
  · exact continuous_fst.prodMk ((raisedWidth_continuous q).comp continuous_snd)
  · rintro ⟨z,u⟩ ⟨w,v⟩ same
    have first := congrArg Prod.fst same
    have second := congrArg (fun p : Time × Time => p.2.val) same
    refine Prod.ext first (Subtype.ext ?_)
    change q.val+(1-q.val)*u.val=q.val+(1-q.val)*v.val at second
    exact mul_left_cancel₀ (sub_pos.mpr qsmall).ne' (add_left_cancel second)

theorem narrowBand_caps (B : Time × Time → Space) (q : Time) :
    bandCaps (narrowBand B q)=
      ((fun u : Time => B (0,u)) '' Icc q 1) ∪ ((fun u : Time => B (1,u)) '' Icc q 1) := by
  rw [bandCaps,←raisedWidth_range q]
  simp only [←range_comp,Function.comp_def,narrowBand]

theorem narrowBand_smoothing_unchanged (outside : Set Space)
    (B : Time × Time → Space) (q : Time) :
    bandSmoothed (outside∪lowerBandCaps B q) (narrowBand B q)=bandSmoothed outside B := by
  have complete : Icc (0:Time) q∪Icc q 1=univ := by
    ext u
    simp only [mem_union,mem_Icc,mem_univ,iff_true]
    rcases le_total u q with le|ge
    · exact Or.inl ⟨u.property.1,le⟩
    · exact Or.inr ⟨ge,u.property.2⟩
  have one (z : Time) : ((fun u : Time => B (z,u)) '' Icc 0 q) ∪
      ((fun u : Time => B (z,u)) '' Icc q 1)=range (fun u : Time => B (z,u)) := by
    rw [←image_union,complete,image_univ]
  rw [bandSmoothed,bandSmoothed,narrowBand_caps,lowerBandCaps,bandCaps]
  calc
    _ = outside∪(((fun u : Time => B (0,u)) '' Icc 0 q) ∪
      ((fun u : Time => B (0,u)) '' Icc q 1)) ∪
      (((fun u : Time => B (1,u)) '' Icc 0 q) ∪
      ((fun u : Time => B (1,u)) '' Icc q 1)) := by ac_rfl
    _ = _ := by rw [one,one,union_assoc]

theorem physical_band_narrowing
    (box : (ℝ × ℂ) ≃ₜ Space) (k : ℝ) (nonzero : k≠0)
    (q : Time) (outside : Set Space) {remote : Set Space}
    (closed : IsClosed remote)
    (clear : Disjoint (RectanglePush.rectangle q.val) remote)
    (covered : physicalBandFlatten box k nonzero ''
      (outside∪bandRail (box ∘ chordBand k) 1)⊆remote∪RectanglePush.baseTails) :
    AmbientIsotopic (bandKnot outside (box ∘ chordBand k))
      (bandKnot (outside∪lowerBandCaps (box ∘ chordBand k) q)
        (narrowBand (box ∘ chordBand k) q)) := by
  have move := (physical_band_disk_push box k nonzero q
    (outside∪bandRail (box ∘ chordBand k) 1) closed clear covered).forget
  have old : (outside∪bandRail (box ∘ chordBand k) 1)∪bandBase box k=
      bandKnot outside (box ∘ chordBand k) := by
    simp only [bandBase,bandKnot,bandRail,Function.comp_def]
    ac_rfl
  have new : (outside∪bandRail (box ∘ chordBand k) 1)∪bandPushedBase box k q=
      bandKnot (outside∪lowerBandCaps (box ∘ chordBand k) q)
        (narrowBand (box ∘ chordBand k) q) := by
    simp only [bandKnot,narrowBand_rail_zero,narrowBand_rail_one,bandPushedBase,
      bandRail,lowerBandCaps,Function.comp_def,narrowBand,raisedWidth_zero,raisedWidth_one]
    ac_rfl
  rw [old,new] at move
  exact move

end
end Trefoil.Tangle
