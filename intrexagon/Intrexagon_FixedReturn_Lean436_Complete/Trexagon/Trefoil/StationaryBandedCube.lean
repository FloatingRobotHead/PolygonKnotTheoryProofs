import TrexagonCompat
import Trefoil.StationarySwitchBand

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Topology Chunk9 PhysicalWall
open scoped Topology
open private finite_positive_lower from RegularGeneralFinite
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ} {n : ℕ}

structure StationaryBands (P : StationaryResolutionCube K a t n) where
  width : ℝ
  positive : 0<width
  bands : ∀ (j : Fin n) (bits : Fin n → Bool),
    let b := SourceBumps.corner P.amplitude bits
    let B := P.diagram.switchBand j width (b j)
    IsEmbedding B ∧ range B ⊆ P.diagram.room j ∧
    (∀ k, k≠j → Disjoint (range B) (closure (P.diagram.room k))) ∧
    ∀ v : Time,
      let x := width*(2*(v:ℝ)-1)
      B (v,0)=edge (K.curve a) (K.curve t) ((P.diagram.chart j).fraction t+x) ∧
      B (v,1)=P.diagram.bent b (P.diagram.site j+x) ∧
      B (v,0)∈P.diagram.resolve P.amplitude bits ∧ B (v,1)∈P.diagram.resolve P.amplitude bits

theorem stationary_banded_cube (R : ContactRuling K a t) (fixed : FixedFocalHits R.tracking)
    (sel : Selected K a t i) (aligned : Aligned (PhysicalWall.source K a t) (PhysicalWall.axis K a t)) :
    ∃ n, ∃ P : StationaryResolutionCube K a t n,
      Nonempty (StationaryRoomProtection P) ∧ Nonempty (StationaryBands P) := by
  classical
  obtain ⟨m,P₀,⟨G⟩⟩ := stationary_cube_with_room_protection R fixed sel aligned
  let D := P₀.diagram
  choose ε εp data using D.small_switch_bands
  obtain ⟨d,dp,below⟩ := finite_positive_lower ε εp
  have turn := sel.loss.in_source_turn
  obtain ⟨E,loc⟩ := sel.loss 1 one_pos
  have regular : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s := by
    filter_upwards [Ioo_mem_nhds loc.bracket.2.1 loc.bracket.2.2.1] with s hs ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact (loc.before s ⟨hs.1.le,lt⟩).1
    · exact (loc.after s ⟨gt,hs.2.le⟩).1
  have endInd := R.stationary_line_transverse fixed (u:=t) (z:=1) ⟨turn.1.le,turn.2.le⟩ (by simp [edge])
  have anchorInd := R.stationary_line_transverse fixed (u:=a) (z:=0) ⟨le_rfl,by linarith [turn.1]⟩ (by simp [edge])
  obtain ⟨ρ,rp,small,embed,support,disc,compare⟩ := D.physical_resolution_below dp turn anchorInd endInd regular
  let P : StationaryResolutionCube K a t m := ⟨D,P₀.ordered,ρ,rp,embed,support,disc,compare⟩
  let G' : StationaryRoomProtection P := ⟨G.fraction,G.proper,G.location,G.distinct,G.margin,G.positive,G.clearance⟩
  refine ⟨m,P,⟨G'⟩,⟨⟨d,dp,?_⟩⟩⟩
  intro j bits
  let b := SourceBumps.corner ρ bits
  have absHeight : |b j|=ρ := by cases sign : bits j <;> simp [b,SourceBumps.corner,sign,abs_of_pos rp]
  have hn : b j≠0 := fun zero => rp.ne' (by simpa [zero] using! absHeight.symm)
  obtain ⟨emb,room,others,rails⟩ := data j d ⟨dp,below j⟩ (b j) (absHeight ▸ small.trans (below j)) hn
  refine ⟨emb,room,others,?_⟩
  intro v
  let x := d*(2*(v:ℝ)-1)
  obtain ⟨src,chord,lo,hi⟩ := rails v b
  rw [Function.update_eq_self] at hi
  refine ⟨lo,hi,?_,?_⟩
  · rw [lo]
    apply mem_iUnion.mpr
    refine ⟨true,⟨⟨_,Ioo_subset_Icc_self chord⟩,?_⟩⟩
    have ends := D.endpoints_fixed.self_of_nhds b
    change edge (D.bent b a) (D.bent b t) _=_
    rw [D.bent_at_anchor,ends]
  · rw [hi]
    let u := (D.site j+x-a)/(t-a)
    have tp := sub_pos.mpr turn.1
    have hs : D.site j+x∈Ioo a t := src
    have hu : u∈Icc (0:ℝ) 1 := ⟨(div_pos (sub_pos.mpr hs.1) tp).le,((div_lt_one tp).mpr (by linarith [hs.2])).le⟩
    apply mem_iUnion.mpr
    refine ⟨false,⟨⟨u,hu⟩,?_⟩⟩
    change D.bent b (a+u*(t-a))=D.bent b (D.site j+x)
    apply congrArg (D.bent b)
    dsimp only [u]; field_simp <;> ring

end
end Trefoil.OneHole.Extraction
