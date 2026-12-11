import TrexagonCompat
import Trefoil.BandExteriorArcs
import Trefoil.CommonSurgery

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric Topology
open scoped Topology
noncomputable section
open private strand_in_disk from CrossingBands
open private end_strand_norm from MarkedChordEvent

theorem exterior_arcs_in_closed_cylinder {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b,
      (∀ (e : Bool) (t : Time), C.exteriorArc s e t∈C.box s '' cylinder ↔ t=0 ∨ t=1) ∧
      C.box s '' cylinderExterior (C.box s) (E.D.family s)=
        range (C.exteriorArc s false) ∪ range (C.exteriorArc s true) := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.exterior_arcs_of_surgery,C.common_oriented_surgery,
    (small.and (C.cylinder_trace.and C.endCap_meets_family)).filter_mono nhdsWithin_le_nhds,
    C.original_exterior_near.filter_mono nhdsWithin_le_nhds,C.smoothingCircles_bandSurgery] with s arcs common h orig surgery
  let D := C.box s
  let k := C.height s
  have side := (common k h.1).2.2
  have inK (e : Bool) (t : Time) : C.exteriorArc s e t ∈ E.D.family s ∩ range (C.smoothingCircle s e) :=
    (arcs.1 e).2.2.2.1.le (mem_range_self t)
  have faceEnd (e : Bool) : face e=0 ∨ face e=1 := by cases e <;> simp [face]
  have capInside (e : Bool) (u : Time) : C.endCap s (face e) u∈D '' cylinder := by
    refine ⟨_,⟨(face e).property,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩
    change ‖(u.val:ℂ)*crossingStrand k (face e)‖≤1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans (end_strand_norm k _ (faceEnd e))
  have touches (e : Bool) (t : Time) : C.exteriorArc s e t∈D '' cylinder ↔ t=0 ∨ t=1 := by
    constructor
    · rintro ⟨⟨a,w⟩,hw,eq⟩
      let z : Time := ⟨a,hw.1⟩
      have kn : D (z.val,w)∈E.D.family s := eq ▸ (inK e t).1
      have inside := (h.2.1 z w (mem_closedBall_zero_iff.mp hw.2)).mp kn
      have onBand : ∃ u : Time, D (chordBand k (z,u))=C.exteriorArc s e t := by
        rcases inside with hz|hz
        · exact ⟨0,by simpa [chordBand,z,hz] using! eq⟩
        · exact ⟨1,by simpa [chordBand,z,hz] using! eq⟩
      obtain ⟨u,hu⟩ := onBand
      have zEq : z=face e := (side e (z,u)).mp (by
        change D (chordBand k (z,u))∈_
        rw [hu]; exact (inK e t).2)
      have capEq : C.endCap s (face e) u=C.exteriorArc s e t := by
        rw [←zEq]; exact hu
      have incid := (h.2.2 e u).mp (capEq ▸ (inK e t).1)
      rcases incid with rfl|rfl
      · exact .inr ((arcs.1 e).1.injective (capEq.symm.trans (arcs.1 e).2.2.1.symm))
      · exact .inl ((arcs.1 e).1.injective (capEq.symm.trans (arcs.1 e).2.1.symm))
    · rintro (rfl|rfl)
      · rw [(arcs.1 e).2.1]; exact capInside e 1
      · rw [(arcs.1 e).2.2.1]; exact capInside e 0
  refine ⟨touches,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have link := orig.2.2 (mem_image_of_mem D hp)
    rw [surgery] at link
    rcases link with l|r
    · exact .inl ((arcs.1 false).2.2.2.1.ge ⟨hp.1,l⟩)
    · exact .inr ((arcs.1 true).2.2.2.1.ge ⟨hp.1,r⟩)
  · have ext (e : Bool) (t : Time) : C.exteriorArc s e t∈D '' cylinderExterior D (E.D.family s) := by
      let x := C.exteriorArc s e t
      let p := D.symm x
      have back : D p=x := D.apply_symm_apply x
      have onKnot : D p∈E.D.family s := by rw [back]; exact (inK e t).1
      refine ⟨p,⟨onKnot,?_⟩,back⟩
      change p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖
      by_contra! interior
      have cond : p∈cylinder := ⟨⟨interior.1.le,interior.2.1.le⟩,mem_closedBall_zero_iff.mpr interior.2.2.le⟩
      have tEnd := (touches e t).mp ⟨p,cond,back⟩
      have atFace : p.1=(face e).val := by
        rcases tEnd with rfl|rfl
        · exact congrArg Prod.fst (D.injective (back.trans (arcs.1 e).2.1))
        · exact congrArg Prod.fst (D.injective (back.trans (arcs.1 e).2.2.1))
      rcases faceEnd e with hz|hz <;> rw [hz] at atFace
      · exact interior.1.ne' atFace
      · exact interior.2.1.ne atFace
    rintro _ (⟨t,rfl⟩|⟨t,rfl⟩)
    · exact ext false t
    · exact ext true t

end
end Trefoil.Tangle.MarkedCrossingChart
