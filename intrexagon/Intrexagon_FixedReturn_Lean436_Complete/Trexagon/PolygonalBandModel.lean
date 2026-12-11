import TrexagonCompat
import IntervalSource

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
noncomputable section

theorem FiniteSegments.union {A B : Set Space} (ha : FiniteSegments A) (hb : FiniteSegments B) :
    FiniteSegments (A ∪ B) := by
  obtain ⟨n,p,q,rfl⟩ := ha
  obtain ⟨m,v,w,rfl⟩ := hb
  refine ⟨n+m,Fin.append p v,Fin.append q w,?_⟩
  ext x
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro (⟨i,hi⟩|⟨j,hj⟩)
    · exact ⟨i.castAdd m,by simpa only [Fin.append_left] using! hi⟩
    · exact ⟨j.natAdd n,by simpa only [Fin.append_right] using! hj⟩
  · rintro ⟨k,h⟩
    revert h
    refine Fin.addCases (fun i hi => Or.inl ⟨i,?_⟩) (fun j hj => Or.inr ⟨j,?_⟩) k
    · simpa only [Fin.append_left] using! hi
    · simpa only [Fin.append_right] using! hj

private theorem segment_of_affine (L : ℝ →ᵃ[ℝ] Space) :
    FiniteSegments (range (fun t : Time => L t.val)) := by
  apply finite_segments_of_PL
  exact ⟨1,fun _ => 0,fun _ => 1,fun _ => zero_le_one,
    fun t => ⟨0,t.property⟩,fun _ => ⟨L,fun _ _ => rfl⟩⟩

private theorem affine_edge (p v : ℝ × ℂ) :
    FiniteSegments (range (fun t : Time => packLinear (p+t.val • v))) := by
  let L := packLinear.toLinearMap.toAffineMap.comp (AffineMap.lineMap p (p+v))
  have act (t : Time) : L t.val = packLinear (p+t.val • v) := by
    change packLinear (AffineMap.lineMap p (p+v) t.val) = _
    rw [AffineMap.lineMap_apply_module',add_sub_cancel_left,add_comm]
  simpa only [act] using! segment_of_affine L

private theorem ends (x : Time) : FiniteSegments (range (fun t : Time => rectangle (x,t))) := by
  have eq (t : Time) : rectangle (x,t) = packLinear (((x.val,0):ℝ × ℂ) + t.val • (0,1)) := by
    apply congrArg packLinear
    ext <;> simp [coord,Complex.real_smul]
  simpa only [eq] using! affine_edge (x.val,0) (0,1)

private theorem rail (y : Time) : FiniteSegments (range (fun t : Time => rectangle (t,y))) := by
  have eq (t : Time) : rectangle (t,y) = packLinear (((0,(y.val:ℂ)):ℝ × ℂ) + t.val • (1,0)) := by
    apply congrArg packLinear
    ext <;> simp [coord]
  simpa only [eq] using! affine_edge (0,(y.val:ℂ)) (1,0)

private theorem rails : FiniteSegments (rectangle '' {p | p.2=0 ∨ p.2=1}) := by
  have eq : rectangle '' {p | p.2=0 ∨ p.2=1} =
      range (fun t : Time => rectangle (t,0)) ∪ range (fun t : Time => rectangle (t,1)) := by
    ext x
    constructor
    · rintro ⟨⟨t,y⟩,hy,rfl⟩
      rcases hy with h|h
      · exact Or.inl ⟨t,by simpa using! congrArg (fun z => rectangle (t,z)) h.symm⟩
      · exact Or.inr ⟨t,by simpa using! congrArg (fun z => rectangle (t,z)) h.symm⟩
    · rintro (⟨t,rfl⟩|⟨t,rfl⟩)
      exacts [⟨(t,0),Or.inl rfl,rfl⟩,⟨(t,1),Or.inr rfl,rfl⟩]
  rw [eq]
  exact (rail 0).union (rail 1)

theorem polygonal_model (source : LocalIntervalStraightening) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {a : Bool → CircleMap} {i : Bool} (s : StandardBandSum S (J ∘ coord) a i)
    (near : RailNeighborhood S J) :
    ∃ G : Space ≃ₜ Space, (∀ p, G ((J ∘ coord) p) = rectangle p) ∧
      (∀ e, FiniteSegments (G '' range (a e))) ∧ FiniteSegments (G '' S) := by
  obtain ⟨G,X,frame,still,moved⟩ := straightened_frame (polygonal_from_local_interval source) J s near
  refine ⟨G,still,?_,?_⟩
  · intro e
    rw [frame.components e,image_union]
    exact (moved e).union (by
      rw [←range_comp]
      change FiniteSegments (range (fun u : Time => G ((J ∘ coord) (face e,u))))
      simpa only [still] using! ends (face e))
  · rw [frame_sum_decomposition frame,image_union,image_union,←image_comp]
    have eq : G ∘ (J ∘ coord) = rectangle := funext still
    rw [eq]
    exact rails.union ((moved false).union (moved true))

end
end TrexagonTransfer.PlanarBand.Direct
