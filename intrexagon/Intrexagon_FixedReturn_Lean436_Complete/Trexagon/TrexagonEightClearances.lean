import TrexagonCompat
import TrexagonAlignedCornerClearance
import TrexagonSpectatorBuffers

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Metric Tangle PhysicalWall

private theorem sweep_union_parts (B : Space) (U V : Set Space) :
    AlignedCut.sweep B (U ∪ V) = AlignedCut.sweep B U ∪ AlignedCut.sweep B V := by
  ext y
  constructor
  · rintro ⟨s,hs,x,h,rfl⟩
    rcases h with h|h
    · exact .inl ⟨s,hs,x,h,rfl⟩
    · exact .inr ⟨s,hs,x,h,rfl⟩
  · rintro (⟨s,hs,x,h,rfl⟩|⟨s,hs,x,h,rfl⟩)
    · exact ⟨s,hs,x,.inl h,rfl⟩
    · exact ⟨s,hs,x,.inr h,rfl⟩

theorem simultaneous_corner_buffers (K : AnalyticKnot) {a j t p : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (aj : a<j) (jt : j<t)
    (ex : Exposed K a) (ord : Aligned (source K a t) (axis K a t))
    (fan : Slide.SourceFan K a j) (hp : p∈Ioo (0:ℝ) 1)
    (hit : K.curve j-K.curve t=p • axis K a t) :
    ∃ ε>0, ∃ δ>0, ∀ l r b : ℝ, dist l j<δ → dist r j<δ → dist b t<δ →
      l<r → ∀ {v w m n m' n' : ℝ}, v∈Ioo (0:ℝ) 1 → w∈Ioo (0:ℝ) 1 →
      edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w →
      m∈Ioo (0:ℝ) 1 → n∈Ioo (0:ℝ) 1 → m'∈Ioo (0:ℝ) 1 → n'∈Ioo (0:ℝ) 1 →
      ∀ ZE ZL : Set Space, ZE ⊆ tube K a t (Ioc p 1) ε → ZL ⊆ tube K a t (Ico 0 p) ε →
      let x := edge (K.curve l) (K.curve r) v
      let E := (asymmetricCorner x (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1) ∪ ZE
      let L := (asymmetricCorner x (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1) ∪ ZL
      Disjoint (AlignedCut.sweep (K.curve b) L) (shortcut K a l ∪ E) ∧
        Disjoint (AlignedCut.sweep (K.curve b) (shortcut K r b)) E := by
  let u := (t-j)/(t-a)
  have ta := sub_pos.mpr ht.1
  have ut : u∈Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr jt) ta,(div_lt_one ta).mpr (by linarith)⟩
  have station : (1-u)*t+u*a=j := by dsimp [u]; field_simp [ta.ne'] <;> ring
  have inc : source K a t u=p • axis K a t := by simpa only [source,station] using! hit
  obtain ⟨ε,ep,δ,dp,sites⟩ := spectator_buffer_clearances K ha ht ex ord ut hp inc
  dsimp only at sites
  rw [station] at sites
  obtain ⟨d,dd,corners⟩ := aligned_corner_clearance K ha ht jt ex ord fan hp hit
  refine ⟨ε,ep,min d δ,lt_min dd dp,?_⟩
  intro l r b el er eb lr v w m n m' n' hv hw cp hm hn hm' hn' ZE ZL ze zl
  obtain ⟨gc,gs,gg⟩ := corners l r b (el.trans_le (min_le_left ..))
    (er.trans_le (min_le_left ..)) (eb.trans_le (min_le_left ..)) lr hv hw cp hm hn hm' hn'
  obtain ⟨ec,lc⟩ := sites l r b (el.trans_le (min_le_right ..)) (er.trans_le (min_le_right ..))
    (eb.trans_le (min_le_right ..)) (Ioo_subset_Icc_self hv) hm hn hm' hn' ZE ZL ze zl
  dsimp only
  rw [sweep_union_parts] at ec ⊢
  obtain ⟨sz,gz⟩ := disjoint_union_left.mp ec
  refine ⟨disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨gc,disjoint_union_right.mpr ⟨gg,gz⟩⟩,?_⟩,
    disjoint_union_right.mpr ⟨gs,sz⟩⟩
  simpa only [union_assoc] using! lc

end Trefoil.OneHole.Extraction.DirectAligned
