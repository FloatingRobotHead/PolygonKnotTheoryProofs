import TrexagonCompat
import Trefoil.BandLevelContinuation
import Trefoil.IsolatedBandSphere

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

theorem MarkedCrossingChart.split_sphere_spans_band {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) : ∀ᶠ s in 𝓝 E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ),
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      ∃ Z : Set (Time × Time), IsCompact Z ∧ IsConnected Z ∧
        (∀ p∈Z, W (C.box s (chordBand (C.height s) p))∈sphere 0 r) ∧
        (∃ x : Time, (x,0)∈Z) ∧ ∃ x : Time, (x,1)∈Z := by
  filter_upwards [C.smoothingCircles_trace] with s tr
  intro W r inside outside
  have cont : Continuous (chordBand (C.height s)) := by unfold chordBand; fun_prop
  let f : C(Time × Time,ℝ) := ⟨fun p => r-‖W (C.box s (chordBand (C.height s) p))‖,
    continuous_const.sub (W.continuous.comp ((C.box s).continuous.comp cont)).norm⟩
  have hit (e : Bool) (u : Time) : C.box s (chordBand (C.height s) (MarkedCrossingChart.face e,u))∈range (C.smoothingCircle s e) := by
    rw [(tr.1 e).2]
    exact .inr ⟨u,rfl⟩
  obtain ⟨Z,comp,conn,level,left,right⟩ := connected_level_across_band f
    (fun u => sub_neg.mpr (lt_of_not_ge (fun h => outside (hit true u) (mem_closedBall_zero_iff.mpr h))))
    (fun u => sub_pos.mpr (mem_ball_zero_iff.mp (inside (hit false u))))
  exact ⟨Z,comp,conn,fun p hp => mem_sphere_zero_iff_norm.mpr (sub_eq_zero.mp (level p hp)).symm,left,right⟩

private theorem one_piece_spans {ι : Type*} [Fintype ι] (P : ι → Set (Time × Time))
    (closed : ∀ i, IsClosed (P i)) (apart : Pairwise (fun i j => Disjoint (P i) (P j)))
    {Z : Set (Time × Time)} (conn : IsConnected Z) (cover : Z⊆⋃ i, P i)
    {x y : Time} (lower : (x,0)∈Z) (upper : (y,1)∈Z) : ∃ i, (x,0)∈P i ∧ (y,1)∈P i := by
  classical
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover lower)
  let Q := ⋃ j∈(Finset.univ.erase i : Finset ι), P j
  have cq : IsClosed Q := isClosed_biUnion_finset (fun j _ => closed j)
  have dis : Disjoint (P i) Q := Set.disjoint_left.mpr (fun z h hQ => by
    obtain ⟨j,hj,g⟩ := mem_iUnion₂.mp hQ
    exact Set.disjoint_left.mp (apart (Finset.ne_of_mem_erase hj).symm) h g)
  have partition : Z⊆P i∪Q := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hz)
    by_cases h : j=i
    · exact .inl (h ▸ hj)
    · exact .inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩,hj⟩)
  have alt := isPreconnected_iff_subset_of_disjoint_closed.mp conn.isPreconnected (P i) Q (closed i) cq
    partition (by rw [dis.inter_eq,inter_empty])
  exact ⟨i,hi,(alt.resolve_right (fun h => Set.disjoint_left.mp dis hi (h lower))) upper⟩

theorem MarkedCrossingChart.split_sphere_has_spanning_piece {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) : ∀ᶠ s in 𝓝 E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ),
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      ∀ {ι : Type} [Fintype ι] (P : ι → Set (Time × Time)), (∀ i, IsClosed (P i)) →
        Pairwise (fun i j => Disjoint (P i) (P j)) →
        {p | W (C.box s (chordBand (C.height s) p))∈sphere 0 r}=⋃ i, P i →
        ∃ (j : ι) (x y : Time), (x,0)∈P j ∧ (y,1)∈P j := by
  filter_upwards [C.split_sphere_spans_band] with s span
  intro W r l h ι _ P closed apart decomp
  obtain ⟨Z,_,conn,level,⟨x,lo⟩,y,hi⟩ := span W r l h
  have cover : Z⊆⋃ i, P i := fun p hp => decomp ▸ level p hp
  obtain ⟨j,z,w⟩ := one_piece_spans P closed apart conn cover lo hi
  exact ⟨j,x,y,z,w⟩

noncomputable def ProperBandPiece (P : Set (Time × Time)) : Prop :=
  (∀ z∈P, z.2.val∈Ioo (0:ℝ) 1) ∨
    ∃ α : C(Time,Time × Time), Topology.IsEmbedding α ∧ range α=P ∧
      ∀ u : Time, u≠0 → u≠1 → (α u).2.val∈Ioo (0:ℝ) 1

theorem MarkedCrossingChart.spanning_arc_in_regular_split_intersection {K : AnalyticKnot}
    {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝 E.b, ∀ (W : Space ≃ₜ Space) (r : ℝ),
      MapsTo W (range (C.smoothingCircle s false)) (ball 0 r) →
      MapsTo W (range (C.smoothingCircle s true)) (closedBall 0 r)ᶜ →
      ∀ {ι : Type} [Fintype ι] (P : ι → Set (Time × Time)), (∀ i, IsClosed (P i)) →
        Pairwise (fun i j => Disjoint (P i) (P j)) →
        {p | W (C.box s (chordBand (C.height s) p))∈sphere 0 r}=⋃ i, P i →
        (∀ i, ProperBandPiece (P i)) →
        ∃ (α : C(Time,Time × Time)) (j : ι), Topology.IsEmbedding α ∧ range α=P j ∧
          (α 0).2=0 ∧ (α 1).2=1 ∧
          (∀ u : Time, u≠0 → u≠1 → (α u).2.val∈Ioo (0:ℝ) 1) ∧
          ∀ u, W (C.box s (chordBand (C.height s) (α u)))∈sphere 0 r := by
  filter_upwards [C.split_sphere_has_spanning_piece] with s span
  intro W r first last ι _ P closed apart level pieces
  obtain ⟨j,x,y,x0,y1⟩ := span W r first last P closed apart level
  have on {p} (hp : p∈P j) : W (C.box s (chordBand (C.height s) p))∈sphere 0 r :=
    (level.ge (mem_iUnion.mpr ⟨j,hp⟩))
  rcases pieces j with away|⟨α,embed,img,interior⟩
  · exact False.elim ((lt_irrefl 0) (away _ x0).1)
  obtain ⟨u,hu⟩ := img.ge x0
  obtain ⟨v,hv⟩ := img.ge y1
  have lo : (α u).2=0 := congrArg Prod.snd hu
  have hi : (α v).2=1 := congrArg Prod.snd hv
  have uend : u=0 ∨ u=1 := or_iff_not_imp_left.mpr (fun nz => by
    by_contra ne
    have pos := (interior u nz ne).1
    rw [lo] at pos; exact (lt_irrefl (0:ℝ)) pos)
  have vend : v=0 ∨ v=1 := or_iff_not_imp_left.mpr (fun nz => by
    by_contra ne
    have small := (interior v nz ne).2
    rw [hi] at small; exact (lt_irrefl (1:ℝ)) small)
  have uv : u≠v := by rintro rfl; exact zero_ne_one (lo.symm.trans hi)
  have mem (t : Time) := on (img.le (mem_range_self t))
  rcases uend with u0|u1
  · have v1 := vend.resolve_left (fun v0 => uv (u0.trans v0.symm))
    exact ⟨α,j,embed,img,u0 ▸ lo,v1 ▸ hi,interior,mem⟩
  · have v0 := vend.resolve_right (fun v1 => uv (u1.trans v1.symm))
    let rev := unitInterval.symmHomeomorph
    let β := α.comp (⟨rev,rev.continuous⟩ : C(Time,Time))
    have r0 : rev 0=1 := unitInterval.symm_zero
    have r1 : rev 1=0 := unitInterval.symm_one
    refine ⟨β,j,embed.comp rev.isEmbedding,?_,?_,?_,?_,fun t => mem (rev t)⟩
    · exact (range_comp α rev).trans (by rw [rev.surjective.range_eq,image_univ,img])
    · change (α (rev 0)).2=0; rwa [r0,←u1]
    · change (α (rev 1)).2=1; rwa [r1,←v0]
    · intro t nz no
      exact interior (rev t) (fun h => no (rev.injective (h.trans r1.symm))) (fun h => nz (rev.injective (h.trans r0.symm)))

end
end Trefoil.Tangle
