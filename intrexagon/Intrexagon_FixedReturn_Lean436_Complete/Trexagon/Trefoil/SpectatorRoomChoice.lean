import TrexagonCompat
import Trefoil.LocalizedClosureClearance

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric PhysicalWall Chunk9
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

noncomputable def changeEventRooms (E : Event K) (rooms : ℝ → Set Space)
    (op : ∀ k, IsOpen (rooms k)) (apart : (E.D.sites : Set ℝ).PairwiseDisjoint rooms)
    (arc : ∀ k∈E.D.sites, cutArc K (E.D.cut k) ⊆ rooms k)
    (side : ∀ k∈E.D.sites, cutEdge K (E.D.cut k) ⊆ rooms k) : Event K :=
  {E with D := {E.D with room := rooms, openRoom := op, apart := apart, localArc := arc, localEdge := side}}

private theorem scale_separates_centers (j : ℝ) (site : j∈physicalSites K a t) (turn : t<a+1) :
    ∃ d>0, ∀ k∈physicalSites K a t, k≠j → 2*d<dist (K.curve j) (K.curve k) := by
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ k∈physicalSites K a t, k≠j → 2*d<dist (K.curve j) (K.curve k) := by
    apply (finite_physicalSites K a t).eventually_all.mpr
    intro k hk
    by_cases eq : k=j
    · exact .of_forall (fun _ ne => (ne eq).elim)
    have ne : K.curve j≠K.curve k := by
      rcases lt_or_gt_of_ne eq with lt|gt
      · exact curve_distinct_short K lt (by linarith [site.1.2,hk.1.1])
      · exact (curve_distinct_short K gt (by linarith [hk.1.2,site.1.1])).symm
    filter_upwards [(eventually_lt_nhds (half_pos (dist_pos.mpr ne))).filter_mono nhdsWithin_le_nhds] with d less
    exact fun _ => by linarith
  obtain ⟨d,good,pos⟩ := (small.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d from self_mem_nhdsWithin)).exists
  exact ⟨d,pos,good⟩

theorem chord_meets_admissible_spectator_room (loss : LossAtAllScales K a t i)
    (pick : Marks → ℝ × ℝ) (cp : Continuous pick) {j : ℝ} (site : j∈physicalSites K a t)
    (other : j≠i) (on : K.curve j∈sourceChord K (pick ((a,i),(i,t)))) {δ : ℝ} (dp : 0<δ) :
    ∃ E : Event K, LocalizedLoss K a t i δ E ∧
      ¬Disjoint (sourceChord K (pick (eventMarks E i))) (spectatorProtection E i) := by
  classical
  let m : Marks := ((a,i),(i,t))
  obtain ⟨z,hz,point⟩ := on
  obtain ⟨d,positive,sep⟩ := scale_separates_centers j site loss.in_source_turn.2
  let r := min d δ
  have rp : 0<r := lt_min positive dp
  let P (x : Marks) := edge (K.curve (pick x).1) (K.curve (pick x).2) z
  have cont : Continuous P := by
    have ck := (K.analytic.contDiff (n:=1)).continuous
    exact (ck.comp (continuous_fst.comp cp)).const_smul (1-z) |>.add ((ck.comp (continuous_snd.comp cp)).const_smul z)
  have center : P m=K.curve j := point
  obtain ⟨v,vp,close⟩ := event_marks_in_neighborhood (K:=K) (i:=i) loss.in_source_turn.2
    (cont.continuousAt (x:=m) (center.symm ▸ ball_mem_nhds (K.curve j) rp))
  obtain ⟨E,loc⟩ := loss (min v r) (lt_min vp rp)
  have tiny := loc.mono (min_le_right v r)
  have marked := close E (loc.mono (min_le_left ..))
  let rooms : ℝ → Set Space := Function.update E.D.room j (ball (K.curve j) r)
  have bigger (k : ℝ) : E.D.room k ⊆ rooms k := by
    by_cases h : k=j
    · subst k; simpa [rooms] using! tiny.support j
    · simp [rooms,Function.update_of_ne h]
  have separate {k : ℝ} (hk : k∈E.D.sites) (ne : k≠j) : Disjoint (ball (K.curve j) r) (E.D.room k) := by
    apply disjoint_left.mpr
    intro x inside hx
    have old := tiny.support k hx
    have far := sep k ((loc.sites k).mp hk) ne
    have tri := dist_triangle_left (K.curve j) (K.curve k) x
    have rd : r≤d := min_le_left ..; linarith [mem_ball.mp inside,mem_ball.mp old]
  have apart : (E.D.sites : Set ℝ).PairwiseDisjoint rooms := by
    intro k hk l hl diff
    change Disjoint (rooms k) (rooms l)
    by_cases kj : k=j
    · subst k; simpa [rooms,Function.update_of_ne diff.symm] using! separate hl diff.symm
    by_cases lj : l=j
    · subst l; simpa [rooms,Function.update_of_ne kj] using! (separate hk kj).symm
    simpa [rooms,Function.update_of_ne kj,Function.update_of_ne lj] using! E.D.apart hk hl diff
  have opened (k) : IsOpen (rooms k) := by
    by_cases h : k=j
    · subst k; simp [rooms,isOpen_ball]
    · simpa [rooms,Function.update_of_ne h] using! E.D.openRoom k
  let E' := changeEventRooms E rooms opened apart (fun k hk => (E.D.localArc k hk).trans (bigger k))
    (fun k hk => (E.D.localEdge k hk).trans (bigger k))
  have bounded (k : ℝ) : rooms k ⊆ ball (K.curve k) r := by
    by_cases h : k=j
    · subst k; simp [rooms]
    · simpa [rooms,Function.update_of_ne h] using! tiny.support k
  have loc' : LocalizedLoss K a t i r E' :=
    ⟨tiny.anchor,tiny.bracket,tiny.regular,tiny.before,tiny.after,bounded,tiny.sites,tiny.active⟩
  refine ⟨E',loc'.mono (min_le_right ..),?_⟩
  intro disjoint
  have inside : P (eventMarks E i) ∈ E'.D.room j := by
    change P (eventMarks E i)∈rooms j; simpa [rooms,center] using! marked
  exact disjoint_left.mp disjoint (show P (eventMarks E i)∈sourceChord K (pick (eventMarks E' i))
    from ⟨z,hz,rfl⟩) (spectatorRoom_subset E' ((loc'.sites j).mpr site) other inside)

theorem uniform_room_clearance_iff_no_limiting_center (loss : LossAtAllScales K a t i)
    (pick : Marks → ℝ × ℝ) (cp : Continuous pick) :
    (∃ δ>0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      Disjoint (sourceChord K (pick (eventMarks E i))) (spectatorProtection E i)) ↔
    ∀ j∈physicalSites K a t, j≠i → K.curve j∉sourceChord K (pick ((a,i),(i,t))) := by
  constructor
  · rintro ⟨δ,pos,clear⟩ j hj ne on
    obtain ⟨E,loc,bad⟩ := chord_meets_admissible_spectator_room loss pick cp hj ne on pos
    exact bad (clear E loc)
  · intro missing
    obtain ⟨δ,pos,clear⟩ := clear_rooms_off_limiting_chord (K:=K) (i:=i) loss.in_source_turn.2 pick cp
    refine ⟨δ,pos,fun E loc => disjoint_left.mpr ?_⟩
    intro x chord inside
    obtain ⟨j,hj,room⟩ := mem_iUnion₂.mp inside
    obtain ⟨ne,site⟩ := Finset.mem_erase.mp hj
    exact disjoint_left.mp (clear E loc j site (missing j ((loc.sites j).mp site) ne)) chord room

private theorem on_one_limiting_side (active : i∈physicalSites K a t) {j : ℝ} (site : j∈physicalSites K a t) :
    K.curve j∈sourceChord K (a,i) ∨ K.curve j∈sourceChord K (i,t) := by
  obtain ⟨x,hx,hit⟩ := active.2
  obtain ⟨y,hy,atJ⟩ := site.2
  rcases le_total y x with first|last
  · left
    refine ⟨y/x,⟨div_nonneg hy.1.le hx.1.le,(div_le_one hx.1).mpr first⟩,?_⟩
    change edge (K.curve a) (K.curve i) (y/x)=K.curve j
    have compose (A B : Space) (z v : ℝ) : edge A (edge A B z) v=edge A B (v*z) := by unfold edge; module
    rw [atJ,hit,compose,div_mul_cancel₀ _ hx.1.ne']
  · right
    let q := (y-x)/(1-x)
    have xp := sub_pos.mpr hx.2
    refine ⟨q,⟨div_nonneg (sub_nonneg.mpr last) xp.le,(div_le_one xp).mpr (by linarith [hy.2])⟩,?_⟩
    change edge (K.curve i) (K.curve t) q=K.curve j
    have compose (A B : Space) (z v : ℝ) : edge (edge A B z) B v=edge A B ((1-v)*z+v) := by unfold edge; module
    have coef : (1-q)*x+q=y := by dsimp [q]; field_simp [xp.ne'] <;> ring
    rw [atJ,hit,compose,coef]

theorem multiple_loss_obstructs_two_protected_chords (sel : Selected K a t i)
    (multiple : ∃ j ∈ physicalSites K a t, j≠i) :
    ∀ δ>0, ∃ E : Event K, LocalizedLoss K a t i δ E ∧
      ¬∃ T : Set Space, IsClosed T ∧ (∀ j∈E.D.sites, j≠i → E.D.room j⊆T) ∧
        Disjoint (sourceChord K (eventMarks E i).1) T ∧ Disjoint (sourceChord K (eventMarks E i).2) T := by
  obtain ⟨j,hj,ne⟩ := multiple
  intro δ dp
  rcases on_one_limiting_side sel.active hj with first|last
  · obtain ⟨E,loc,bad⟩ := chord_meets_admissible_spectator_room sel.loss Prod.fst continuous_fst hj ne first dp
    exact ⟨E,loc,fun fits => bad ((protected_chords_iff E i _ _).mp fits).1⟩
  · obtain ⟨E,loc,bad⟩ := chord_meets_admissible_spectator_room sel.loss Prod.snd continuous_snd hj ne last dp
    exact ⟨E,loc,fun fits => bad ((protected_chords_iff E i _ _).mp fits).2⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
