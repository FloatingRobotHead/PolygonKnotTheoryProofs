import PartialTreeAlignment
namespace KnotRemanence.Oriented.PullValue.Drawing
open Set Filter Topology GPVPositionedWord
noncomputable section
variable {W V : GPVPositionedWord} {s t : ℕ→Bool} (D : Drawing W s)

/-- Every parameter of the closed period is on a first-visit edge or on
a closed complementary edge. The seam is treated as an actual endpoint. -/
theorem edge_cover {u : ℝ} (hu : u∈Icc 0 1) :
    (∃ k, u∈D.incoming k) ∨ ∃ j, u∈Icc (D.prev (D.exitTime j)) (D.exitTime j) := by
  let candidates := insert (1:ℝ) (D.chordTimes.filter (u≤·))
  let z := candidates.min' (Finset.insert_nonempty ..)
  have hz : z∈candidates := Finset.min'_mem ..
  have below : u≤z := by
    rcases Finset.mem_insert.mp hz with eq|hi
    · rw [eq]; exact hu.2
    · exact (Finset.mem_filter.mp hi).2
  have above : D.prev z≤u := by
    rcases D.prev_cases z with eq|⟨i,b,eq,lt⟩
    · rw [eq]; exact hu.1
    · by_contra! ub
      have q : D.prev z∈candidates := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨D.mem_chordTimes.mpr ⟨i,b,eq⟩,ub.le⟩)
      exact lt.not_ge (Finset.min'_le _ _ q)
  rcases Finset.mem_insert.mp hz with one|marked
  · exact Or.inr ⟨none,(show D.prev 1≤u from one ▸ above),(show u≤1 from one ▸ below)⟩
  · obtain ⟨k,b,eq⟩ := D.mem_chordTimes.mp (Finset.mem_filter.mp marked).1
    cases b
    · exact Or.inl ⟨k,eq.symm ▸ above,eq.symm ▸ below⟩
    · exact Or.inr ⟨some k,(show D.prev (chordVisit D k true)≤u from eq.symm ▸ above),
        (show u≤chordVisit D k true from eq.symm ▸ below)⟩

private theorem trim_compact {a b : ℝ} (ab : a<b) (M : Set ℝ) (comp : IsCompact M) (ins : M⊆Ioo a b) :
    ∃ l r, a<l ∧ r<b ∧ l<r ∧ M⊆Ioo l r := by
  rcases M.eq_empty_or_nonempty with eq|ne
  · exact ⟨(2*a+b)/3,(a+2*b)/3,by linarith,by linarith,by linarith,eq ▸ empty_subset _⟩
  obtain ⟨x,hx,mn⟩ := comp.exists_isMinOn (f:=id) ne continuous_id.continuousOn
  obtain ⟨y,hy,mx⟩ := comp.exists_isMaxOn (f:=id) ne continuous_id.continuousOn
  have bounds := ins hx
  have bounds' := ins hy
  have xy : x≤y := mn hy
  refine ⟨(a+x)/2,(b+y)/2,by linarith [bounds.1],by linarith [bounds'.2],by linarith,fun z hz => ?_⟩
  have low : x≤z := mn hz
  have high : z≤y := mx hz
  exact ⟨by linarith [bounds.1],by linarith [bounds'.2]⟩

/-- For any open neighborhood of the stationary parameter pieces, place the
connector endpoints sufficiently close to their vertices that all parameters
outside the trimmed connectors remain inside this prescribed neighborhood. -/
theorem localize_connectors (ow : W.Ordered) (openPart : Set ℝ) (op : IsOpen openPart)
    (core : ∀ k, D.incoming k ⊆ openPart) (ends : ∀ j, D.prev (D.exitTime j)∈openPart ∧ D.exitTime j∈openPart)
    (sites : Finset ℝ) :
    ∃ K : DescendingOutsideIntervals (Option W.chordLabels),
      (∀ j, Icc (K.left j) (K.right j) ⊆ D.exitGap j) ∧
      (∀ j x, x∈sites → x∈D.exitGap j → x∈Ioo (K.left j) (K.right j)) ∧
      ∀ x∈Icc (0:ℝ) 1, (∀ j, x∉Ioo (K.left j) (K.right j)) → x∈openPart := by
  classical
  let closedGap j := Icc (D.prev (D.exitTime j)) (D.exitTime j)
  let markedSet j := closedGap j \ openPart ∪ ((sites.filter (·∈D.exitGap j) : Finset ℝ) : Set ℝ)
  have compact (j) : IsCompact (markedSet j) :=
    (isCompact_Icc.inter_right op.isClosed_compl).union (sites.filter _).finite_toSet.isCompact
  have incl (j) : markedSet j ⊆ D.exitGap j := by
    rintro x (⟨hx,away⟩|site)
    · exact ⟨lt_of_le_of_ne hx.1 (fun e => away (e ▸ (ends j).1)),
        lt_of_le_of_ne hx.2 (fun e => away (e.symm ▸ (ends j).2))⟩
    · exact (Finset.mem_filter.mp site).2
  choose l r ll rr lr retain using fun j => trim_compact (D.prev_lt (D.exit_pos ow j)) (markedSet j) (compact j) (incl j)
  have sub (j) : Icc (l j) (r j) ⊆ D.exitGap j := fun x hx => ⟨(ll j).trans_le hx.1,hx.2.trans_lt (rr j)⟩
  refine ⟨⟨l,r,lr,fun i j ne => (D.exitGap_disjoint ne).mono (sub i) (sub j)⟩,sub,
    fun j x hx inGap => retain j (Or.inr (Finset.mem_filter.mpr ⟨hx,inGap⟩)),?_⟩
  intro x hx outside
  rcases D.edge_cover hx with ⟨k,hk⟩|⟨j,hj⟩
  · exact core k hk
  · by_contra bad
    exact outside j (retain j (Or.inl ⟨hj,bad⟩))

theorem chord_on_forest (interior : ∀ q, 0<D.shadow.visit q) (k : W.chordLabels) (b : Bool) :
    D.shadow.curve (chordVisit D k b)∈D.forest Finset.univ := by
  have old : D.shadow.curve (chordVisit D k b)=D.shadow.curve (chordVisit D k false) := by
    cases b
    · rfl
    · exact (D.shadow.pair _).symm
  rw [old]
  exact Or.inr (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨Finset.mem_univ _,_,⟨(D.prev_lt (interior _)).le,le_rfl⟩,rfl⟩⟩)

theorem gap_ends_on_forest (interior : ∀ q, 0<D.shadow.visit q) (j : Option W.chordLabels) :
    D.shadow.curve (D.prev (D.exitTime j))∈D.forest Finset.univ ∧
    D.shadow.curve (D.exitTime j)∈D.forest Finset.univ := by
  constructor
  · rcases D.prev_cases (D.exitTime j) with eq|⟨k,b,eq,_⟩
    · rw [eq]; exact Or.inl rfl
    · rw [←eq]; exact D.chord_on_forest interior _ _
  · cases j
    · exact Or.inl (by simpa [exitTime] using D.shadow.periodic 0)
    · exact D.chord_on_forest interior _ _

end
end KnotRemanence.Oriented.PullValue.Drawing
