module

public import KnotRemanence.ClosingEdgePadding
public import KnotRemanence.OrderedSourceCompression

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped Topology
noncomputable section

/-- Appending a point outside all old triple planes preserves genericity. -/
theorem snoc_avoids_walls {n : ℕ} (γ : ℝ → Point3) (u : Fin n → ℝ) (t : ℝ)
    (hu : u ∉ coplanarityWalls γ n)
    (ht : ∀ q : Fin 3 → Fin n, Function.Injective q →
      scalarTriple (γ (u (q 1))-γ (u (q 0))) (γ (u (q 2))-γ (u (q 0)))
        (γ t-γ (u (q 0))) ≠ 0) :
    (Fin.snoc u t : Fin (n+1) → ℝ) ∉ coplanarityWalls γ (n+1) := by
  let w : Fin (n+1) → ℝ := Fin.snoc u t
  rintro ⟨q,hq,hz⟩
  by_cases he : ∃ i, q i = Fin.last n
  · obtain ⟨i,hi⟩ := he
    let r := swapLast q i
    have hr : Function.Injective r := swapLast_injective q hq i
    have hrl : r 3 = Fin.last n := (swapLast_last q i).trans hi
    have hb (j : Fin 3) : r j.castSucc ≠ Fin.last n :=
      fun h => ((Fin.castSucc_lt_last j).ne) (hr (h.trans hrl.symm))
    let s (j : Fin 3) := (r j.castSucc).castPred (hb j)
    have hs (j : Fin 3) : (s j).castSucc = r j.castSucc := Fin.castSucc_castPred _ _
    have hsi : Function.Injective s := by
      intro a b h
      apply Fin.castSucc_injective 3
      apply hr
      rw [← hs a,← hs b,h]
    have hz' : configurationVolume γ r w = 0 :=
      (configurationVolume_swapLast_zero_iff γ q i w).mpr hz
    have hpre (j : Fin 3) : w (r j.castSucc) = u (s j) := by rw [← hs]; simp [w]
    have hlast : w (r 3) = t := by rw [hrl]; simp [w]
    apply ht s hsi
    unfold configurationVolume at hz'
    rw [← hpre 0,← hpre 1,← hpre 2,← hlast]
    exact hz'
  · have hn (i : Fin 4) : q i ≠ Fin.last n := fun h => he ⟨i,h⟩
    let s (i : Fin 4) := (q i).castPred (hn i)
    have hs (i : Fin 4) : (s i).castSucc = q i := Fin.castSucc_castPred _ _
    apply hu
    refine ⟨s,?_ ,?_⟩
    · intro a b h
      apply hq
      rw [← hs a,← hs b,h]
    · have hpre (i : Fin 4) : w (q i) = u (s i) := by rw [← hs]; simp [w]
      change configurationVolume γ q w = 0 at hz
      simpa only [configurationVolume,hpre] using hz

theorem ordered_snoc_in_chamber {n : ℕ} (γ₀ γ₁ : ℝ) (u : Fin (n+1) → ℝ) (t : ℝ)
    (hu : u ∈ orderedParameterChamber (n+1) γ₀ γ₁) (ht : t ∈ Ioo (u (Fin.last n)) γ₁) :
    (Fin.snoc u t : Fin (n+2) → ℝ) ∈ orderedParameterChamber (n+2) γ₀ γ₁ := by
  refine ⟨?_,?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro h
      exact ((Fin.le_last j).not_gt h).elim
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _
        simpa only [Fin.snoc_last,Fin.snoc_castSucc] using
          (hu.1.monotone (Fin.le_last i)).trans_lt ht.1
      · intro h
        simpa only [Fin.snoc_castSucc] using hu.1 (Fin.castSucc_lt_castSucc_iff.mp h)
  · intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      exact ⟨(hu.2 (Fin.last n)).1.trans ht.1,ht.2⟩
    · simpa only [Fin.snoc_castSucc] using hu.2 i

/-- Insert one genuine source point in the closing arc, preserving its
ambient knot type and retaining a generic position. -/
theorem analytic_ordered_padding_once {n : ℕ} (hn : 3 ≤ n) (γ : ℝ → Point3)
    (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t) (hplane : ¬ Coplanar ℝ (range γ))
    (a b : ℝ) (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hw : u ∉ coplanarityWalls γ n)
    (gp : VertexGeneralPosition (fun i => γ (u i))) :
    ∃ w : Fin (n+1) → ℝ, w ∈ orderedParameterChamber (n+1) a b ∧
      w ∉ coplanarityWalls γ (n+1) ∧ VertexGeneralPosition (fun i => γ (w i)) ∧
      TraceAmbientRelated (numberedPolygon hn (fun i => γ (u i))).trace
        (numberedPolygon (show 3 ≤ n+1 by omega) (fun i => γ (w i))).trace := by
  classical
  cases n with
  | zero => omega
  | succ k =>
    let p : Fin (k+1) → Point3 := γ ∘ u
    let t₀ := u (Fin.last k)
    have htc : t₀ < b := (hu.2 _).2
    let P := numberedPolygon hn p
    obtain ⟨ε,hε,hmove⟩ := closingEdge_padding_radius hn p (P.simple_edges_of_general_position gp)
    let Q := {q : Fin 3 → Fin (k+1) // Function.Injective q}
    let bad (q : Q) := {t ∈ Icc a b |
      scalarTriple (p (q.val 1)-p (q.val 0)) (p (q.val 2)-p (q.val 0)) (γ t-p (q.val 0)) = 0}
    have hb (q : Q) : (bad q).Finite := by
      apply finite_coplanarity_parameters γ hγ hplane _ _ _ _ _ isCompact_Icc
      have he := gp.triples q.val q.property
      convert he using 1
      funext i
      fin_cases i <;> rfl
    let Bad := ⋃ q : Q, bad q
    have hBad : Bad.Finite := finite_iUnion hb
    have hgc : Continuous γ := continuous_pi (fun i =>
      continuous_iff_continuousAt.mpr (fun t => (hγ i t).continuousAt))
    let U := Ioo t₀ b ∩ {t | ‖γ t-γ t₀‖ < ε}
    have hU : IsOpen U := isOpen_Ioo.inter (isOpen_lt ((hgc.sub continuous_const).norm) continuous_const)
    have hnU : U.Nonempty := by
      have hpε : 0 < ε := hε
      have he : ∀ᶠ t in 𝓝 t₀, ‖γ t-γ t₀‖ < ε :=
        ((hgc.sub continuous_const).norm).continuousAt (Iio_mem_nhds (by simpa using hpε))
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp he
      let s := min δ (b-t₀)/2
      have hs : 0 < s := half_pos (lt_min hδ (sub_pos.mpr htc))
      have hsδ : s < δ := (half_lt_self (lt_min hδ (sub_pos.mpr htc))).trans_le (min_le_left _ _)
      have hsb : s < b-t₀ := (half_lt_self (lt_min hδ (sub_pos.mpr htc))).trans_le (min_le_right _ _)
      have hmem : t₀+s ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hs]
        exact hsδ
      exact ⟨t₀+s,⟨⟨by linarith,by linarith⟩,hball hmem⟩⟩
    obtain ⟨t,ht,htbad⟩ := (finite_complement_dense_connected Bad hBad).inter_open_nonempty U hU hnU
    have havoid (q : Fin 3 → Fin (k+1)) (hq : Function.Injective q) :
        scalarTriple (p (q 1)-p (q 0)) (p (q 2)-p (q 0)) (γ t-p (q 0)) ≠ 0 := by
      intro h
      exact htbad (mem_iUnion.mpr ⟨⟨q,hq⟩,⟨⟨((hu.2 _).1.trans ht.1.1).le,ht.1.2.le⟩,h⟩⟩)
    have htri (i : Fin (k+1)) (hi : i ≠ Fin.last k) (hi₀ : i ≠ 0) :
        trianglePlaneValue (p (Fin.last k)) (p 0) (γ t) (p i) ≠ 0 := by
      have hl : Fin.last k ≠ (0 : Fin (k+1)) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
        omega
      have h := havoid ![Fin.last k,0,i] (three_indices_injective _ _ _ hl hi.symm hi₀.symm)
      intro he
      apply h
      change scalarTriple (p 0-p (Fin.last k)) (p i-p (Fin.last k)) (γ t-p (Fin.last k)) = 0
      unfold trianglePlaneValue at he
      simp only [scalarTriple] at he ⊢
      linear_combination -he
    let w : Fin (k+2) → ℝ := Fin.snoc u t
    have hw' : w ∉ coplanarityWalls γ (k+2) := snoc_avoids_walls γ u t hw havoid
    have hrel := (hmove (γ t) ht.2 htri).2
    have hpw : (fun i => γ (w i)) = Fin.snoc p (γ t) := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [w]
      · simp [w,p]
    rw [← hpw] at hrel
    exact ⟨w,ordered_snoc_in_chamber a b u t hu ht.1,hw',
      vertexGeneralPosition_of_off_walls γ w (by omega) hw',hrel⟩

theorem analytic_ordered_padding {n N : ℕ} (hn : 3 ≤ n) (hN : n ≤ N)
    (γ : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (a b : ℝ)
    (u : Fin n → ℝ) (hu : u ∈ orderedParameterChamber n a b)
    (hw : u ∉ coplanarityWalls γ n) (gp : VertexGeneralPosition (fun i => γ (u i))) :
    ∃ w : Fin N → ℝ, w ∈ orderedParameterChamber N a b ∧ w ∉ coplanarityWalls γ N ∧
      VertexGeneralPosition (fun i => γ (w i)) ∧
      TraceAmbientRelated (numberedPolygon hn (fun i => γ (u i))).trace
        (numberedPolygon (hn.trans hN) (fun i => γ (w i))).trace := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨u,hu,hw,gp,traceAmbientRelated_refl _⟩
  | succ N hN ih =>
    obtain ⟨w,hw,hwall,hgp,hrel⟩ := ih
    obtain ⟨z,hz,hzw,hzg,hrz⟩ := analytic_ordered_padding_once (hn.trans hN)
      γ hγ hplane a b w hw hwall hgp
    exact ⟨z,hz,hzw,hzg,traceAmbientRelated_trans hrel hrz⟩

end
end KnotRemanence
