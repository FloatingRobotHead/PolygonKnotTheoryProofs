module

public import KnotRemanence.DescendingStripAlignment

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- A horizontal coordinate fixed throughout a plane isotopy forces the
vertical order on each fiber to be preserved. -/
theorem fiberIsotopy_strictMono (H : AmbientIsotopy ProjectionPlane)
    (hX : ∀ t p, (H.homeomorph t p).1 = p.1) (t : unitInterval) (x : ℝ) :
    StrictMono (fun y : ℝ => (H.homeomorph t (x,y)).2) := by
  intro u v huv
  by_contra! h
  have hc (s : ℝ) : Continuous (fun w : unitInterval => (H.homeomorph w (x,s)).2) :=
    (H.continuous.comp (continuous_id.prodMk continuous_const)).snd
  obtain ⟨w,hw⟩ := intermediate_value_univ₂ (hc u) (hc v)
    (a := 0) (b := t) (by simpa [H.start] using huv.le) h
  have he := (H.homeomorph w).injective (Prod.ext ((hX w (x,u)).trans (hX w (x,v)).symm) hw)
  exact huv.ne (Prod.mk.inj he).2

/-- Two ordered families of graphs in a closed band can be aligned
simultaneously by an ambient isotopy fixing the exterior. Neighboring
graphs may coincide at shared vertices. -/
theorem ordered_graphs_ambient_alignment (n : ℕ) (l r : ℝ → ℝ)
    (hl : Continuous l) (hr : Continuous r) (f g : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hb : ∀ i x, f i x ∈ Icc (l x) (r x) ∧ g i x ∈ Icc (l x) (r x))
    (hbEq : ∀ i x, (f i x = l x ↔ g i x = l x) ∧ (f i x = r x ↔ g i x = r x))
    (hord : ∀ i k, i ≤ k → ∀ x, f i x ≤ f k x ∧ g i x ≤ g k x)
    (heq : ∀ i k x, f i x = f k x ↔ g i x = g k x) :
    ∃ H : AmbientIsotopy ProjectionPlane,
      (∀ t p, (H.homeomorph t p).1 = p.1) ∧
      (∀ t x y, y ≤ l x ∨ r x ≤ y → H.homeomorph t (x,y) = (x,y)) ∧
      (∀ i x, H.homeomorph 1 (x,f i x) = (x,g i x)) := by
  induction n with
  | zero =>
    exact ⟨AmbientIsotopy.refl _,fun _ _ => rfl,fun _ _ _ _ => rfl,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨H,hX,hfix,hmatch⟩ := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
      (fun i => hf _) (fun i => hg _) (fun i => hb _) (fun i => hbEq _)
      (fun i k h => hord _ _ (Fin.castSucc_le_castSucc_iff.mpr h)) (fun i k => heq _ _)
    let k := Fin.last n
    let u (x : ℝ) := (H.homeomorph 1 (x,f k x)).2
    let v := g k
    let b : ℝ → ℝ := if hn : 0 < n then g (Fin.castSucc (⟨n-1,by omega⟩ : Fin n)) else l
    have hbc : Continuous b := by unfold b; split; exact hg _; exact hl
    have huc : Continuous u := ((H.homeomorph 1).continuous.comp
      (continuous_id.prodMk (hf k))).snd
    have Hf (x : ℝ) : H.homeomorph 1 (x,f k x) = (x,u x) :=
      Prod.ext (hX _ _) rfl
    have hprev (i : Fin n) (x : ℝ) : g i.castSucc x ≤ b x := by
      have hn := i.pos
      simp only [b,dif_pos hn]
      apply (hord _ _ _ x).2
      apply Fin.castSucc_le_castSucc_iff.mpr
      change i.val ≤ n-1
      omega
    have hbounds (x : ℝ) : l x ≤ b x := by
      unfold b; split
      · exact (hb _ x).2.1
      · exact le_rfl
    have interior (x : ℝ) (hm : u x ≠ v x) :
        u x ∈ Ioo (b x) (r x) ∧ v x ∈ Ioo (b x) (r x) := by
      have mono := fiberIsotopy_strictMono H hX 1 x
      have fw (y : ℝ) (hy : y ≤ l x ∨ r x ≤ y) :
          (H.homeomorph 1 (x,y)).2 = y := congrArg Prod.snd (hfix 1 x y hy)
      have ltcut (y fy : ℝ) (h : (H.homeomorph 1 (x,y)).2 = fy)
          (h₁ : y ≤ f k x) (h₂ : fy ≤ v x) (h₃ : y = f k x ↔ fy = v x) :
          fy < u x ∧ fy < v x := by
        have hne : y ≠ f k x := by
          intro he
          exact hm ((congrArg (fun z => (H.homeomorph 1 (x,z)).2) he.symm).trans
            (h.trans (h₃.mp he)))
        exact ⟨h ▸ mono (lt_of_le_of_ne h₁ hne),lt_of_le_of_ne h₂ (hne ∘ h₃.mpr)⟩
      have hbot : b x < u x ∧ b x < v x := by
        unfold b; split
        · rename_i h
          let i : Fin n := ⟨n-1,by omega⟩
          exact ltcut _ _ (congrArg Prod.snd (hmatch i x))
            (hord i.castSucc k (Fin.le_last _) x).1 (hord i.castSucc k (Fin.le_last _) x).2
            (heq _ _ x)
        · exact ltcut _ _ (fw _ (.inl le_rfl)) (hb k x).1.1 (hb k x).2.1
            ((eq_comm.trans (hbEq k x).1).trans eq_comm)
      have hne : f k x ≠ r x := by
        intro he
        exact hm ((congrArg (fun z => (H.homeomorph 1 (x,z)).2) he).trans
          ((fw _ (.inr le_rfl)).trans (((hbEq k x).2.mp he).symm)))
      have top := mono (lt_of_le_of_ne (hb k x).1.2 hne)
      rw [show (fun y => (H.homeomorph 1 (x,y)).2) (r x) = r x from fw _ (.inr le_rfl)] at top
      exact ⟨⟨hbot.1,top⟩,⟨hbot.2,lt_of_le_of_ne (hb k x).2.2 (hne ∘ (hbEq k x).2.mpr)⟩⟩
    let S : DescendingStrip := ⟨b,r,u,v,hbc,hr,huc,hg k,interior⟩
    have fixS (t : unitInterval) (x y : ℝ) (h : y ≤ b x ∨ r x ≤ y) :
        S.isotopy.homeomorph t (x,y) = (x,y) := by
      apply S.isotopy_fixed
      intro hm
      exact h.elim (not_le.mpr hm.2.1) (not_le.mpr hm.2.2)
    refine ⟨H.trans S.isotopy,fun t p => hX t p,?_,?_⟩
    · intro t x y h
      change S.isotopy.homeomorph t (H.homeomorph t (x,y)) = _
      rw [hfix t x y h]
      exact fixS t x y (h.imp (fun hy => hy.trans (hbounds x)) id)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro x
        change S.isotopy.homeomorph 1 (H.homeomorph 1 (x,f k x)) = _
        rw [Hf]
        exact S.isotopy_center x
      · intro x
        change S.isotopy.homeomorph 1 (H.homeomorph 1 (x,f i.castSucc x)) = _
        rw [hmatch]
        exact fixS 1 x _ (.inl (hprev i x))

end
end KnotRemanence
