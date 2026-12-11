module

public import KnotRemanence.NumberedPolygons

@[expose] public section
namespace KnotRemanence
open Set
noncomputable section

variable {k : ℕ}

theorem finRotate_snoc_before_last (i : Fin (k+1)) (hi : i ≠ Fin.last k) :
    finRotate (k+2) i.castSucc = (finRotate (k+1) i).castSucc := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
  change i.val+1 = (finRotate (k+1) i).val
  rw [coe_finRotate_of_ne_last hi]

theorem finRotate_snoc_old_last (k : ℕ) :
    finRotate (k+2) (Fin.last k).castSucc = Fin.last (k+1) := by
  apply Fin.ext
  rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last _).ne]
  simp

theorem finRotate_snoc_new_last (k : ℕ) :
    finRotate (k+2) (Fin.last (k+1)) = (0 : Fin (k+1)).castSucc := by
  simp [finRotate_last]

theorem finRotate_old_last (k : ℕ) :
    finRotate (k+1) (Fin.last k) = (0 : Fin (k+1)) := finRotate_last

/-- A certificate for replacing the closing edge of a numbered polygon
by two edges incident at a new vertex. All other incidences are inherited. -/
theorem numberedPolygon_snoc_simple (hn : 3 ≤ k+1) (p : Fin (k+1) → Point3) (c : Point3)
    (hs : (numberedPolygon hn p).HasSimpleEdges)
    (hc : ∀ i, c ≠ p i)
    (hsplit : ∀ z ∈ segment ℝ (p (Fin.last k)) c, z ∈ segment ℝ c (p 0) → z = c)
    (hleft : ∀ i : Fin (k+1), i ≠ Fin.last k → ∀ z ∈ segment ℝ (p (Fin.last k)) c,
      z ∈ segment ℝ (p i) (p (finRotate (k+1) i)) →
        finRotate (k+1) i = Fin.last k ∧ z = p (Fin.last k))
    (hright : ∀ i : Fin (k+1), i ≠ Fin.last k → ∀ z ∈ segment ℝ c (p 0),
      z ∈ segment ℝ (p i) (p (finRotate (k+1) i)) → i = 0 ∧ z = p 0) :
    (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c)).HasSimpleEdges := by
  let q : Fin (k+2) → Point3 := Fin.snoc p c
  let N := k+2
  let next := finRotate N
  let A := (Fin.last k).castSucc
  let C := Fin.last (k+1)
  have hq (i : Fin (k+1)) : q i.castSucc = p i := Fin.snoc_castSucc _ _ _
  have hqc : q C = c := Fin.snoc_last _ _
  have hf (i : Fin (k+1)) (hi : i ≠ Fin.last k) :
      next i.castSucc = (finRotate (k+1) i).castSucc := finRotate_snoc_before_last i hi
  have ha : next A = C := finRotate_snoc_old_last k
  have hb : next C = (0 : Fin (k+1)).castSucc := finRotate_snoc_new_last k
  have hinj : Function.Injective q := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro hij; exact False.elim (hc j (hqc.symm.trans (hij.trans (hq j))))
    · intro hij; exact False.elim (hc i (hqc.symm.trans (hij.symm.trans (hq i))))
    · intro hij; exact congrArg Fin.castSucc (hs.1 ((hq i).symm.trans (hij.trans (hq j))))
  refine ⟨hinj,?_⟩
  change ∀ i j : Fin N, i ≠ j → ∀ z, z ∈ segment ℝ (q i) (q (next i)) →
    z ∈ segment ℝ (q j) (q (next j)) →
      (next i = j ∧ z = q j) ∨ (next j = i ∧ z = q i)
  have fixed (i : Fin (k+1)) (hi : i ≠ Fin.last k) (z : Point3) :
      z ∈ segment ℝ (q i.castSucc) (q (next i.castSucc)) ↔
        z ∈ segment ℝ (p i) (p (finRotate _ i)) := by rw [hf i hi,hq,hq]
  have left (z : Point3) : z ∈ segment ℝ (q A) (q (next A)) ↔
      z ∈ segment ℝ (p (Fin.last k)) c := by rw [ha,hqc,hq]
  have right (z : Point3) : z ∈ segment ℝ (q C) (q (next C)) ↔
      z ∈ segment ℝ c (p 0) := by rw [hb,hqc,hq]
  intro i j hij z hzi hzj
  have compare (i j : Fin (k+1)) (hi : i ≠ Fin.last k) (hj : j ≠ Fin.last k)
      (hne : i ≠ j) (hzi : z ∈ segment ℝ (q i.castSucc) (q (next i.castSucc)))
      (hzj : z ∈ segment ℝ (q j.castSucc) (q (next j.castSucc))) :
      (next i.castSucc = j.castSucc ∧ z = q j.castSucc) ∨
        (next j.castSucc = i.castSucc ∧ z = q i.castSucc) := by
    have h := hs.2 i j hne z ((fixed i hi z).mp hzi) ((fixed j hj z).mp hzj)
    simpa only [hf i hi,hf j hj,hq,Fin.castSucc_inj,numberedPolygon] using h
  have lfix (i : Fin (k+1)) (hi : i ≠ Fin.last k)
      (hA : z ∈ segment ℝ (q A) (q (next A)))
      (hi' : z ∈ segment ℝ (q i.castSucc) (q (next i.castSucc))) :
      next i.castSucc = A ∧ z = q A := by
    obtain ⟨hn,he⟩ := hleft i hi z ((left z).mp hA) ((fixed i hi z).mp hi')
    exact ⟨(hf i hi).trans (congrArg Fin.castSucc hn),he.trans (hq _).symm⟩
  have rfix (i : Fin (k+1)) (hi : i ≠ Fin.last k)
      (hC : z ∈ segment ℝ (q C) (q (next C)))
      (hi' : z ∈ segment ℝ (q i.castSucc) (q (next i.castSucc))) :
      next C = i.castSucc ∧ z = q i.castSucc := by
    obtain ⟨rfl,he⟩ := hright i hi z ((right z).mp hC) ((fixed i hi z).mp hi')
    exact ⟨hb,he.trans (hq _).symm⟩
  have lr (hA : z ∈ segment ℝ (q A) (q (next A)))
      (hC : z ∈ segment ℝ (q C) (q (next C))) : next A = C ∧ z = q C :=
    ⟨ha,(hsplit z ((left z).mp hA) ((right z).mp hC)).trans hqc.symm⟩
  revert hij hzi hzj
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro h; exact (h rfl).elim
    · intro _ hC hj
      by_cases h : j = Fin.last k
      · subst j
        exact Or.inr (lr hj hC)
      · exact Or.inl (rfix j h hC hj)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _ hi hC
      by_cases h : i = Fin.last k
      · subst i
        exact Or.inl (lr hi hC)
      · exact Or.inr (rfix i h hC hi)
    · intro hne hi hj
      by_cases hiL : i = Fin.last k
      · subst i
        have hjL : j ≠ Fin.last k := fun h => hne (congrArg Fin.castSucc h.symm)
        exact Or.inr (lfix j hjL hi hj)
      · by_cases hjL : j = Fin.last k
        · subst j
          exact Or.inl (lfix i hiL hj hi)
        · exact compare i j hiL hjL (fun h => hne (congrArg Fin.castSucc h)) hi hj

theorem numberedPolygon_snoc_trace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hn : 3 ≤ k+1) (p : Fin (k+1) → E) (c : E) :
    (numberedPolygon (show 3 ≤ k+2 by omega) (Fin.snoc p c)).trace =
      {z | ∃ i : Fin (k+1), i ≠ Fin.last k ∧ z ∈ segment ℝ (p i) (p (finRotate (k+1) i))} ∪
        (segment ℝ (p (Fin.last k)) c ∪ segment ℝ c (p 0)) := by
  ext z
  constructor
  · rintro ⟨i,hi⟩
    revert hi
    refine Fin.lastCases ?_ (fun i => ?_) i
    · intro h
      exact Or.inr (Or.inr (by simpa [numberedPolygon,finRotate_snoc_new_last] using h))
    · intro h
      by_cases hi : i = Fin.last k
      · subst i
        exact Or.inr (Or.inl (by simpa [numberedPolygon,finRotate_snoc_old_last] using h))
      · exact Or.inl ⟨i,hi,by simpa [numberedPolygon,finRotate_snoc_before_last i hi] using h⟩
  · rintro (⟨i,hi,h⟩ | h | h)
    · exact ⟨i.castSucc,by simpa [numberedPolygon,finRotate_snoc_before_last i hi] using h⟩
    · exact ⟨(Fin.last k).castSucc,by simpa [numberedPolygon,finRotate_snoc_old_last] using h⟩
    · exact ⟨Fin.last (k+1),by simpa [numberedPolygon,finRotate_snoc_new_last] using h⟩

end
end KnotRemanence
