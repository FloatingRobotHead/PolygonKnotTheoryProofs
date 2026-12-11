import TrexagonCompat
import PublishedBand

namespace TrexagonTransfer.SourceText.BandTriangles
open Set Geometry Trefoil Trefoil.Tangle PlanarBand.Direct
noncomputable section

abbrev P := ℝ × ℝ
abbrev Sq := Time × Time

noncomputable def square : Set P := Icc (0,0) (1,1)
noncomputable def xy (p : Sq) : P := (p.1.val,p.2.val)

noncomputable def triangle (v : Fin 3 → P) : Set P := {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    a+b+c=1 ∧ x = a • v 0 + b • v 1 + c • v 2}

noncomputable def area2 (v : Fin 3 → P) : ℝ :=
  ((v 1).1-(v 0).1)*((v 2).2-(v 0).2) - ((v 2).1-(v 0).1)*((v 1).2-(v 0).2)

noncomputable def TriangulatedBand (k : Sq → Space) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Fin 3 → P) (f : Fin n → P →ᵃ[ℝ] Space),
    (∀ i, area2 (v i) ≠ 0) ∧ (∀ i j, i ≠ j →
      triangle (v i) ∩ triangle (v j) = convexHull ℝ (range (v i) ∩ range (v j))) ∧
    square = ⋃ i, triangle (v i) ∧ ∀ i p, xy p ∈ triangle (v i) → k p = f i (xy p)

private noncomputable def low : Fin 3 → P := ![(0,0),(1,0),(1,1)]
private noncomputable def high : Fin 3 → P := ![(0,0),(0,1),(1,1)]

private theorem mem_low (p : P) : p ∈ triangle low ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1 := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,one,eq⟩
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    simp [low] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hy,ord,hx⟩
    refine ⟨1-p.1,p.1-p.2,p.2,by linarith,by linarith,hy,by ring,?_⟩
    ext <;> simp [low]

private theorem mem_high (p : P) : p ∈ triangle high ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 := by
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,one,eq⟩
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    simp [high] at hx hy
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨hx,ord,hy⟩
    refine ⟨1-p.2,p.2-p.1,p.1,by linarith ,by linarith,hx,by ring,?_⟩
    ext <;> simp [high]

private theorem common : triangle low ∩ triangle high = convexHull ℝ (range low ∩ range high) := by
  have shared : range low ∩ range high = ({(0,0),(1,1)} : Set P) := by
    ext p
    simp [low,high,Fin.exists_fin_succ,eq_comm]
    aesop
  rw [shared,convexHull_pair,segment_eq_image_lineMap]
  ext p
  rw [mem_inter_iff,mem_low,mem_high]
  constructor
  · rintro ⟨⟨_,yx,hx⟩,⟨lo,xy,_⟩⟩
    refine ⟨p.1,⟨lo,hx⟩,?_⟩
    ext <;> simp [AffineMap.lineMap_apply_module] <;> linarith
  · rintro ⟨t,ht,rfl⟩
    simpa [AffineMap.lineMap_apply_module] using! ht

theorem triangulated_affine (f : P →ᵃ[ℝ] Space) :
    TriangulatedBand (f ∘ xy) := by
  let v : Fin 2 → Fin 3 → P := ![low,high]
  refine ⟨2,v,fun _ => f,?_,?_,?_,fun _ _ _ => rfl⟩
  · intro i; fin_cases i
    · change (1-0)*(1-0)-(1-0)*(0-0) ≠ (0:ℝ); norm_num
    · change (0-0)*(1-0)-(1-0)*(1-0) ≠ (0:ℝ); norm_num
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact common
    · rw [inter_comm,inter_comm (range _) (range _)]; exact common
    · exact (ne rfl).elim
  · ext p
    simp only [mem_iUnion,Fin.exists_fin_succ,IsEmpty.exists_iff,or_false]
    change ((0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1) ↔
      p ∈ triangle low ∨ p ∈ triangle high
    rw [mem_low,mem_high]
    constructor
    · rintro ⟨⟨x,y⟩,X,Y⟩
      rcases le_total p.1 p.2 with h|h
      · exact .inr ⟨x,h,Y⟩
      · exact .inl ⟨y,h,X⟩
    · rintro (⟨y,h,X⟩|⟨x,h,Y⟩)
      · exact ⟨⟨y.trans h,y⟩,X,h.trans X⟩
      · exact ⟨⟨x,x.trans h⟩,h.trans Y,Y⟩

end
end TrexagonTransfer.SourceText.BandTriangles
