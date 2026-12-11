import TrexagonCompat
import RelativeCapProfiles

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def capLine (α β x : ℝ) : ℝ :=
  (2*α*β+(β-α)*x)/(α+β)

noncomputable def capProfile (α β : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => max |x| (capLine α β x),by dsimp [capLine]; fun_prop⟩

noncomputable def asymmetricCorner (X A B : Space) (α β x : ℝ) : Space :=
  X+((capProfile α β x-x)/2) • (A-X)+((capProfile α β x+x)/2) • (B-X)

noncomputable def capTriangle (X A B : Space) (α β : ℝ) : Set Space :=
  {z | ∃ m n : ℝ, 0≤m ∧ 0≤n ∧ m/α+n/β≤1 ∧
    z=X+m • (A-X)+n • (B-X)}

theorem capLine_above_abs {α β x : ℝ} (ap : 0<α) (bp : 0<β)
    (hx : x∈Icc (-α) β) : |x|≤capLine α β x := by
  have den : 0<α+β := add_pos ap bp
  apply abs_le.mpr
  constructor
  · have h : -x≤capLine α β x := by
      apply (le_div_iff₀ den).mpr
      nlinarith [mul_nonneg bp.le (show 0≤α+x by linarith [hx.1])]
    linarith
  · apply (le_div_iff₀ den).mpr
    nlinarith [mul_nonneg ap.le (sub_nonneg.mpr hx.2)]

theorem capLine_bounded {α β x L U : ℝ} (ap : 0<α) (bp : 0<β)
    (hx : x∈Icc (-α) β) (la : L≤α) (lb : L≤β) (au : α≤U) (bu : β≤U) :
    L≤capLine α β x ∧ capLine α β x≤U := by
  have den : 0<α+β := add_pos ap bp
  constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr la),
      mul_nonneg (show 0≤α+x by linarith [hx.1]) (sub_nonneg.mpr lb)]
  · apply (div_le_iff₀ den).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr au),
      mul_nonneg (show 0≤α+x by linarith [hx.1]) (sub_nonneg.mpr bu)]

theorem capProfile_left {α β x : ℝ} (ap : 0<α) (bp : 0<β)
    (hx : x≤-α) : capProfile α β x = -x := by
  have xn : x≤0 := hx.trans (by linarith)
  have le : capLine α β x≤-x := by
    apply (div_le_iff₀ (add_pos ap bp)).mpr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos bp.le (show α+x≤0 by linarith)]
  simp [capProfile,abs_of_nonpos xn,max_eq_left le]

theorem capProfile_right {α β x : ℝ} (ap : 0<α) (bp : 0<β)
    (hx : β≤x) : capProfile α β x = x := by
  have xp : 0≤x := bp.le.trans hx
  have le : capLine α β x≤x := by
    apply (div_le_iff₀ (add_pos ap bp)).mpr
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ap.le (sub_nonpos.mpr hx)]
  simp [capProfile,abs_of_nonneg xp,max_eq_left le]

theorem capProfile_middle {α β x : ℝ} (ap : 0<α) (bp : 0<β)
    (hx : x∈Icc (-α) β) : capProfile α β x=capLine α β x :=
  max_eq_right (capLine_above_abs ap bp hx)

theorem asymmetricCorner_left {X A B : Space} {α β x : ℝ}
    (ap : 0<α) (bp : 0<β) (hx : x≤-α) :
    asymmetricCorner X A B α β x = edge X A (-x) := by
  rw [asymmetricCorner,capProfile_left ap bp hx]
  dsimp [edge]
  module

theorem asymmetricCorner_right {X A B : Space} {α β x : ℝ}
    (ap : 0<α) (bp : 0<β) (hx : β≤x) :
    asymmetricCorner X A B α β x = edge X B x := by
  rw [asymmetricCorner,capProfile_right ap bp hx]
  dsimp [edge]
  module

theorem asymmetricCorner_middle {X A B : Space} {α β x : ℝ}
    (ap : 0<α) (bp : 0<β) (hx : x∈Icc (-α) β) :
    asymmetricCorner X A B α β x =
      edge (edge X A α) (edge X B β) ((x+α)/(α+β)) := by
  rw [asymmetricCorner,capProfile_middle ap bp hx]
  have left : (capLine α β x-x)/2=(1-(x+α)/(α+β))*α := by
    dsimp [capLine]; field_simp <;> ring
  have right : (capLine α β x+x)/2=((x+α)/(α+β))*β := by
    dsimp [capLine]; field_simp <;> ring
  rw [left,right]
  dsimp [edge]
  module

theorem asymmetricCorner_trace {X A B : Space} {α β : ℝ}
    (ha : α∈Ioo (0:ℝ) 1) (hb : β∈Ioo (0:ℝ) 1) :
    asymmetricCorner X A B α β '' Icc (-1:ℝ) 1 =
      (edge X A '' Icc α 1 ∪
        edge (edge X A α) (edge X B β) '' Icc (0:ℝ) 1) ∪
      edge X B '' Icc β 1 := by
  have den := add_pos ha.1 hb.1
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    by_cases left : x≤-α
    · exact Or.inl (.inl ⟨-x,⟨by linarith,by linarith [hx.1]⟩,
        (asymmetricCorner_left ha.1 hb.1 left).symm⟩)
    by_cases right : β≤x
    · exact Or.inr ⟨x,⟨right,hx.2⟩,(asymmetricCorner_right ha.1 hb.1 right).symm⟩
    have middle : x∈Icc (-α) β := ⟨le_of_not_ge left,le_of_not_ge right⟩
    refine Or.inl (.inr ⟨(x+α)/(α+β),⟨?_,?_⟩,
      (asymmetricCorner_middle ha.1 hb.1 middle).symm⟩)
    · exact div_nonneg (by linarith [middle.1]) den.le
    · exact (div_le_one den).mpr (by linarith [middle.2])
  · rintro ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨u,hu,rfl⟩)
    · refine ⟨-u,⟨by linarith [hu.2],by linarith [hu.1,ha.1]⟩,?_⟩
      simpa using! asymmetricCorner_left (X:=X) (A:=A) (B:=B) ha.1 hb.1
        (show -u≤-α by linarith [hu.1])
    · let x := -α+u*(α+β)
      have middle : x∈Icc (-α) β := by
        dsimp [x]; constructor <;> nlinarith [mul_nonneg hu.1 den.le,
          mul_nonneg (sub_nonneg.mpr hu.2) den.le]
      refine ⟨x,⟨by linarith [middle.1,ha.2],by linarith [middle.2,hb.2]⟩,?_⟩
      rw [asymmetricCorner_middle ha.1 hb.1 middle]
      congr 1
      dsimp [x]
      field_simp <;> ring
    · exact ⟨u,⟨by linarith [hu.1,hb.1],hu.2⟩,
        asymmetricCorner_right ha.1 hb.1 hu.1⟩

end
end Trefoil.Tangle
