import TrexagonCompat
import SourceMoise

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Filter Topology Trefoil Trefoil.Tangle
open Trefoil.Tangle.BandTrim MarkedCrossingChart PlanarBand PlanarBand.Direct
noncomputable section

abbrev S := AmbientThreeSphere
abbrev point := finitePoint pole
abbrev Sq := Time × Time

noncomputable def solidCube : Set Space := {x | ‖coordinateMap x‖ ≤ 4}

noncomputable def faceMap (lower : Bool) (x : Space) : S :=
  if lower then
    if x=0 then pole else point ((16 / ‖coordinateMap x‖^2) • x)
  else point x

@[simp] theorem upper (x : Space) : faceMap false x = point x := rfl

theorem agree_on_boundary {x : Space} (hx : ‖coordinateMap x‖=4) :
    faceMap true x = faceMap false x := by
  have nz : x ≠ 0 := by rintro rfl; simp at hx
  simp only [faceMap,if_true,if_false,if_neg nz,hx]
  norm_num

theorem cap_images_cover (z : S) : ∃ c x, x ∈ solidCube ∧ faceMap c x = z := by
  by_cases eq : z=pole
  · exact ⟨true,0,by simp [solidCube],by simp [faceMap,eq]⟩
  have h : z ∈ range point := by rw [finitePoint_range]; exact eq
  obtain ⟨x,rfl⟩ := h
  by_cases small : x ∈ solidCube
  · exact ⟨false,x,small,rfl⟩
  have large : 4 < ‖coordinateMap x‖ := lt_of_not_ge small
  let r := ‖coordinateMap x‖
  have pos : 0 < r := lt_trans (by norm_num) large
  let y := (16/r^2) • x
  have mag : ‖coordinateMap y‖ = 16/r := by
    simp only [y,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 16/r^2)]
    change (16/r^2)*r=16/r
    field_simp <;> ring
  have yn : y ≠ 0 := by
    intro bad
    have zz : (0 : ℝ) = 16/r := by simpa [bad] using! mag
    linarith [show (0:ℝ)<16/r by positivity]
  refine ⟨true,y,?_,?_⟩
  · change ‖coordinateMap y‖ ≤ 4
    rw [mag,div_le_iff₀ pos]
    linarith
  · simp only [faceMap,if_true,if_neg yn,mag,y,smul_smul]
    have val : 16 / (16/r)^2 * (16/r^2) = 1 := by field_simp <;> ring
    rw [val,one_smul]

inductive Carrier : Set S → Prop
  | empty : Carrier ∅
  | patch (c : Bool) (D : Set Space) (A : Space →ᵃ[ℝ] Space)
      (poly : Polyhedral D ∨ FiniteTriangles D) (inside : MapsTo A D solidCube) :
      Carrier ((faceMap c ∘ A) '' D)
  | union {D E : Set S} : Carrier D → Carrier E → Carrier (D ∪ E)

noncomputable def PLBand (b : Sq → S) : Prop :=
  ∃ (n : ℕ) (side : Fin n → Bool) (C : Fin n → Set (ℝ × ℝ))
      (A : Fin n → (ℝ × ℝ) →ᵃ[ℝ] Space),
    (∀ i, Polyhedral (C i)) ∧ (∀ p : Sq, ∃ i, (p.1.val,p.2.val) ∈ C i) ∧
    ∀ i (p : Sq), (p.1.val,p.2.val) ∈ C i →
      A i (p.1.val,p.2.val) ∈ solidCube ∧ b p = faceMap (side i) (A i (p.1.val,p.2.val))

noncomputable def Knot (K : Set S) : Prop := Carrier K ∧ ∃ a : Circle → S, IsEmbedding a ∧ range a=K

noncomputable def Disk (D K : Set S) : Prop :=
  Carrier D ∧ ∃ f : PlaneDisk → S, IsEmbedding f ∧ range f=D ∧ f '' diskRim=K

noncomputable def Unknot (K : Set S) : Prop := ∃ D, Disk D K

noncomputable def Splits (D : Set S) (L : Bool → Set S) : Prop :=
  Carrier D ∧ (∃ r : ℝ, 0<r ∧ Nonempty (sphere (0 : Coordinates) r ≃ₜ D)) ∧
  OpenSides D (L false) (L true)

noncomputable def Band (L : Bool → Set S) (b : Sq → S) : Prop :=
  (∀ e, Knot (L e)) ∧ Disjoint (L false) (L true) ∧ PLBand b ∧ IsEmbedding b ∧
    ∀ e p, b p ∈ L e ↔ p.2=face e

noncomputable def attachEdges : Set Sq := {p | p.2=0 ∨ p.2=1}
noncomputable def otherEdges : Set Sq := {p | p.1=0 ∨ p.1=1}

noncomputable def bandSum (L : Bool → Set S) (b : Sq → S) :=
  ((L false ∪ L true) \ b '' attachEdges) ∪ b '' otherEdges

noncomputable def MiyazakiBand (L : Bool → Set S) (b : Sq → S) := Band L (b ∘ Prod.swap)
noncomputable def exchanged (L : Bool → Set S) (b : Sq → S) := bandSum L (b ∘ Prod.swap)

noncomputable def ScharlemannInMiyazaki : Prop :=
  ∀ L b, MiyazakiBand L b → (∃ D, Splits D L) → Unknot (exchanged L b) →
    (∀ e, Unknot (L e)) ∧ ∃ D, Splits D L ∧
      ∃ u : Time, 0<u ∧ u<1 ∧ range b ∩ D = b '' {p : Sq | p.1=u}

noncomputable def AlexanderInBrown : Prop :=
  ∀ D : Set S, (∃ r : ℝ, 0<r ∧ Nonempty (sphere (0 : Coordinates) r ≃ₜ D)) →
    Carrier D → ∃ H : S ≃ₜ S, H '' D = equator

end
end TrexagonTransfer.SourceText.FixedPL
