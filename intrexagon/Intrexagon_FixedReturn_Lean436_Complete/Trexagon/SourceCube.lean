import TrexagonCompat
import IntervalGerms

namespace TrexagonTransfer.SourceText
open Set Filter Topology Trefoil Trefoil.Tangle PlanarBand PlanarBand.Direct
noncomputable section

noncomputable def FlatLineAt (q : Time → Space) (t : Time) : Prop :=
  ∃ (F : OpenPartialHomeomorph Space (ℝ × ℂ)) (a b : ℝ),
    q t ∈ F.source ∧ a < b ∧ (((F (q t)).1=a ∨ (F (q t)).1=b) ↔ t=0 ∨ t=1) ∧
    ∀ᶠ y in 𝓝 (q t), y ∈ range q ↔ F y ∈ Icc a b ×ˢ ({0} : Set ℂ)

inductive CubeShape | line | square | solid
open CubeShape

abbrev Box : CubeShape → Type
  | line => Time
  | CubeShape.square => Fin 2 → Time
  | solid => Fin 3 → Time

noncomputable def mid : Time := ⟨1/2,by norm_num,by norm_num⟩
noncomputable def center : (k : CubeShape) → Box k
  | line => mid
  | CubeShape.square => fun _ => mid
  | solid => fun _ => mid

noncomputable def inner (d : ℝ) : (k : CubeShape) → Set (Box k)
  | line => {t | d ≤ t.val ∧ t.val ≤ 1-d}
  | CubeShape.square => {p | ∀ i, d ≤ (p i).val ∧ (p i).val ≤ 1-d}
  | solid => {p | ∀ i, d ≤ (p i).val ∧ (p i).val ≤ 1-d}

noncomputable def collar (d : ℝ) : (k : CubeShape) → Set (Box k)
  | line => {t | t.val ≤ d ∨ 1-d ≤ t.val}
  | CubeShape.square => {p | ∃ i, (p i).val ≤ d ∨ 1-d ≤ (p i).val}
  | solid => {p | ∃ i, (p i).val ≤ d ∨ 1-d ≤ (p i).val}

private noncomputable def std2 (x : Fin 2 → Time) : Space := !₂[(x 0).val,(x 1).val,0]
private noncomputable def std3 (x : Fin 3 → Time) : Space := WithLp.toLp 2 (fun i => (x i).val)

noncomputable def FlatBox {n : ℕ} (std : (Fin n → Time) → Space) (q : (Fin n → Time) → Space) : Prop :=
  ∀ t, ∃ (F : OpenPartialHomeomorph Space Space) (s : Fin n → Time), q t ∈ F.source ∧
    F (q t) = std s ∧ ((∃ i, t i = 0 ∨ t i = 1) ↔ ∃ i, s i=0 ∨ s i=1) ∧
    ∀ᶠ y in 𝓝 (q t), y ∈ range q ↔ F y ∈ range std

noncomputable def BoxPL {n : ℕ} (q : (Fin n → Time) → Space) (D : Set (Fin n → Time)) : Prop :=
  ∀ t ∈ D, ∃ (N : Set (Fin n → Time)) (m : ℕ) (C : Fin m → Set (Fin n → ℝ))
      (A : Fin m → (Fin n → ℝ) →ᵃ[ℝ] Space), N ∈ 𝓝 t ∧ (∀ i, Polyhedral (C i)) ∧
      (∀ s ∈ N ∩ D, ∃ i, (fun j => (s j).val) ∈ C i) ∧
      ∀ i s, s ∈ N ∩ D → (fun j => (s j).val) ∈ C i → q s = A i (fun j => (s j).val)

noncomputable def LocalFlatEmbedding : (k : CubeShape) → (Box k → Space) → Prop
  | line,q => IsEmbedding q ∧ ∀ t, FlatLineAt q t
  | CubeShape.square,q => IsEmbedding q ∧ FlatBox std2 q
  | solid,q => IsEmbedding q ∧ FlatBox std3 q

noncomputable def CubePL : (k : CubeShape) → (Box k → Space) → Set (Box k) → Prop
  | line,q,D => ∀ t ∈ D, LinePLAt q D t
  | CubeShape.square,q,D => BoxPL q D
  | solid,q,D => BoxPL q D

noncomputable def CernavskiiCubeCorollary : Prop :=
  ∀ (k : CubeShape) (q : Box k → Space), LocalFlatEmbedding k q →
    ∀ d : ℝ, 0 < d → d < 1/2 → CubePL k q (collar d k) →
    ∀ U : Set Space, U ∈ 𝓝ˢ (q '' inner d k) →
    ∃ H : Space ≃ₜ Space, EqOn H id Uᶜ ∧ CubePL k (H ∘ q) {center k}ᶜ

theorem flatLine_of_global {q : Time → Space} (flat : FlatInterval q) (t : Time) : FlatLineAt q t := by
  obtain ⟨F,a,b,lt,ends,germ⟩ := flat t
  exact ⟨F.toOpenPartialHomeomorph,a,b,trivial,lt,ends,germ⟩

private noncomputable def affineFn (a b : Space) : ℝ →ᵃ[ℝ] Space where
  toFun t := a+t • b
  linear := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight b
  map_vadd' p v := by
    change a+(v+p) • b = v • b + (a+p • b)
    rw [add_smul]; abel

theorem collarPL {q : Time → Space} {d : ℝ} (small : d < 1/2)
    (left : ∃ a b, ∀ t : Time, t.val ≤ d → q t = a+t.val • b)
    (right : ∃ a b, ∀ t : Time, 1-d ≤ t.val → q t = a+t.val • b) :
    CubePL line q (collar d line) := by
  obtain ⟨a,b,L⟩ := left
  obtain ⟨c,e,R⟩ := right
  intro t ht
  change t.val ≤ d ∨ 1-d ≤ t.val at ht
  rcases ht with h|h
  · have nb : {s : Time | s.val < 1-d} ∈ 𝓝 t :=
      continuous_subtype_val.continuousAt.eventually_lt_const (by linarith)
    obtain ⟨l,r,win,lo,hi,sub⟩ := window nb
    have form (s : Time) (h1 : s ∈ Icc l r) (h2 : s ∈ collar d line) : q s = affineFn a b s.val :=
      L s (h2.resolve_right (not_le.mpr (sub h1)))
    exact ⟨l,r,_,_,win,lo,hi,fun s hs => form s ⟨hs.1.1,hs.1.2.trans hi⟩ hs.2,
      fun s hs => form s ⟨lo.trans hs.1.1,hs.1.2⟩ hs.2⟩
  · have nb : {s : Time | d < s.val} ∈ 𝓝 t :=
      continuous_subtype_val.continuousAt.eventually_const_lt (by linarith)
    obtain ⟨l,r,win,lo,hi,sub⟩ := window nb
    have form (s : Time) (h1 : s ∈ Icc l r) (h2 : s ∈ collar d line) : q s = affineFn c e s.val :=
      R s (h2.resolve_left (not_le.mpr (sub h1)))
    exact ⟨l,r,_,_,win,lo,hi,fun s hs => form s ⟨hs.1.1,hs.1.2.trans hi⟩ hs.2,
      fun s hs => form s ⟨lo.trans hs.1.1,hs.1.2⟩ hs.2⟩

end
end TrexagonTransfer.SourceText
