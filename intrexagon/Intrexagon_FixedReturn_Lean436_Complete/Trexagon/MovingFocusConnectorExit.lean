import TrexagonCompat
import MovingFocusConnectors

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

noncomputable section

def connectorFaceParameter (outer face inner : ℝ) : ℝ :=
  (face-outer)/(inner-outer)

theorem connectorFaceParameter_spec {outer face inner : ℝ}
    (of : outer < face) (fi : face ≤ inner) :
    connectorFaceParameter outer face inner ∈ Ioc (0:ℝ) 1 ∧
      (1-connectorFaceParameter outer face inner)*outer +
        connectorFaceParameter outer face inner*inner=face := by
  have den : 0 < inner-outer := sub_pos.mpr (of.trans_le fi)
  have cancel := div_mul_cancel₀ (face-outer) den.ne'
  refine ⟨⟨div_pos (sub_pos.mpr of) den,
    (div_le_one den).mpr (sub_le_sub_right fi outer)⟩,?_⟩
  dsimp only [connectorFaceParameter]
  nlinarith only [cancel]

theorem connectorFaceParameter_lt_one {outer face inner : ℝ}
    (of : outer < face) (fi : face < inner) :
    connectorFaceParameter outer face inner<1 := by
  exact (div_lt_one (sub_pos.mpr (of.trans fi))).mpr
    (sub_lt_sub_right fi outer)

theorem connectorFaceParameter_unique {outer face inner k : ℝ}
    (oi : inner≠outer) :
    (1-k)*outer+k*inner=face ↔ k=connectorFaceParameter outer face inner := by
  have den : inner-outer≠0 := sub_ne_zero.mpr oi
  change (1-k)*outer+k*inner=face ↔ k=(face-outer)/(inner-outer)
  rw [eq_div_iff den]
  constructor <;> intro h <;> nlinarith only [h]

theorem connectorFaceParameter_lower_bound {outer face inner M : ℝ}
    (of : outer < face) (fi : face ≤ inner) (im : inner ≤ M) :
    0<(face-outer)/(M-outer) ∧
      (face-outer)/(M-outer)≤connectorFaceParameter outer face inner := by
  have num : 0<face-outer := sub_pos.mpr of
  have den : 0 < inner-outer := sub_pos.mpr (of.trans_le fi)
  have big : 0<M-outer := den.trans_le (sub_le_sub_right im outer)
  refine ⟨div_pos num big,?_⟩
  exact (div_le_div_iff₀ big den).mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right im outer) num.le)

theorem connectorFaceParameter_neg (outer face inner : ℝ) :
    connectorFaceParameter (-outer) (-face) (-inner)=
      connectorFaceParameter outer face inner := by
  unfold connectorFaceParameter
  rw [show -face- -outer= -(face-outer) by ring,
    show -inner- -outer= -(inner-outer) by ring, neg_div_neg_eq]

theorem connectorFaceParameter_spec_of_decreasing {outer face inner : ℝ}
    (fo : face<outer) (ifc : inner≤face) :
    connectorFaceParameter outer face inner ∈ Ioc (0:ℝ) 1 ∧
      (1-connectorFaceParameter outer face inner)*outer +
        connectorFaceParameter outer face inner*inner=face := by
  have reflected := connectorFaceParameter_spec (neg_lt_neg fo) (neg_le_neg ifc)
  rw [connectorFaceParameter_neg] at reflected
  refine ⟨reflected.1,?_⟩
  nlinarith only [reflected.2]

theorem connectorFaceParameter_uniform_interval {A B face M : ℝ}
    (AB : A≤B) (BF : B<face) (FM : face≤M) :
    let c := (face-B)/(M-A)
    0<c ∧ ∀ outer∈Icc A B, ∀ inner∈Icc face M,
      connectorFaceParameter outer face inner ∈ Icc c 1 ∧
      (1-connectorFaceParameter outer face inner)*outer +
        connectorFaceParameter outer face inner*inner=face := by
  have big : 0<M-A := sub_pos.mpr ((AB.trans_lt BF).trans_le FM)
  refine ⟨div_pos (sub_pos.mpr BF) big,?_⟩
  intro outer ho inner hi
  have of : outer<face := ho.2.trans_lt BF
  have den : 0 < inner-outer := sub_pos.mpr (of.trans_le hi.1)
  have num : 0≤face-outer := (sub_pos.mpr of).le
  obtain ⟨bounds,hit⟩ := connectorFaceParameter_spec of hi.1
  refine ⟨⟨?_,bounds.2⟩,hit⟩
  calc
    (face-B)/(M-A) ≤ (face-outer)/(M-A) :=
      div_le_div_of_nonneg_right (sub_le_sub_left ho.2 face) big.le
    _ ≤ connectorFaceParameter outer face inner :=
      (div_le_div_iff₀ big den).mpr
        (mul_le_mul_of_nonneg_left (by linarith only [ho.1,hi.2]) num)

theorem connectorFaceParameter_uniform_interval_decreasing {A B face m : ℝ}
    (AB : A≤B) (FA : face<A) (mF : m≤face) :
    let c := (A-face)/(B-m)
    0<c ∧ ∀ outer∈Icc A B, ∀ inner∈Icc m face,
      connectorFaceParameter outer face inner ∈ Icc c 1 ∧
      (1-connectorFaceParameter outer face inner)*outer +
        connectorFaceParameter outer face inner*inner=face := by
  have reflected := connectorFaceParameter_uniform_interval
    (neg_le_neg AB) (neg_lt_neg FA) (neg_le_neg mF)
  have cut : (-face- -A)/(-m- -B)=(A-face)/(B-m) := by
    congr 1 <;> ring
  dsimp only at reflected
  rw [cut] at reflected
  refine ⟨reflected.1,?_⟩
  intro outer ho inner hi
  obtain ⟨bounds,hit⟩ := reflected.2 (-outer)
    ⟨neg_le_neg ho.2,neg_le_neg ho.1⟩ (-inner)
    ⟨neg_le_neg hi.2,neg_le_neg hi.1⟩
  rw [connectorFaceParameter_neg] at bounds hit
  refine ⟨bounds,?_⟩
  nlinarith only [hit]

theorem connectorFaceParameter_tendsto {ι : Type*} {l : Filter ι}
    {o f i : ι→ℝ} {O F I : ℝ}
    (ho : Tendsto o l (𝓝 O)) (hf : Tendsto f l (𝓝 F))
    (hi : Tendsto i l (𝓝 I)) (ne : I≠O) :
    Tendsto (fun t => connectorFaceParameter (o t) (f t) (i t)) l
      (𝓝 (connectorFaceParameter O F I)) :=
  (hf.sub ho).div (hi.sub ho) (sub_ne_zero.mpr ne)

theorem connector_linear_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E→ₗ[ℝ] ℝ) (A P : E) {face : ℝ}
    (af : x A<face) (fp : face≤x P) :
    let k := connectorFaceParameter (x A) face (x P)
    k∈Ioc (0:ℝ) 1 ∧ x ((1-k) • A+k • P)=face := by
  obtain ⟨bounds,hit⟩ := connectorFaceParameter_spec af fp
  exact ⟨bounds,by simpa only [map_add,map_smul,smul_eq_mul] using! hit⟩

theorem connector_clearance_after_face {z : ℝ→ℝ} {b C A B face M : ℝ}
    (hb : 0<b) (hC : 0≤C) (AB : A≤B) (BF : B<face) (FM : face≤M)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ outer∈Icc A B, ∀ inner∈Icc face M,
      ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
      let k₀ := connectorFaceParameter outer face inner
      k₀∈Ioc (0:ℝ) 1 ∧ (1-k₀)*outer+k₀*inner=face ∧
      StrictMono (fun k : ℝ => s*((1-k)*U+k*(z s+δ*s))) ∧
      ∀ k∈Icc k₀ 1, 0<s*((1-k)*U+k*(z s+δ*s)) := by
  obtain ⟨positive,uniform⟩ := connectorFaceParameter_uniform_interval AB BF FM
  filter_upwards [connector_clearance hb hC positive jet] with s hs
  intro outer ho inner hi U δ hU hδ
  obtain ⟨bounds,hit⟩ := uniform outer ho inner hi
  obtain ⟨mono,sign⟩ := hs U δ hU hδ
  refine ⟨⟨positive.trans_le bounds.1,bounds.2⟩,hit,mono,?_⟩
  intro k hk
  exact sign k ⟨bounds.1.trans hk.1,hk.2⟩

theorem connector_clearance_after_face_decreasing {z : ℝ→ℝ} {b C A B face m : ℝ}
    (hb : 0<b) (hC : 0≤C) (AB : A≤B) (FA : face<A) (mF : m≤face)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b)) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), ∀ outer∈Icc A B, ∀ inner∈Icc m face,
      ∀ U δ : ℝ, |U|≤C*s^4 → 0≤δ →
      let k₀ := connectorFaceParameter outer face inner
      k₀∈Ioc (0:ℝ) 1 ∧ (1-k₀)*outer+k₀*inner=face ∧
      StrictMono (fun k : ℝ => s*((1-k)*U+k*(z s+δ*s))) ∧
      ∀ k∈Icc k₀ 1, 0<s*((1-k)*U+k*(z s+δ*s)) := by
  obtain ⟨positive,uniform⟩ := connectorFaceParameter_uniform_interval_decreasing AB FA mF
  filter_upwards [connector_clearance hb hC positive jet] with s hs
  intro outer ho inner hi U δ hU hδ
  obtain ⟨bounds,hit⟩ := uniform outer ho inner hi
  obtain ⟨mono,sign⟩ := hs U δ hU hδ
  refine ⟨⟨positive.trans_le bounds.1,bounds.2⟩,hit,mono,?_⟩
  intro k hk
  exact sign k ⟨bounds.1.trans hk.1,hk.2⟩

end
end Trefoil.MovingFocus
