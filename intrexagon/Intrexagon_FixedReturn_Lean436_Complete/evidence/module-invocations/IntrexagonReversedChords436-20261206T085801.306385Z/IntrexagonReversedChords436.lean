import TrexagonDirectSamplingEndpoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Two reversed chords

In affine coordinates with return on the X-axis, the earlier chord is farther
along the return than the later chord. Nine chamber determinants are strictly
positive at this configuration. The only two zero determinants become positive
when the upper endpoint of the earlier chord moves to positive Z and the lower
endpoint of the later chord moves to negative Y. Those moves can be selected
independently and simultaneously. All six resulting vertices remain on the
original curve in their original cyclic order.
-/

namespace Intrexagon.ReversedChords

open Set Filter Trefoil Trefoil.DirectSampling
open scoped Topology
noncomputable section

/-- The six vertices before moving the two transverse endpoints. -/
def baseVertices (b c d am ap bmLen bpLen : ℝ) : Fin 6 → Space :=
  ![!₂[0,0,0], !₂[c,-am,0], !₂[c,ap,0], !₂[b,0,-bmLen], !₂[b,0,bpLen], !₂[d,0,0]]

/-- The same list with only `C₊` and `B₋` varying. -/
def movingVertices (b c d am bpLen : ℝ) (p : Space × Space) : Fin 6 → Space :=
  ![!₂[0,0,0], !₂[c,-am,0], p.1, p.2, !₂[b,0,bpLen], !₂[d,0,0]]

private def baseMinor (b c d am ap bmLen bpLen : ℝ) : Minor → ℝ
  | .frame => am * bpLen * d
  | .early₁ => ap * bpLen * d
  | .early₂ => 0
  | .early₃ => (am+ap) * bpLen * c
  | .early₄ => (am+ap) * bpLen * (d-c)
  | .late₁ => 0
  | .late₂ => am * bmLen * d
  | .late₃ => am * b * (bmLen+bpLen)
  | .late₄ => am * (d-b) * (bmLen+bpLen)
  | .cross => ap * bmLen * d
  | .height => (c-b) * (am+ap) * (bmLen+bpLen)

private theorem base_minor (b c d am ap bmLen bpLen : ℝ) (j : Minor) :
    signedMinor (homogeneous (baseVertices b c d am ap bmLen bpLen)) j =
      baseMinor b c d am ap bmLen bpLen j := by
  cases j <;>
    simp [signedMinor, homogeneous, affineRow, baseVertices, baseMinor,
      det4, longitudinal, transverse] <;> ring

private theorem nine_base_minors_positive {b c d am ap bmLen bpLen : ℝ}
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < am) (hap : 0 < ap) (hbm : 0 < bmLen) (hbp : 0 < bpLen)
    {j : Minor} (h₁ : j ≠ .early₂) (h₂ : j ≠ .late₁) :
    0 < signedMinor (homogeneous (baseVertices b c d am ap bmLen bpLen)) j := by
  rw [base_minor]
  have hc : 0 < c := hb.trans hbc
  have hd : 0 < d := hc.trans hcd
  have hdc : 0 < d-c := sub_pos.mpr hcd
  have hdb : 0 < d-b := sub_pos.mpr (hbc.trans hcd)
  have hcb : 0 < c-b := sub_pos.mpr hbc
  cases j <;> simp_all only [baseMinor, ne_eq, not_true_eq_false] <;> positivity

private theorem moving_minor_continuous (b c d am bpLen : ℝ) (j : Minor) :
    Continuous (fun p : Space × Space =>
      signedMinor (homogeneous (movingVertices b c d am bpLen p)) j) := by
  cases j <;>
    simp only [signedMinor, homogeneous, affineRow, movingVertices, det4,
      longitudinal, transverse, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> fun_prop

/-- The two determinants that vanish in the unmoved configuration depend only
on the intended transverse sides, even when the other coordinates move. -/
theorem opening_minors (b c d am bpLen : ℝ) (C B : Space) :
    signedMinor (homogeneous (movingVertices b c d am bpLen (C,B))) .early₂ =
      am * d * C 2 ∧
    signedMinor (homogeneous (movingVertices b c d am bpLen (C,B))) .late₁ =
      -(bpLen * d * B 1) := by
  constructor <;>
    simp [signedMinor, homogeneous, affineRow, movingVertices, det4,
      longitudinal, transverse] <;> ring

/-- Near the crossed-chord configuration, choosing the two indicated sides
opens all three strict piercings at once. -/
theorem chamberSigns_near_reversed_chords {b c d am ap bmLen bpLen : ℝ}
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < am) (hap : 0 < ap) (hbm : 0 < bmLen) (hbp : 0 < bpLen) :
    ∀ᶠ p : Space × Space in 𝓝 (!₂[c,ap,0], !₂[b,0,-bmLen]),
      0 < p.1 2 → p.2 1 < 0 →
      ChamberSigns 1 (homogeneous (movingVertices b c d am bpLen p)) := by
  have each (j : Minor) : ∀ᶠ p : Space × Space in 𝓝 (!₂[c,ap,0], !₂[b,0,-bmLen]),
      j ≠ .early₂ → j ≠ .late₁ →
      0 < signedMinor (homogeneous (movingVertices b c d am bpLen p)) j := by
    by_cases h₁ : j = .early₂
    · simp [h₁]
    by_cases h₂ : j = .late₁
    · simp [h₂]
    have hp := nine_base_minors_positive hb hbc hcd ham hap hbm hbp h₁ h₂
    exact ((moving_minor_continuous b c d am bpLen j).tendsto
      ((!₂[c,ap,0] : Space), (!₂[b,0,-bmLen] : Space))).eventually_const_lt hp |>.mono
      (fun _ h _ _ => h)
  filter_upwards [each .frame, each .early₁, each .early₃, each .early₄,
    each .late₂, each .late₃, each .late₄, each .cross, each .height]
    with p h0 h1 h3 h4 h6 h7 h8 h9 h10
  intro cp bn j
  have hd : 0 < d := hb.trans (hbc.trans hcd)
  have ho := opening_minors b c d am bpLen p.1 p.2
  change 0 < 1 * signedMinor (homogeneous (movingVertices b c d am bpLen p)) j
  rw [one_mul]
  cases j
  · exact h0 (by decide) (by decide)
  · exact h1 (by decide) (by decide)
  · rw [ho.1]; exact mul_pos (mul_pos ham hd) cp
  · exact h3 (by decide) (by decide)
  · exact h4 (by decide) (by decide)
  · rw [ho.2]; exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hbp hd) bn)
  · exact h6 (by decide) (by decide)
  · exact h7 (by decide) (by decide)
  · exact h8 (by decide) (by decide)
  · exact h9 (by decide) (by decide)
  · exact h10 (by decide) (by decide)

/-- A transverse scalar function takes positive values arbitrarily nearby. -/
theorem frequently_pos_of_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hz : f x = 0) (hn : deriv f x ≠ 0) : ∃ᶠ y in 𝓝 x, 0 < f y := by
  by_contra h
  have hh : ∀ᶠ y in 𝓝 x, f y ≤ f x := by
    filter_upwards [not_frequently.mp h] with y hy
    rw [hz]
    exact le_of_not_gt hy
  exact hn (show IsLocalMax f x from hh).deriv_eq_zero

/-- A transverse scalar function takes negative values arbitrarily nearby. -/
theorem frequently_neg_of_deriv_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (hz : f x = 0) (hn : deriv f x ≠ 0) : ∃ᶠ y in 𝓝 x, f y < 0 := by
  by_contra h
  have hh : ∀ᶠ y in 𝓝 x, f x ≤ f y := by
    filter_upwards [not_frequently.mp h] with y hy
    rw [hz]
    exact le_of_not_gt hy
  exact hn (show IsLocalMin f x from hh).deriv_eq_zero

/-- An affine-normalized original curve with two reversed transverse chords
has six chamber samples, in the original source order. Only two endpoints
are moved, and the moves may be arbitrarily small. -/
theorem chamberSamples_of_normalized_reversed_chords
    {f : ℝ → Space} (hf : Continuous f)
    {a cm cp bm bp dₛ b c d am ap bmLen bpLen : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hA : f a = !₂[0,0,0]) (hCm : f cm = !₂[c,-am,0])
    (hCp : f cp = !₂[c,ap,0]) (hBm : f bm = !₂[b,0,-bmLen])
    (hBp : f bp = !₂[b,0,bpLen]) (hD : f dₛ = !₂[d,0,0])
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < am) (hap : 0 < ap) (hbm : 0 < bmLen) (hbp : 0 < bpLen)
    (transC : deriv (fun s => f s 2) cp ≠ 0)
    (transB : deriv (fun s => f s 1) bm ≠ 0) : HasChamberSamples f := by
  have signC := frequently_pos_of_deriv_ne_zero (by rw [hCp]; rfl) transC
  have signB := frequently_neg_of_deriv_ne_zero (by rw [hBm]; rfl) transB
  have signs : ∃ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), 0 < f p.1 2 ∧ f p.2 1 < 0 := by
    rw [nhds_prod_eq]
    exact frequently_prod_and.mpr ⟨signC,signB⟩
  have pair_cont : Continuous (fun p : ℝ × ℝ => (f p.1, f p.2)) :=
    (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
  have tend := pair_cont.tendsto (cp,bm)
  change Tendsto (fun p : ℝ × ℝ => (f p.1, f p.2)) (𝓝 (cp,bm)) (𝓝 (f cp,f bm)) at tend
  rw [hCp,hBm] at tend
  have near := tend.eventually
    (chamberSigns_near_reversed_chords hb hbc hcd ham hap hbm hbp)
  have near' : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), 0 < f p.1 2 → f p.2 1 < 0 →
      ChamberSigns 1 (homogeneous (movingVertices b c d am bpLen (f p.1,f p.2))) := by
    simpa only [hCp,hBm] using near
  have order : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), cm < p.1 ∧ p.1 < p.2 ∧ p.2 < bp := by
    have first : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), cm < p.1 :=
      continuousAt_fst.eventually_const_lt horder.2.1
    have second : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), p.1 < p.2 :=
      continuousAt_fst.eventually_lt continuousAt_snd horder.2.2.1
    have third : ∀ᶠ p : ℝ × ℝ in 𝓝 (cp,bm), p.2 < bp :=
      continuousAt_snd.eventually_lt_const horder.2.2.2.1
    exact first.and (second.and third)
  obtain ⟨p,hsg,hnear,hord⟩ := (signs.and_eventually (near'.and order)).exists
  let t : Fin 6 → ℝ := ![a,cm,p.1,p.2,bp,dₛ]
  refine ⟨t,?_,hspan,1,?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact horder.1
    · exact hord.1
    · exact hord.2.1
    · exact hord.2.2
    · exact horder.2.2.2.2
  · have vertices : (fun i => f (t i)) = movingVertices b c d am bpLen (f p.1,f p.2) := by
      funext i
      fin_cases i <;> simp [t,movingVertices,hA,hCm,hBp,hD]
    have ss := hnear hsg.1 hsg.2
    rw [← vertices] at ss
    exact ss

/-- The normalized two-reversed-chords lemma, with the conclusion expressed as
an embedded original-vertex hexagon ambient isotopic to a trefoil. -/
theorem hexagon_of_normalized_reversed_chords
    (K : AnalyticKnot)
    {a cm cp bm bp dₛ b c d am ap bmLen bpLen : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hA : K.curve a = !₂[0,0,0]) (hCm : K.curve cm = !₂[c,-am,0])
    (hCp : K.curve cp = !₂[c,ap,0]) (hBm : K.curve bm = !₂[b,0,-bmLen])
    (hBp : K.curve bp = !₂[b,0,bpLen]) (hD : K.curve dₛ = !₂[d,0,0])
    (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (ham : 0 < am) (hap : 0 < ap) (hbm : 0 < bmLen) (hbp : 0 < bpLen)
    (transC : deriv (fun s => K.curve s 2) cp ≠ 0)
    (transB : deriv (fun s => K.curve s 1) bm ≠ 0) : HasTrefoilHexagon K := by
  apply hasHexagon_of_chamberSamples K
  exact chamberSamples_of_normalized_reversed_chords (K.analytic.contDiff (n:=1)).continuous horder hspan
    hA hCm hCp hBm hBp hD hb hbc hcd ham hap hbm hbp transC transB


private theorem linear_frame {X U W : Space}
    (ind : LinearIndependent ℝ ![X,U,W]) :
    ∃ L : Fin 3 → Space →L[ℝ] ℝ,
      (∀ i j : Fin 3, L i ((![X,U,W] : Fin 3 → Space) j) = if j=i then 1 else 0) ∧
      (∀ V : Space, L 0 V • X + L 1 V • U + L 2 V • W = V) := by
  let B := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bv : (B : Fin 3 → Space) = ![X,U,W] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L (i : Fin 3) := LinearMap.toContinuousLinearMap (B.coord i)
  refine ⟨L, ?_, ?_⟩
  · intro i j
    rw [← bv]
    simp [L,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  · intro V
    have rep := B.sum_repr V
    rw [Fin.sum_univ_three] at rep
    change L 0 V • B 0 + L 1 V • B 1 + L 2 V • B 2 = V at rep
    simpa only [bv,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using rep

private theorem endpoint_from_crossing {A D M P : Space} {x v : ℝ}
    (meet : edge M P v = edge A D x) :
    M-A = x • (D-A) + (-v) • (P-M) ∧
    P-A = x • (D-A) + (1-v) • (P-M) := by
  have e : (M-A) + v • (P-M) = x • (D-A) := by
    calc
      _ = edge M P v - A := by unfold edge; module
      _ = edge A D x - A := by rw [meet]
      _ = _ := by unfold edge; module
  constructor
  · calc
      M-A = ((M-A) + v • (P-M)) - v • (P-M) := by abel
      _ = _ := by rw [e]; module
  · calc
      P-A = ((M-A) + v • (P-M)) + (1-v) • (P-M) := by module
      _ = _ := by rw [e]

/-- Two properly crossing original chords in distinct planes, whose order along
the return reverses their source order, give an original-vertex trefoil hexagon.
Only transversality at the two endpoints that are moved is needed. -/
theorem chamberSamples_of_reversed_transverse_chords
    {γ : ℝ → Space} (smooth : ContDiff ℝ 1 γ) {a cm cp bm bp dₛ b c v w : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (meetC : edge (γ cm) (γ cp) v = edge (γ a) (γ dₛ) c)
    (meetB : edge (γ bm) (γ bp) w = edge (γ a) (γ dₛ) b)
    (distinctPlanes : LinearIndependent ℝ
      ![γ dₛ-γ a, γ cp-γ cm, γ bp-γ bm])
    (transC : LinearIndependent ℝ
      ![γ dₛ-γ a, γ cp-γ cm, deriv γ cp])
    (transB : LinearIndependent ℝ
      ![γ dₛ-γ a, γ bp-γ bm, deriv γ bm]) :
    HasChamberSamples γ := by
  let X := γ dₛ-γ a
  let U := γ cp-γ cm
  let W := γ bp-γ bm
  obtain ⟨L,co,rep⟩ := linear_frame distinctPlanes
  have xco (i : Fin 3) : L i X = if (0:Fin 3)=i then 1 else 0 := co i 0
  have uco (i : Fin 3) : L i U = if (1:Fin 3)=i then 1 else 0 := co i 1
  have wco (i : Fin 3) : L i W = if (2:Fin 3)=i then 1 else 0 := co i 2
  have cv := endpoint_from_crossing meetC
  have bw := endpoint_from_crossing meetB
  let f (s : ℝ) := inSpatialFrame L (γ a) (γ s)
  have hf : Continuous f := by
    have ck : Continuous γ := smooth.continuous
    dsimp [f,inSpatialFrame]
    fun_prop
  have coord (s : ℝ) (i : Fin 3) : f s i = L i (γ s-γ a) := by
    fin_cases i <;> rfl
  have fa : f a = !₂[0,0,0] := by
    ext i; rw [coord]; simp; fin_cases i <;> rfl
  have fd : f dₛ = !₂[1,0,0] := by
    ext i; rw [coord]; change L i X = _; rw [xco]; fin_cases i <;> rfl
  have fcm : f cm = !₂[c,-v,0] := by
    ext i
    rw [coord,cv.1,map_add,map_smul,map_smul]
    change c * L i X + (-v) * L i U = _
    rw [xco,uco]
    fin_cases i <;> simp
  have fcp : f cp = !₂[c,1-v,0] := by
    ext i
    rw [coord,cv.2,map_add,map_smul,map_smul]
    change c * L i X + (1-v) * L i U = _
    rw [xco,uco]
    fin_cases i <;> simp
  have fbm : f bm = !₂[b,0,-w] := by
    ext i
    rw [coord,bw.1,map_add,map_smul,map_smul]
    change b * L i X + (-w) * L i W = _
    rw [xco,wco]
    fin_cases i <;> simp
  have fbp : f bp = !₂[b,0,1-w] := by
    ext i
    rw [coord,bw.2,map_add,map_smul,map_smul]
    change b * L i X + (1-w) * L i W = _
    rw [xco,wco]
    fin_cases i <;> simp
  have dc : L 2 (deriv γ cp) ≠ 0 := by
    intro z
    have reconstruct := rep (deriv γ cp)
    rw [z,zero_smul,add_zero] at reconstruct
    have eq : L 0 (deriv γ cp) • X + L 1 (deriv γ cp) • U +
        (-1:ℝ) • deriv γ cp = 0 := by
      rw [reconstruct,neg_one_smul,add_neg_cancel]
    have kill := Fintype.linearIndependent_iff.mp transC
      ![L 0 (deriv γ cp),L 1 (deriv γ cp),-1]
      (by simpa [Fin.sum_univ_three,X,U,W] using eq) 2
    norm_num at kill
  have db : L 1 (deriv γ bm) ≠ 0 := by
    intro z
    have reconstruct := rep (deriv γ bm)
    rw [z,zero_smul,add_zero] at reconstruct
    have eq : L 0 (deriv γ bm) • X + L 2 (deriv γ bm) • W +
        (-1:ℝ) • deriv γ bm = 0 := by
      rw [reconstruct,neg_one_smul,add_neg_cancel]
    have kill := Fintype.linearIndependent_iff.mp transB
      ![L 0 (deriv γ bm),L 2 (deriv γ bm),-1]
      (by simpa [Fin.sum_univ_three,X,U,W] using eq) 2
    norm_num at kill
  have derivative (s : ℝ) (i : Fin 3) :
      deriv (fun z => f z i) s = L i (deriv γ s) := by
    have dK := (smooth.differentiable (by norm_num) s).hasDerivAt
    have h := (L i).hasFDerivAt.comp_hasDerivAt s (dK.sub_const (γ a))
    have same : (fun z => f z i) = (fun z => L i (γ z-γ a)) := funext (fun z => coord z i)
    rw [same]
    exact h.deriv
  have samples : HasChamberSamples f :=
    chamberSamples_of_normalized_reversed_chords hf horder hspan fa fcm fcp fbm fbp fd
      hb hbc hc hv.1 (sub_pos.mpr hv.2) hw.1 (sub_pos.mpr hw.2)
      (by rw [derivative]; exact dc) (by rw [derivative]; exact db)
  exact samples_of_frame L (γ a) samples


/-- Coordinate-free original-curve version for distinct chord planes. -/
theorem hexagon_of_reversed_transverse_chords
    (K : AnalyticKnot) {a cm cp bm bp dₛ b c v w : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (meetC : edge (K.curve cm) (K.curve cp) v = edge (K.curve a) (K.curve dₛ) c)
    (meetB : edge (K.curve bm) (K.curve bp) w = edge (K.curve a) (K.curve dₛ) b)
    (distinctPlanes : LinearIndependent ℝ
      ![K.curve dₛ-K.curve a, K.curve cp-K.curve cm, K.curve bp-K.curve bm])
    (transC : LinearIndependent ℝ
      ![K.curve dₛ-K.curve a, K.curve cp-K.curve cm, deriv K.curve cp])
    (transB : LinearIndependent ℝ
      ![K.curve dₛ-K.curve a, K.curve bp-K.curve bm, deriv K.curve bm]) :
    HasTrefoilHexagon K := by
  apply hasHexagon_of_chamberSamples K
  exact chamberSamples_of_reversed_transverse_chords (K.analytic.contDiff (n:=1))
    horder hspan hv hw hb hbc hc meetC meetB distinctPlanes transC transB


private theorem scalar_local_inverse {h : ℝ → ℝ} {s q : ℝ}
    (hh : HasStrictDerivAt h q s) (nz : q ≠ 0) (zero : h s=0) :
    ∃ u : ℝ → ℝ, ContinuousAt u 0 ∧ u 0=s ∧
      ∀ᶠ t in 𝓝 (0:ℝ), h (u t)=t := by
  let hd := hh.hasStrictFDerivAt_equiv nz
  let H := hd.toOpenPartialHomeomorph h
  have value : H.symm 0=s := by
    have zeroH : H s=0 := zero
    simpa only [zeroH] using! H.left_inv hd.mem_toOpenPartialHomeomorph_source
  have cont : ContinuousAt H.symm 0 := by
    simpa only [zero] using! (hh.to_localInverse nz).continuousAt
  refine ⟨H.symm,cont,value,?_⟩
  simpa only [zero] using! hd.eventually_right_inverse

private theorem coordinate_derivative {γ : ℝ → Space} (smooth : ContDiff ℝ 1 γ)
    (s : ℝ) (i : Fin 3) : deriv (fun t => γ t i) s = deriv γ s i := by
  exact ((EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp_hasDerivAt s
    (smooth.differentiable (by norm_num) s).hasDerivAt).deriv

/-- A transverse original point can be followed in the planes `Z = q Y`
through the fixed return. The source parameter is continuous at `q = 0`.
This is a one-variable inverse function argument. -/
private theorem rotating_endpoint {γ : ℝ → Space} (smooth : ContDiff ℝ 1 γ)
    {s : ℝ} (zero : γ s 2 = 0) (ynz : γ s 1 ≠ 0) (trans : deriv γ s 2 ≠ 0) :
    ∃ u : ℝ → ℝ, ContinuousAt u 0 ∧ u 0=s ∧
      ∀ᶠ q in 𝓝 (0:ℝ), γ (u q) 2 = q * γ (u q) 1 ∧ γ (u q) 1 ≠ 0 ∧
        deriv γ (u q) 2 - q * deriv γ (u q) 1 ≠ 0 := by
  let y (t : ℝ) := γ t 1
  let z (t : ℝ) := γ t 2
  have sy : ContDiff ℝ 1 y := by
    simpa only [y,Function.comp_apply] using!
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 1).contDiff.comp smooth
  have sz : ContDiff ℝ 1 z := by
    simpa only [z,Function.comp_apply] using!
      (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).contDiff.comp smooth
  have dy := sy.contDiffAt.hasStrictDerivAt_deriv (x:=s) (by norm_num)
  have dz := sz.contDiffAt.hasStrictDerivAt_deriv (x:=s) (by norm_num)
  have der := dz.fun_div dy ynz
  have rz : z s / y s = 0 := by simp [z,zero]
  have rn : (deriv z s * y s - z s * deriv y s) / y s ^ 2 ≠ 0 := by
    have dz' : deriv z s ≠ 0 := by
      rw [show deriv z s=deriv γ s 2 from coordinate_derivative smooth s 2]
      exact trans
    simp only [show z s=0 from zero,zero_mul,sub_zero]
    exact div_ne_zero (mul_ne_zero dz' ynz) (pow_ne_zero 2 ynz)
  obtain ⟨u,cu,u0,eq⟩ := scalar_local_inverse der rn rz
  have ynear : ∀ᶠ q in 𝓝 (0:ℝ), γ (u q) 1 ≠ 0 := by
    have continuous : ContinuousAt (fun q => γ (u q) 1) 0 :=
      (sy.continuous.continuousAt (x:=s)).comp_of_eq cu u0
    exact continuous.eventually_ne (by simpa only [u0] using ynz)
  have dcont : Continuous (deriv γ) := smooth.continuous_deriv (by norm_num)
  have transverse_near : ∀ᶠ q in 𝓝 (0:ℝ),
      deriv γ (u q) 2 - q * deriv γ (u q) 1 ≠ 0 := by
    have continuous : ContinuousAt (fun q => deriv γ (u q) 2 - q * deriv γ (u q) 1) 0 := by
      fun_prop
    exact continuous.eventually_ne (by simpa [u0] using trans)
  refine ⟨u,cu,u0,?_⟩
  filter_upwards [eq,ynear,transverse_near] with q he hy hd
  exact ⟨(div_eq_iff hy).mp he,hy,hd⟩


private theorem independent_axis_xy {V : Space} (nz : V 2 ≠ 0) :
    LinearIndependent ℝ ![(!₂[1,0,0] : Space),(!₂[0,1,0] : Space),V] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have h (j : Fin 3) := congrArg (fun p : Space => p j) eq
  have hz := h 2
  have hy := h 1
  have hx := h 0
  simp [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply] at hz hy hx
  have k2 : k 2=0 := hz.resolve_right nz
  have k1 : k 1=0 := by simpa [k2] using hy
  have k0 : k 0=0 := by simpa [k2] using hx
  fin_cases i <;> assumption

private theorem independent_rotated_plane {V W : Space} {q : ℝ}
    (wy : W 1 ≠ 0) (wz : W 2=q*W 1) (trans : V 2-q*V 1 ≠ 0) :
    LinearIndependent ℝ ![(!₂[1,0,0] : Space),W,V] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have h (j : Fin 3) := congrArg (fun p : Space => p j) eq
  have hz := h 2
  have hy := h 1
  have hx := h 0
  simp [Fin.sum_univ_three,PiLp.add_apply,PiLp.smul_apply] at hz hy hx
  have elim : k 2 * (V 2-q*V 1)=0 := by
    rw [wz] at hz
    linear_combination hz-q*hy
  have k2 : k 2=0 := (mul_eq_zero.mp elim).resolve_right trans
  have k1 : k 1=0 := by
    rw [k2,zero_mul,add_zero] at hy
    exact (mul_eq_zero.mp hy).resolve_right wy
  have k0 : k 0=0 := by simpa [k2,k1] using hx
  fin_cases i <;> assumption

/-- Rotating the later chord resolves the coincident-plane case. The two
endpoints are obtained by inverting the scalar ratio `Z/Y` on the original
curve, so the rotation preserves original vertices and source order. -/
theorem chamberSamples_of_flat_reversed_chords
    {γ : ℝ → Space} (smooth : ContDiff ℝ 1 γ)
    {a cm cp bm bp dₛ b c v w : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hA : γ a = !₂[0,0,0]) (hD : γ dₛ = !₂[1,0,0])
    (hCm : γ cm = !₂[c,-v,0]) (hCp : γ cp = !₂[c,1-v,0])
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (meetB : edge (γ bm) (γ bp) w = !₂[b,0,0])
    (flatm : γ bm 2=0) (flatp : γ bp 2=0) (ym : γ bm 1 ≠ 0)
    (transC : deriv γ cp 2 ≠ 0) (transBm : deriv γ bm 2 ≠ 0)
    (transBp : deriv γ bp 2 ≠ 0) : HasChamberSamples γ := by
  have meetY := congrArg (fun p : Space => p 1) meetB
  change (1-w)*γ bm 1+w*γ bp 1=0 at meetY
  have yp : γ bp 1 ≠ 0 := by
    intro z
    rw [z,mul_zero,add_zero] at meetY
    exact ym ((mul_eq_zero.mp meetY).resolve_left (sub_pos.mpr hw.2).ne')
  have gap0 : γ bp 1-γ bm 1 ≠ 0 := by
    intro z
    have eq := sub_eq_zero.mp z
    rw [eq] at meetY
    have : γ bm 1=0 := by nlinarith only [meetY]
    exact ym this
  obtain ⟨u,cu,u0,gu⟩ := rotating_endpoint smooth flatm ym transBm
  obtain ⟨r,cr,r0,gr⟩ := rotating_endpoint smooth flatp yp transBp
  have ck : Continuous γ := smooth.continuous
  let gap (q : ℝ) := γ (r q) 1-γ (u q) 1
  let weight (q : ℝ) := -γ (u q) 1 / gap q
  let point (q : ℝ) := edge (γ (u q)) (γ (r q)) (weight q)
  let station (q : ℝ) := point q 0
  have cgap : ContinuousAt gap 0 := by dsimp [gap]; fun_prop
  have gapzero : gap 0 ≠ 0 := by simpa [gap,u0,r0] using gap0
  have cw : ContinuousAt weight 0 := by dsimp [weight]; fun_prop (disch := exact gapzero)
  have wzero : weight 0=w := by
    dsimp [weight,gap]
    rw [u0,r0]
    apply (div_eq_iff gap0).mpr
    linarith only [meetY]
  have cpoint : ContinuousAt point 0 := by dsimp [point,edge]; fun_prop
  have cs : ContinuousAt station 0 := by dsimp [station]; fun_prop
  have szero : station 0=b := by
    dsimp [station,point]
    rw [u0,r0,wzero,meetB]
    rfl
  have nearby : ∀ᶠ q in 𝓝 (0:ℝ),
      gap q ≠ 0 ∧ weight q ∈ Ioo (0:ℝ) 1 ∧ station q ∈ Ioo (0:ℝ) c ∧
      cp < u q ∧ u q < r q ∧ r q < dₛ := by
    have hweight := cw.eventually (isOpen_Ioo.mem_nhds (wzero.symm ▸ hw))
    have s0 : station 0 ∈ Ioo (0:ℝ) c := by rw [szero]; exact ⟨hb,hbc⟩
    have hstation := cs.eventually (isOpen_Ioo.mem_nhds s0)
    have hl := cu.eventually_const_lt (by simpa only [u0] using horder.2.2.1)
    have hm := cu.eventually_lt cr (by simpa only [u0,r0] using horder.2.2.2.1)
    have hr := cr.eventually_lt_const (by simpa only [r0] using horder.2.2.2.2)
    exact (cgap.eventually_ne gapzero).and (hweight.and (hstation.and (hl.and (hm.and hr))))
  have punct : ∀ᶠ q in 𝓝[≠] (0:ℝ), q ≠ 0 := self_mem_nhdsWithin
  obtain ⟨q,qn,hu,hp,hn⟩ :=
    (punct.and ((gu.and (gr.and nearby)).filter_mono nhdsWithin_le_nhds)).exists
  have py : point q 1=0 := by
    change (1-weight q)*γ (u q) 1+weight q*γ (r q) 1=0
    dsimp [weight]
    field_simp [hn.1]
    dsimp [gap]
    ring
  have pz : point q 2=0 := by
    change (1-weight q)*γ (u q) 2+weight q*γ (r q) 2=0
    rw [hu.1,hp.1]
    have eq : (1-weight q)*γ (u q) 1+weight q*γ (r q) 1=0 := py
    nlinarith only [mul_eq_zero_of_left eq q]
  have hit : edge (γ (u q)) (γ (r q)) (weight q) = edge (γ a) (γ dₛ) (station q) := by
    rw [hA,hD]
    ext i
    fin_cases i
    · simp [edge,station,point,PiLp.add_apply,PiLp.smul_apply]
    · simpa [point,edge,PiLp.add_apply,PiLp.smul_apply] using py
    · simpa [point,edge,PiLp.add_apply,PiLp.smul_apply] using pz
  have ret : γ dₛ-γ a = !₂[1,0,0] := by rw [hD,hA]; ext i; fin_cases i <;> simp
  have early : γ cp-γ cm = !₂[0,1,0] := by
    rw [hCp,hCm]; ext i; fin_cases i <;> simp <;> ring
  have chordY : (γ (r q)-γ (u q)) 1 ≠ 0 := hn.1
  have chordZ : (γ (r q)-γ (u q)) 2=q*(γ (r q)-γ (u q)) 1 := by
    change γ (r q) 2-γ (u q) 2=q*(γ (r q) 1-γ (u q) 1)
    rw [hu.1,hp.1]
    ring
  have chordZn : (γ (r q)-γ (u q)) 2 ≠ 0 := by
    rw [chordZ]
    exact mul_ne_zero qn chordY
  apply chamberSamples_of_reversed_transverse_chords smooth
    ⟨horder.1,horder.2.1,hn.2.2.2.1,hn.2.2.2.2.1,hn.2.2.2.2.2⟩ hspan
    hv hn.2.1 hn.2.2.1.1 hn.2.2.1.2 hc
  · rw [hCm,hCp,hA,hD]
    ext i
    fin_cases i <;> simp [edge,PiLp.add_apply,PiLp.smul_apply] <;> ring
  · exact hit
  · rw [ret,early]
    exact independent_axis_xy chordZn
  · rw [ret,early]
    exact independent_axis_xy transC
  · rw [ret]
    exact independent_rotated_plane chordY chordZ hu.2.2


private theorem independent_from_frame (L : Fin 3 → Space →L[ℝ] ℝ) {X U W : Space}
    (xco : ∀ i : Fin 3, L i X = if (0:Fin 3)=i then 1 else 0)
    (uco : ∀ i : Fin 3, L i U = if (1:Fin 3)=i then 1 else 0)
    (nz : L 2 W ≠ 0) : LinearIndependent ℝ ![X,U,W] := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  have h (j : Fin 3) : k 0*L j X+k 1*L j U+k 2*L j W=0 := by
    simpa [Fin.sum_univ_three] using! congrArg (L j) eq
  have hz : k 2*L 2 W=0 := by simpa [xco,uco] using h 2
  have hy : k 1+k 2*L 1 W=0 := by simpa [xco,uco] using h 1
  have hx : k 0+k 2*L 0 W=0 := by simpa [xco,uco] using h 0
  have k2 : k 2=0 := (mul_eq_zero.mp hz).resolve_right nz
  have k1 : k 1=0 := by simpa [k2] using hy
  have k0 : k 0=0 := by simpa [k2] using hx
  fin_cases i <;> assumption

private theorem spatialFrame_edge (L : Fin 3 → Space →L[ℝ] ℝ) (O A B : Space) (t : ℝ) :
    edge (inSpatialFrame L O A) (inSpatialFrame L O B) t =
      inSpatialFrame L O (edge A B t) := by
  ext i
  fin_cases i <;> simp [inSpatialFrame,edge,PiLp.add_apply,PiLp.smul_apply] <;> ring

/-- Full two-reversed-chords sampling statement, including coincident chord
planes. All endpoint perturbations are made on the original curve. -/
theorem chamberSamples_of_two_reversed_chords
    {γ : ℝ → Space} (smooth : ContDiff ℝ 1 γ) {a cm cp bm bp dₛ b c v w : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (meetC : edge (γ cm) (γ cp) v = edge (γ a) (γ dₛ) c)
    (meetB : edge (γ bm) (γ bp) w = edge (γ a) (γ dₛ) b)
    (transC : LinearIndependent ℝ ![γ dₛ-γ a,γ cp-γ cm,deriv γ cp])
    (transBm : LinearIndependent ℝ ![γ dₛ-γ a,γ bp-γ bm,deriv γ bm])
    (transBp : LinearIndependent ℝ ![γ dₛ-γ a,γ bp-γ bm,deriv γ bp]) :
    HasChamberSamples γ := by
  classical
  let X := γ dₛ-γ a
  let U := γ cp-γ cm
  let W := γ bp-γ bm
  let V := deriv γ cp
  obtain ⟨L,co,rep⟩ := linear_frame transC
  have xco (i : Fin 3) : L i X = if (0:Fin 3)=i then 1 else 0 := co i 0
  have uco (i : Fin 3) : L i U = if (1:Fin 3)=i then 1 else 0 := co i 1
  have vco (i : Fin 3) : L i V = if (2:Fin 3)=i then 1 else 0 := co i 2
  by_cases flat : L 2 W = 0
  swap
  · exact chamberSamples_of_reversed_transverse_chords smooth horder hspan hv hw hb hbc hc
      meetC meetB (independent_from_frame L xco uco flat) transC transBm
  have wy : L 1 W ≠ 0 := by
    intro z
    have repr := rep W
    rw [z,flat,zero_smul,zero_smul,add_zero,add_zero] at repr
    have eq : L 0 W • X + (-1:ℝ) • W + (0:ℝ) • deriv γ bm=0 := by
      rw [repr]; module
    have kill := Fintype.linearIndependent_iff.mp transBm ![L 0 W,-1,0]
      (by simpa [Fin.sum_univ_three,X,W] using! eq) 1
    norm_num at kill
  have transverse_any (T : Space) (ind : LinearIndependent ℝ ![X,W,T]) : L 2 T ≠ 0 := by
    intro z
    have rt := rep T
    have rw' := rep W
    rw [z,zero_smul,add_zero] at rt
    rw [flat,zero_smul,add_zero] at rw'
    change L 0 T • X+L 1 T • U=T at rt
    change L 0 W • X+L 1 W • U=W at rw'
    have eq : (L 1 W*L 0 T-L 1 T*L 0 W) • X + L 1 T • W + (-L 1 W) • T = 0 := by
      calc
        _ = (L 1 W*L 0 T-L 1 T*L 0 W) • X +
          L 1 T • (L 0 W • X+L 1 W • U) + (-L 1 W) • (L 0 T • X+L 1 T • U) := by rw [rt,rw']
        _ = 0 := by module
    have kill := Fintype.linearIndependent_iff.mp ind
      ![L 1 W*L 0 T-L 1 T*L 0 W,L 1 T,-L 1 W]
      (by simpa [Fin.sum_univ_three] using! eq) 2
    exact wy (neg_eq_zero.mp kill)
  let f (s : ℝ) := inSpatialFrame L (γ a) (γ s)
  have coord (s : ℝ) (i : Fin 3) : f s i = L i (γ s-γ a) := by fin_cases i <;> rfl
  have sf : ContDiff ℝ 1 f := by
    apply contDiff_euclidean.mpr
    intro i
    have same : (fun s => f s i) = (fun s => L i (γ s-γ a)) := funext (fun s => coord s i)
    rw [same]
    exact (L i).contDiff.comp (smooth.sub contDiff_const)
  have derivative (s : ℝ) (i : Fin 3) : deriv f s i = L i (deriv γ s) := by
    rw [←coordinate_derivative sf]
    have same : (fun z => f z i) = (fun z => L i (γ z-γ a)) := funext (fun z => coord z i)
    rw [same]
    exact ((L i).hasFDerivAt.comp_hasDerivAt s
      ((smooth.differentiable (by norm_num) s).hasDerivAt.sub_const (γ a))).deriv
  have cv := endpoint_from_crossing meetC
  have bw := endpoint_from_crossing meetB
  have fa : f a = !₂[0,0,0] := by
    ext i; rw [coord]; simp; fin_cases i <;> rfl
  have fd : f dₛ = !₂[1,0,0] := by
    ext i; rw [coord]; change L i X = _; rw [xco]; fin_cases i <;> rfl
  have fcm : f cm = !₂[c,-v,0] := by
    ext i
    rw [coord,cv.1,map_add,map_smul,map_smul]
    change c * L i X + (-v) * L i U = _
    rw [xco,uco]
    fin_cases i <;> simp
  have fcp : f cp = !₂[c,1-v,0] := by
    ext i
    rw [coord,cv.2,map_add,map_smul,map_smul]
    change c * L i X + (1-v) * L i U = _
    rw [xco,uco]
    fin_cases i <;> simp
  have fbmz : f bm 2=0 := by
    rw [coord,bw.1,map_add,map_smul,map_smul]
    change b*L 2 X+(-w)*L 2 W=0
    simp [xco,flat]
  have fbpz : f bp 2=0 := by
    rw [coord,bw.2,map_add,map_smul,map_smul]
    change b*L 2 X+(1-w)*L 2 W=0
    simp [xco,flat]
  have fbmy : f bm 1 ≠ 0 := by
    rw [coord,bw.1,map_add,map_smul,map_smul]
    change b*L 1 X+(-w)*L 1 W ≠ 0
    simpa [xco] using mul_ne_zero (neg_ne_zero.mpr hw.1.ne') wy
  have fbmeet : edge (f bm) (f bp) w = !₂[b,0,0] := by
    have eq : edge (f bm) (f bp) w = edge (f a) (f dₛ) b := by
      dsimp [f]
      rw [spatialFrame_edge,spatialFrame_edge,meetB]
    rw [fa,fd] at eq
    refine eq.trans ?_
    ext i
    fin_cases i <;> simp [edge,PiLp.add_apply,PiLp.smul_apply]
  have dc : deriv f cp 2 ≠ 0 := by
    rw [derivative]
    change L 2 V ≠ 0
    simpa [vco] using (one_ne_zero : (1:ℝ) ≠ 0)
  have dm : deriv f bm 2 ≠ 0 := by
    rw [derivative]
    exact transverse_any (deriv γ bm) transBm
  have dp : deriv f bp 2 ≠ 0 := by
    rw [derivative]
    exact transverse_any (deriv γ bp) transBp
  exact samples_of_frame L (γ a)
    (chamberSamples_of_flat_reversed_chords sf horder hspan fa fd fcm fcp hv hw hb hbc hc
      fbmeet fbmz fbpz fbmy dc dm dp)

/-- The complete two-reversed-chords lemma for the original analytic knot.
The conclusion includes an embedded six-vertex polygon ambient isotopic to one
of the two trefoils. The chord planes may coincide. -/
theorem hexagon_of_two_reversed_chords
    (K : AnalyticKnot) {a cm cp bm bp dₛ b c v w : ℝ}
    (horder : a < cm ∧ cm < cp ∧ cp < bm ∧ bm < bp ∧ bp < dₛ)
    (hspan : dₛ < a+1)
    (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (meetC : edge (K.curve cm) (K.curve cp) v = edge (K.curve a) (K.curve dₛ) c)
    (meetB : edge (K.curve bm) (K.curve bp) w = edge (K.curve a) (K.curve dₛ) b)
    (transC : LinearIndependent ℝ
      ![K.curve dₛ-K.curve a,K.curve cp-K.curve cm,deriv K.curve cp])
    (transBm : LinearIndependent ℝ
      ![K.curve dₛ-K.curve a,K.curve bp-K.curve bm,deriv K.curve bm])
    (transBp : LinearIndependent ℝ
      ![K.curve dₛ-K.curve a,K.curve bp-K.curve bm,deriv K.curve bp]) :
    HasTrefoilHexagon K := by
  apply hasHexagon_of_chamberSamples K
  exact chamberSamples_of_two_reversed_chords (K.analytic.contDiff (n:=1))
    horder hspan hv hw hb hbc hc meetC meetB transC transBm transBp

end
end Intrexagon.ReversedChords
