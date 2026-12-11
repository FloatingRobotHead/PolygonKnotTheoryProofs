module

public import KnotRemanence.UniformChordInterpolation
public import KnotRemanence.NumberedPolygons

@[expose] public section
namespace KnotRemanence
open Set Filter Topology
open scoped NNReal Topology
noncomputable section

def cyclicSamples {n : ℕ} [NeZero n] {E : Type*} (p : Fin n → E) (k : ℕ) : E :=
  p (Fin.ofNat n k)

theorem cyclicSamples_value {n : ℕ} [NeZero n] {E : Type*} (p : Fin n → E) (i : Fin n) :
    cyclicSamples p i.val = p i := by
  unfold cyclicSamples
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem cyclicSamples_next {n : ℕ} [NeZero n] {E : Type*} (p : Fin n → E) (i : Fin n) :
    cyclicSamples p (i.val+1) = p (finRotate n i) := by
  unfold cyclicSamples
  congr 1
  rw [finRotate_apply]
  apply Fin.ext
  simp [Fin.val_add, Fin.val_one, Nat.add_mod_mod]

theorem cyclicSamples_period_end {n : ℕ} [NeZero n] {E : Type*} (p : Fin n → E) :
    cyclicSamples p n = cyclicSamples p 0 := by
  unfold cyclicSamples
  congr 1
  apply Fin.ext
  simp

theorem gridPolyline_fundamental_range {n : ℕ} (hn : 3 ≤ n) {L h : ℝ}
    [Fact (0 < L)] (hh : 0 < h) (hlen : (n:ℝ)*h = L)
    (p : Fin n → Point3) [NeZero n] :
    range (closedSource L 0 (gridPolyline (cyclicSamples p) h)) = (numberedPolygon hn p).trace := by
  let g := gridPolyline (cyclicSamples p) h
  have h0 : g 0 = cyclicSamples p 0 := by
    simpa using gridPolyline_at_mesh (cyclicSamples p) hh 0
  have hL : g L = cyclicSamples p n := by
    rw [← hlen]
    exact gridPolyline_at_mesh _ hh n
  rw [closedSource_range,zero_add]
  change g '' Ico 0 L = _
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hh0 : 0 ≤ t/h := div_nonneg ht.1 hh.le
    let k := ⌊t/h⌋₊
    have hk : k < n := by
      apply (Nat.floor_lt hh0).mpr
      exact (div_lt_iff₀ hh).mpr (hlen ▸ ht.2)
    let i : Fin n := ⟨k,hk⟩
    have htk := (Nat.floor_eq_iff hh0).mp (show ⌊t/h⌋₊ = k from rfl)
    have hcell : t ∈ Icc ((k:ℝ)*h) ((k+1:ℕ)*h) := ⟨(le_div_iff₀ hh).mp htk.1,by
      push_cast
      exact ((div_lt_iff₀ hh).mp htk.2).le⟩
    let s := (t-(k:ℝ)*h)/h
    have hs : s ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hcell.1) hh.le, by
      apply (div_le_iff₀ hh).mpr
      rw [one_mul]
      have he := hcell.2
      push_cast at he
      linarith⟩
    refine ⟨i,?_⟩
    change g t ∈ segment ℝ (p i) (p (finRotate n i))
    rw [show g t = gridPolyline (cyclicSamples p) h t from rfl,gridPolyline_on_cell _ hh k hcell]
    change AffineMap.lineMap (cyclicSamples p i.val) (cyclicSamples p (i.val+1)) s ∈ _
    rw [cyclicSamples_value,cyclicSamples_next]
    exact lineMap_mem_segment ℝ _ _ hs
  · rintro ⟨i,hi⟩
    change z ∈ segment ℝ (p i) (p (finRotate n i)) at hi
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨s,hs,rfl⟩ := hi
    let t := (i.val:ℝ)*h+s*h
    have hcell : t ∈ Icc ((i.val:ℝ)*h) ((i.val+1:ℕ)*h) := by
      refine ⟨?_,?_⟩
      · exact le_add_of_nonneg_right (mul_nonneg hs.1 hh.le)
      · have hm := mul_le_mul_of_nonneg_right hs.2 hh.le
        dsimp [t]; push_cast; linarith
    have ht0 : 0 ≤ t := (mul_nonneg (Nat.cast_nonneg _) hh.le).trans hcell.1
    have htL : t ≤ L := hcell.2.trans (by
      rw [← hlen]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hh.le)
    have heval : g t = AffineMap.lineMap (p i) (p (finRotate n i)) s := by
      change gridPolyline (cyclicSamples p) h t = _
      rw [gridPolyline_on_cell _ hh i.val hcell,cyclicSamples_value,cyclicSamples_next]
      congr 1
      show (t-(i.val:ℝ)*h)/h = s
      dsimp [t]
      rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hh.ne']
    rcases lt_or_eq_of_le htL with h | h
    · exact ⟨t,⟨ht0,h⟩,heval⟩
    · refine ⟨0,⟨le_rfl,(Fact.out : 0 < L)⟩,?_⟩
      rw [h] at heval
      rw [h0,← cyclicSamples_period_end p,← hL]
      exact heval

/-- An arbitrarily fine subdivision with a sufficiently small vertex
perturbation is ambient isotopic to the original periodic embedding. -/
theorem fine_grid_ambient_approximation (L : ℝ) [Fact (0 < L)]
    (γ v : ℝ → Point3) (hper : Function.Periodic γ L) (hi : InjOn γ (Ico 0 L))
    (hd : ∀ t, HasDerivAt γ (v t) t) (hv : Continuous v) (hreg : ∀ t, v t ≠ 0) :
    ∃ (n : ℕ) (h ε : ℝ), 4 ≤ n ∧ 0 < h ∧ 0 < ε ∧ (n:ℝ)*h = L ∧
      ∀ q : ℕ → Point3, q n = q 0 → (∀ k ≤ n, ‖q k-γ ((k:ℝ)*h)‖ ≤ ε) →
        AmbientRelated (closedSource L 0 γ) (closedSource L 0 (gridPolyline q h)) := by
  have hL : 0 < L := Fact.out
  obtain ⟨c,hc,hγ⟩ := periodic_chord_lower_bound hL γ v hper hi hd hv hreg
  let η := c/16
  obtain ⟨δ,hδ,_,hδv⟩ := exists_uniform_chord_velocity hL v hv (show 0 < η by dsimp [η]; linarith)
  obtain ⟨n,hn⟩ := exists_nat_gt (L/δ+4)
  have hn4 : 4 ≤ n := by
    have h := div_pos hL hδ
    by_contra! he
    have hr : (n:ℝ) < 4 := by exact_mod_cast he
    linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let h := L/n
  have hh : 0 < h := div_pos hL hn0
  have hlen : (n:ℝ)*h = L := by dsimp [h]; field_simp
  have hhδ : h < δ := by
    apply (div_lt_iff₀ hn0).mpr
    have hx := (div_lt_iff₀ hδ).mp (show L/δ < (n:ℝ) by linarith)
    simpa [mul_comm] using hx
  let ε := c*h/16
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨n,h,ε,hn4,hh,hε,hlen,?_⟩
  intro q hq hclose
  let g := gridPolyline q h
  let p := uniformChord γ h
  let dev := g-γ
  have hpmesh : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ‖(p t-γ t)-(p s-γ s)‖ ≤ 2*η*|t-s| := by
    rw [← hlen]
    apply grid_norm_sub_bound _ h hh n (2*η)
    intro k hk s hs t ht
    apply uniformChord_error_on_cell γ v hd h η hh k _ s t hs ht
    intro z hz
    let a := (k:ℝ)*h
    have ha : a ∈ Icc (-L) (2*L) := by
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hh.le
      have haL : a ≤ L := by
        rw [← hlen]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hh.le
      exact ⟨by linarith,by linarith⟩
    have hzL : z ≤ L := hz.2.trans (by
      rw [← hlen]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le)
    have hz' : z ∈ Icc (-L) (2*L) := ⟨ha.1.trans hz.1,by linarith⟩
    have hzδ : |z-a| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
      have he : z-a ≤ h := by dsimp [a]; have hr := hz.2; push_cast at hr; linarith
      exact he.trans_lt hhδ
    exact hδv z hz' a ha hzδ
  have hqmesh : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
      ‖(g t-p t)-(g s-p s)‖ ≤ (2*ε/h)*|t-s| := by
    rw [← hlen]
    exact gridPolyline_sub_bound q (fun k => γ ((k:ℝ)*h)) hh n ε hclose
  have heps : 2*η+2*ε/h = c/4 := by dsimp [η,ε]; field_simp; ring
  have hdev : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, ‖dev t-dev s‖ ≤ (c/4)*|t-s| := by
    intro s hs t ht
    have he : dev t-dev s = ((g t-p t)-(g s-p s))+((p t-γ t)-(p s-γ s)) := by
      change (g t-γ t)-(g s-γ s) = _; abel
    rw [he,← heps]
    exact (norm_add_le _ _).trans (by linarith [hpmesh s hs t ht,hqmesh s hs t ht])
  have hdev0 : dev 0 = dev L := by
    change g 0-γ 0 = g L-γ L
    have hg0 : g 0 = q 0 := by simpa using gridPolyline_at_mesh q hh 0
    have hgL : g L = q n := by rw [← hlen]; exact gridPolyline_at_mesh q hh n
    have hp0 : γ L = γ 0 := by simpa using hper 0
    rw [hg0,hgL,hp0,hq]
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  apply ambientRelated_of_relative_displacement _ _
    (closedSource_injective L 0 γ (by simpa using hi)) (k := k) (by change (1/2 : ℝ) < 1; norm_num)
  intro x y
  let s := (AddCircle.equivIco L 0 x : ℝ)
  let t := (AddCircle.equivIco L 0 y : ℝ)
  have hs : s ∈ Icc 0 L := by
    have he := (AddCircle.equivIco L 0 x).property
    exact ⟨he.1,by simpa using he.2.le⟩
  have ht : t ∈ Icc 0 L := by
    have he := (AddCircle.equivIco L 0 y).property
    exact ⟨he.1,by simpa using he.2.le⟩
  change ‖dev s-dev t‖ ≤ (1/2:ℝ)*‖γ s-γ t‖
  exact (periodic_error_bound dev hdev0 hdev (by linarith) s hs t ht).trans (by
    have he := hγ s hs t ht
    linarith [norm_nonneg (γ s-γ t)])

/-- A nonplanar analytic regular knot has a generic, cyclically ordered
inscribed polygon in its ambient knot class. -/
theorem exists_generic_inscribed_approximation (L : ℝ) [Fact (0 < L)]
    (γ v : ℝ → Point3) (hγ : ∀ i t, AnalyticAt ℝ (fun s => γ s i) t)
    (hplane : ¬ Coplanar ℝ (range γ)) (hper : Function.Periodic γ L)
    (hi : InjOn γ (Ico 0 L)) (hd : ∀ t, HasDerivAt γ (v t) t) (hv : Continuous v)
    (hreg : ∀ t, v t ≠ 0) :
    ∃ (n : ℕ) (hn : 4 ≤ n) (u : Fin n → ℝ), u ∈ orderedParameterChamber n 0 L ∧
      u ∉ coplanarityWalls γ n ∧ TraceAmbientRelated (γ '' Ico 0 L)
        (numberedPolygon (by omega) (fun i => γ (u i))).trace := by
  have hL : 0 < L := Fact.out
  obtain ⟨n,h,ε,hn,hh,hε,hlen,happrox⟩ :=
    fine_grid_ambient_approximation L γ v hper hi hd hv hreg
  letI : NeZero n := ⟨by omega⟩
  let mesh (i : Fin n) := (i.val:ℝ)*h
  let O := orderedParameterChamber n 0 L ∩
    {u | ∀ i : Fin n, ‖γ (u i)-γ (mesh i)‖ < ε}
  have hcon : Continuous γ := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hopen : IsOpen O := by
    apply (orderedParameterChamber_open n 0 L).inter
    change IsOpen {u : Fin n → ℝ | ∀ i, ‖γ (u i)-γ (mesh i)‖ < ε}
    have he : {u : Fin n → ℝ | ∀ i, ‖γ (u i)-γ (mesh i)‖ < ε} =
        ⋂ i : Fin n, {u : Fin n → ℝ | ‖γ (u i)-γ (mesh i)‖ < ε} := by ext u; simp
    rw [he]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt
      (((hcon.comp (continuous_apply i)).sub continuous_const).norm) continuous_const)
  have hO : O.Nonempty := by
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : Fin n, ‖γ (mesh i+t)-γ (mesh i)‖ < ε := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun t : ℝ => ‖γ (mesh i+t)-γ (mesh i)‖) :=
        ((hcon.comp (continuous_const.add continuous_id)).sub continuous_const).norm
      exact hc.continuousAt (x := 0) (Iio_mem_nhds (by simpa using hε))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnear
    let t := min δ h/2
    have ht : 0 < t := by dsimp [t]; positivity
    have htd : t < δ := (half_lt_self (lt_min hδ hh)).trans_le (min_le_left _ _)
    have hth : t < h := (half_lt_self (lt_min hδ hh)).trans_le (min_le_right _ _)
    refine ⟨fun i => mesh i+t,⟨?_,?_⟩,hball (by simpa [Real.dist_eq,abs_of_pos ht] using htd)⟩
    · intro i j hij
      have hlt : (i.val:ℝ) < (j.val:ℝ) := by
        have h : i.val < j.val := hij
        exact_mod_cast h
      dsimp [mesh]
      linarith [mul_lt_mul_of_pos_right hlt hh]
    · intro i
      have h₀ : 0 ≤ mesh i := mul_nonneg (Nat.cast_nonneg _) hh.le
      have hiN : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
      have he := mul_le_mul_of_nonneg_right hiN hh.le
      exact ⟨by linarith,by dsimp [mesh]; linarith [hlen]⟩
  have hdense := (nonplanar_coplanarityWalls_closed_dense_compl γ hγ hplane n).2
  obtain ⟨u,hu,hw⟩ := hdense.inter_open_nonempty O hopen hO
  have he : ∀ k ≤ n, ‖cyclicSamples (fun i => γ (u i)) k-γ ((k:ℝ)*h)‖ ≤ ε := by
    intro k hk
    rcases lt_or_eq_of_le hk with hlt | he'
    · let i : Fin n := ⟨k,hlt⟩
      change ‖cyclicSamples (fun i => γ (u i)) i.val-γ (mesh i)‖ ≤ ε
      rw [cyclicSamples_value]
      exact (hu.2 i).le
    · subst k
      rw [hlen,cyclicSamples_period_end]
      have hn0 : γ L = γ 0 := by simpa using hper 0
      rw [hn0]
      have he := (hu.2 (0 : Fin n)).le
      simpa [cyclicSamples,mesh] using he
  have H := (happrox (cyclicSamples (fun i => γ (u i))) (cyclicSamples_period_end _) he).trace
  rw [closedSource_range,zero_add,gridPolyline_fundamental_range (by omega) hh hlen] at H
  exact ⟨n,hn,u,hu.1,hw,H⟩

end
end KnotRemanence
