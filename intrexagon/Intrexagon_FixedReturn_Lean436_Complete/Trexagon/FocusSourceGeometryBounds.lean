import TrexagonCompat
import FocusSourceGeometry
import GoodPlaneExtraction

namespace Trefoil.MovingFocus
open Set Filter Metric
open scoped Topology

noncomputable section

noncomputable def sourceTransverse (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) : C(ℝ,ℂ) :=
  ⟨fun s => (sourceAffineCoordinates K focus nz R rn (K.curve (focus+s))).2,
    continuous_snd.comp
      ((sourceAffineCoordinates K focus nz R rn).toHomeomorphOfFiniteDimensional.continuous.comp
        ((K.analytic.contDiff (n:=1)).continuous.comp (by fun_prop)))⟩

@[simp] theorem sourceTransverse_zero (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    sourceTransverse K focus nz R rn 0=0 := by
  simp [sourceTransverse]

theorem source_tails_inside_disk (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    ∃ r > (0:ℝ), ∀ s : ℝ, |s|<r → ∀ x∈Icc (1:ℝ) 2,
      ‖sourceTransverse K focus nz R rn (x*s)‖<1 := by
  let p := sourceTransverse K focus nz R rn
  have near : ∀ᶠ s in 𝓝 (0:ℝ), ‖p s‖<1 :=
    p.continuous.continuousAt.norm.tendsto.eventually_lt_const
      (by simp [p])
  obtain ⟨ε,ep,win⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨ε/3,by positivity,?_⟩
  intro s hs x hx
  apply win
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by linarith [hx.1] : 0≤x)]
  have mult := mul_le_mul_of_nonneg_right hx.2 (abs_nonneg s)
  linarith

noncomputable def sourceReturnedTransverse (K : AnalyticKnot) (focus outer s κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) : C(Time,ℂ) :=
  ⟨fun u => (sourceAffineCoordinates K focus nz R rn (sourceReturnedArc K focus outer s κ u)).2,
    continuous_snd.comp
      ((sourceAffineCoordinates K focus nz R rn).toHomeomorphOfFiniteDimensional.continuous.comp
        (sourceReturnedArc K focus outer s κ).continuous)⟩

private theorem edge_from_entry (A B : Space) (κ x : ℝ) :
    edge A B (κ+(1-κ)*x)=edge (edge A B κ) B x := by
  unfold edge
  module

private theorem segment_open_disk {a b : ℂ} (ha : ‖a‖≤1) (hb : ‖b‖<1)
    {t : ℝ} (ht : t∈Ioc (0:ℝ) 1) : ‖(1-t) • a+t • b‖<1 := by
  calc
    ‖(1-t) • a+t • b‖ ≤ ‖(1-t) • a‖+‖t • b‖ := norm_add_le ..
    _ = (1-t)*‖a‖+t*‖b‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_pos ht.1]
    _ ≤ (1-t)+t*‖b‖ := add_le_add_left
      (mul_le_of_le_one_right (sub_nonneg.mpr ht.2) ha) _
    _ < 1 := by nlinarith [mul_lt_mul_of_pos_left hb ht.1]

theorem source_returned_transverse_bounds (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    ∃ r > (0:ℝ), ∀ outer s κ : ℝ, |s|<r →
      ‖(sourceAffineCoordinates K focus nz R rn
        (edge (K.curve outer) (K.curve (focus+s)) κ)).2‖≤1 →
      (∀ u, ‖sourceReturnedTransverse K focus outer s κ nz R rn u‖≤1) ∧
      (∀ u : Time, u≠0 → ‖sourceReturnedTransverse K focus outer s κ nz R rn u‖<1) := by
  obtain ⟨r,rp,tail⟩ := source_tails_inside_disk K focus nz R rn
  refine ⟨r,rp,?_⟩
  intro outer s κ hs entry
  have cut := tail s hs 1 (by norm_num)
  simp only [one_mul] at cut
  have interior (u : Time) (u0 : u≠0) :
      ‖sourceReturnedTransverse K focus outer s κ nz R rn u‖<1 := by
    have up : 0<(u:ℝ) := lt_of_le_of_ne u.property.1
      (fun eq => u0 (Subtype.ext eq.symm))
    by_cases hu : 2*(u:ℝ)≤1
    · change ‖(sourceAffineCoordinates K focus nz R rn
        (sourceReturnedPath K focus outer s κ (2*(u:ℝ)))).2‖<1
      rw [sourceReturnedPath_connector K focus outer s κ hu,edge_from_entry,
        sourceAffineCoordinates_edge]
      exact segment_open_disk entry cut ⟨by positivity,hu⟩
    · have bounds : 2*(u:ℝ)∈Icc (1:ℝ) 2 :=
        ⟨(le_of_not_ge hu),by linarith [u.property.2]⟩
      change ‖(sourceAffineCoordinates K focus nz R rn
        (sourceReturnedPath K focus outer s κ (2*(u:ℝ)))).2‖<1
      rw [sourceReturnedPath_tail K focus outer s κ bounds.1]
      exact tail s hs (2*(u:ℝ)) bounds
  refine ⟨?_,interior⟩
  intro u
  by_cases h : u=0
  · subst u
    simpa only [sourceReturnedTransverse,ContinuousMap.coe_mk,sourceReturnedArc_zero] using! entry
  · exact (interior u h).le

theorem source_returned_in_chart (K : AnalyticKnot) (focus outer κ : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0)
    {s : ℝ} (sn : s≠0) (u : Time) :
    sourceHeightChart K focus nz R rn
      (returnedHeight (sourceCoordinate K focus nz 2) s
        (sourceObservation K focus nz 2 (K.curve outer-K.curve focus)) κ (2*(u:ℝ))/s,
       sourceReturnedTransverse K focus outer s κ nz R rn u) =
      sourceReturnedArc K focus outer s κ u := by
  have eq := sourceReturnedArc_height K focus outer κ (sourceObservation K focus nz 2) sn u
  have coords : sourceAffineCoordinates K focus nz R rn (sourceReturnedArc K focus outer s κ u)=
      (returnedHeight (sourceCoordinate K focus nz 2) s
        (sourceObservation K focus nz 2 (K.curve outer-K.curve focus)) κ (2*(u:ℝ))/s,
       sourceReturnedTransverse K focus outer s κ nz R rn u) := by
    apply Prod.ext
    · exact eq
    · rfl
  rw [←coords]
  exact (sourceAffineCoordinates K focus nz R rn).symm_apply_apply _

theorem source_frame_compact_clearance (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {S : Set Space}
    (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ ε > (0:ℝ), ∀ x∈S,
      ε≤|(sourceAffineCoordinates K focus nz 1 one_ne_zero x).1| ∨
        ε≤‖(sourceAffineCoordinates K focus nz 1 one_ne_zero x).2‖ := by
  let C := (sourceAffineCoordinates K focus nz 1 one_ne_zero).toHomeomorphOfFiniteDimensional
  rcases S.eq_empty_or_nonempty with rfl|ne
  · exact ⟨1,zero_lt_one,by simp⟩
  obtain ⟨m,hm,least⟩ := compact.exists_isMinOn ne C.continuous.norm.continuousOn
  have cn : C m≠0 := by
    intro zero
    have eq : C m=C (K.curve focus) := by simpa [C] using! zero
    exact miss (C.injective eq ▸ hm)
  refine ⟨‖C m‖,norm_pos_iff.mpr cn,?_⟩
  intro x hx
  have lower := least hx
  simpa only [Prod.norm_def,Real.norm_eq_abs,le_max_iff] using! lower

theorem source_remote_parameters_clearance (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {U : Set ℝ}
    (compact : IsCompact U) (localTurn : U⊆Ioo (focus-1) (focus+1))
    (avoid : focus∉U) :
    ∃ ε > (0:ℝ), ∀ t∈U,
      ε≤|(sourceAffineCoordinates K focus nz 1 one_ne_zero (K.curve t)).1| ∨
        ε≤‖(sourceAffineCoordinates K focus nz 1 one_ne_zero (K.curve t)).2‖ := by
  have cont : Continuous K.curve := (K.analytic.contDiff (n:=1)).continuous
  have miss : K.curve focus∉K.curve '' U := by
    rintro ⟨t,ht,eq⟩
    have tn : t≠focus := fun h => avoid (h ▸ ht)
    rcases lt_or_gt_of_ne tn with lt|gt
    · exact (OneHole.Extraction.curve_distinct_short K lt (by linarith [(localTurn ht).1])) eq.symm
    · exact (OneHole.Extraction.curve_distinct_short K gt (localTurn ht).2) eq
  obtain ⟨ε,ep,clear⟩ := source_frame_compact_clearance K focus nz (compact.image cont) miss
  exact ⟨ε,ep,fun t ht => clear _ (mem_image_of_mem _ ht)⟩

theorem transverse_connector_entry {A B : ℂ} (outer : 2≤‖A‖) (inner : ‖B‖<1) :
    ∃ κ∈Ico (1/3:ℝ) 1,
      ‖(1-κ) • A+κ • B‖=1 ∧
      (∀ k∈Icc (0:ℝ) κ, 1≤‖(1-k) • A+k • B‖) ∧
      (∀ k∈Ioc κ 1, ‖(1-k) • A+k • B‖<1) := by
  classical
  let f (k : ℝ) := ‖(1-k) • A+k • B‖
  have cont : Continuous f := by dsimp [f]; fun_prop
  have f0 : f 0=‖A‖ := by simp [f]
  have f1 : f 1=‖B‖ := by simp [f]
  obtain ⟨κ,hκ,entry⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn
    (show 1∈Icc (f 1) (f 0) by rw [f0,f1]; exact ⟨inner.le,by linarith⟩)
  have kp : 0<κ := lt_of_le_of_ne hκ.1 (by
    intro eq
    rw [←eq,f0] at entry
    linarith)
  have k1 : κ<1 := lt_of_le_of_ne hκ.2 (by
    intro eq
    rw [eq,f1] at entry
    exact inner.ne entry)
  have lower : (1-κ)*‖A‖≤1+κ*‖B‖ := by
    have eq : (1-κ) • A=((1-κ) • A+κ • B)-κ • B := by abel
    have bound := norm_sub_le ((1-κ) • A+κ • B) (κ • B)
    rw [←eq,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hκ.2),abs_of_pos kp] at bound
    rw [show ‖(1-κ) • A+κ • B‖=1 from entry] at bound
    exact bound
  have cut : (1/3:ℝ)≤κ := by
    have a := mul_le_mul_of_nonneg_left outer (sub_nonneg.mpr hκ.2)
    have b := mul_le_mul_of_nonneg_left inner.le hκ.1
    linarith
  have inside (k : ℝ) (hk : k∈Ioc κ 1) : f k<1 := by
    let t := (k-κ)/(1-κ)
    have den : 0<1-κ := sub_pos.mpr k1
    have tp : 0<t := div_pos (sub_pos.mpr hk.1) den
    have t1 : t≤1 := (div_le_one den).mpr (by linarith [hk.2])
    have affine : (1-k) • A+k • B=
        (1-t) • ((1-κ) • A+κ • B)+t • B := by
      have cancel : t*(1-κ)=k-κ := div_mul_cancel₀ _ den.ne'
      have c1 : (1-t)*(1-κ)=1-k := by nlinarith
      have c2 : (1-t)*κ+t=k := by nlinarith
      rw [smul_add,smul_smul,smul_smul,add_assoc,←add_smul,c1,c2]
    change ‖(1-k) • A+k • B‖<1
    rw [affine]
    exact segment_open_disk entry.le inner ⟨tp,t1⟩
  refine ⟨κ,⟨cut,k1⟩,entry,?_,inside⟩
  intro k hk
  by_cases same : k=κ
  · simpa [same,f] using! entry.ge
  have before : k<κ := lt_of_le_of_ne hk.2 same
  by_contra bad
  have small : f k<1 := lt_of_not_ge bad
  let t := (κ-k)/(1-k)
  have den : 0<1-k := sub_pos.mpr (before.trans k1)
  have tp : 0<t := div_pos (sub_pos.mpr before) den
  have t1 : t≤1 := (div_le_one den).mpr (by linarith)
  have affine : (1-κ) • A+κ • B=
      (1-t) • ((1-k) • A+k • B)+t • B := by
    have cancel : t*(1-k)=κ-k := div_mul_cancel₀ _ den.ne'
    have c1 : (1-t)*(1-k)=1-κ := by nlinarith
    have c2 : (1-t)*k+t=κ := by nlinarith
    rw [smul_add,smul_smul,smul_smul,add_assoc,←add_smul,c1,c2]
  have contradict : f κ<1 := by
    change ‖(1-κ) • A+κ • B‖<1
    rw [affine]
    exact segment_open_disk small.le inner ⟨tp,t1⟩
  rw [entry] at contradict
  exact (lt_irrefl (1:ℝ)) contradict

theorem source_returned_disk_geometry (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) :
    ∃ r > (0:ℝ), ∀ outer s : ℝ, |s|<r →
      2≤‖(sourceAffineCoordinates K focus nz R rn (K.curve outer)).2‖ →
      ∃ κ∈Ico (1/3:ℝ) 1,
        ‖(sourceAffineCoordinates K focus nz R rn
          (edge (K.curve outer) (K.curve (focus+s)) κ)).2‖=1 ∧
        (∀ k∈Icc (0:ℝ) κ,
          1≤‖(sourceAffineCoordinates K focus nz R rn
            (edge (K.curve outer) (K.curve (focus+s)) k)).2‖) ∧
        (∀ u, ‖sourceReturnedTransverse K focus outer s κ nz R rn u‖≤1) ∧
        (∀ u : Time, u≠0 → ‖sourceReturnedTransverse K focus outer s κ nz R rn u‖<1) := by
  obtain ⟨r₁,rp₁,tail⟩ := source_tails_inside_disk K focus nz R rn
  obtain ⟨r₂,rp₂,whole⟩ := source_returned_transverse_bounds K focus nz R rn
  refine ⟨min r₁ r₂,lt_min rp₁ rp₂,?_⟩
  intro outer s hs large
  have cut := tail s (hs.trans_le (min_le_left ..)) 1 (by norm_num)
  simp only [one_mul] at cut
  obtain ⟨κ,hκ,entry,beforeEntry,_⟩ := transverse_connector_entry large cut
  have coord (k : ℝ) :
      (sourceAffineCoordinates K focus nz R rn
        (edge (K.curve outer) (K.curve (focus+s)) k)).2 =
        (1-k) • (sourceAffineCoordinates K focus nz R rn (K.curve outer)).2+
          k • (sourceAffineCoordinates K focus nz R rn (K.curve (focus+s))).2 := by
    rw [sourceAffineCoordinates_edge]
    rfl
  have atEntry : ‖(sourceAffineCoordinates K focus nz R rn
      (edge (K.curve outer) (K.curve (focus+s)) κ)).2‖=1 := by
    rw [coord]
    exact entry
  obtain ⟨all,interior⟩ := whole outer s κ (hs.trans_le (min_le_right ..)) atEntry.le
  exact ⟨κ,hκ,atEntry,fun k hk => by rw [coord]; exact beforeEntry k hk,all,interior⟩

theorem source_transverse_scale (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) (x : Space) :
    (sourceAffineCoordinates K focus nz R rn x).2=
      R⁻¹ • (sourceAffineCoordinates K focus nz 1 one_ne_zero x).2 := by
  apply Complex.ext <;>
    simp [sourceAffineCoordinates_apply,Complex.smul_re,Complex.smul_im,div_eq_inv_mul] <;>
      (left; field_simp [rn])

theorem source_transverse_norm_scale (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {R : ℝ} (rp : 0<R) (x : Space) :
    ‖(sourceAffineCoordinates K focus nz R rp.ne' x).2‖=
      ‖(sourceAffineCoordinates K focus nz 1 one_ne_zero x).2‖/R := by
  rw [source_transverse_scale,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp]
  ring

theorem source_tangent_line_coordinates (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) (R : ℝ) (rn : R≠0) (t : ℝ) :
    sourceAffineCoordinates K focus nz R rn
      (K.curve focus+t • deriv K.curve focus)=(0,((t/R:ℝ):ℂ)) := by
  have basisZero : sourceJetBasis K focus nz 0=deriv K.curve focus :=
    congrFun (sourceJetBasis_vectors K focus nz) 0
  have observation (i : Fin 3) : sourceObservation K focus nz i (deriv K.curve focus)=
      if 0=i then 1 else 0 := by
    rw [←basisZero]
    exact sourceObservation_basis K focus nz i 0
  rw [sourceAffineCoordinates_apply]
  apply Prod.ext
  · simp [map_smul,observation]
  · apply Complex.ext <;> simp [map_smul,observation]

theorem source_tangent_transverse_norm (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {R : ℝ} (rp : 0<R) (t : ℝ) :
    ‖(sourceAffineCoordinates K focus nz R rp.ne'
      (K.curve focus+t • deriv K.curve focus)).2‖=|t|/R := by
  rw [source_tangent_line_coordinates]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos rp]

theorem source_common_cylinder (K : AnalyticKnot) (focus : ℝ)
    (nz : torsionNumerator K focus≠0) {a b ca cb : ℝ}
    (left : K.curve a=K.curve focus+ca • deriv K.curve focus)
    (right : K.curve b=K.curve focus+cb • deriv K.curve focus)
    (na : ca≠0) (nb : cb≠0) {S : Set Space}
    (compact : IsCompact S) (miss : K.curve focus∉S) :
    ∃ R > (0:ℝ), ∃ H > (0:ℝ),
      (∀ rn : R≠0,
        4≤‖(sourceAffineCoordinates K focus nz R rn (K.curve a)).2‖ ∧
        4≤‖(sourceAffineCoordinates K focus nz R rn (K.curve b)).2‖ ∧
        (∀ x∈S, H≤|(sourceAffineCoordinates K focus nz R rn x).1| ∨
          1≤‖(sourceAffineCoordinates K focus nz R rn x).2‖) ∧
        ∀ᶠ d in 𝓝 b, 2≤‖(sourceAffineCoordinates K focus nz R rn (K.curve d)).2‖) := by
  obtain ⟨ε,ep,clear⟩ := source_frame_compact_clearance K focus nz compact miss
  let R := min ε (min (|ca|/4) (|cb|/4))
  have rp : 0<R := lt_min ep (lt_min (by positivity) (by positivity))
  have re : R≤ε := min_le_left ..
  have ra : R≤|ca|/4 := (min_le_right ..).trans (min_le_left ..)
  have rb : R≤|cb|/4 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨R,rp,ε,ep,?_⟩
  intro rn
  have largeA : 4≤‖(sourceAffineCoordinates K focus nz R rn (K.curve a)).2‖ := by
    rw [left,source_tangent_transverse_norm K focus nz rp]
    exact (le_div_iff₀ rp).mpr (by linarith)
  have largeB : 4≤‖(sourceAffineCoordinates K focus nz R rn (K.curve b)).2‖ := by
    rw [right,source_tangent_transverse_norm K focus nz rp]
    exact (le_div_iff₀ rp).mpr (by linarith)
  have cf : Continuous (fun d => ‖(sourceAffineCoordinates K focus nz R rn (K.curve d)).2‖) :=
    ((sourceAffineCoordinates K focus nz R rn).toHomeomorphOfFiniteDimensional.continuous.comp
      (K.analytic.contDiff (n:=1)).continuous).snd.norm
  refine ⟨largeA,largeB,?_,(cf.continuousAt.tendsto.eventually_const_lt
    (by linarith : 2<‖(sourceAffineCoordinates K focus nz R rn (K.curve b)).2‖)).mono
      (fun _ h => h.le)⟩
  intro x hx
  rcases clear x hx with height|radial
  · exact Or.inl height
  · apply Or.inr
    rw [source_transverse_norm_scale K focus nz rp]
    exact (one_le_div rp).mpr (re.trans radial)

end
end Trefoil.MovingFocus
