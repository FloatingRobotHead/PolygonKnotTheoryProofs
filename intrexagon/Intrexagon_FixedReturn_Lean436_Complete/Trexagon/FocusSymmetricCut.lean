import TrexagonCompat
import MovingFocus

namespace Trefoil.MovingFocus
open Set Filter
open scoped Topology

abbrev CutPoint := ℝ × ℝ × ℝ

def sourceCut (x y z : ℝ → ℝ) (s δ : ℝ) : CutPoint := (x s,y s,z s+δ*s)

def cutMix (A B : CutPoint) (k : ℝ) : CutPoint := (1-k) • A + k • B

def outerPoint (d ψ : ℝ → ℝ) (θ : ℝ) : CutPoint := (d θ,d θ*θ,d θ*ψ θ)

theorem radial_pencil_cuts_segment (A B : CutPoint) {m M Y H : ℝ}
    (hm : 0 < m) (xA : A.1 ∈ Icc m M) (xB : B.1 ∈ Icc m M)
    (yA : |A.2.1| ≤ Y) (yB : |B.2.1| ≤ Y)
    (lo : A.2.2 < -H) (hi : H < B.2.2) (d ψ : ℝ → ℝ)
    (height : ∀ t, |t| ≤ Y/m → |ψ t| ≤ H/M)
    (far : ∀ t, |t| ≤ Y/m → M < d t)
    (cont : ContinuousOn ψ (Icc (-(Y/m)) (Y/m))) :
    ∃ θ, |θ| ≤ Y/m ∧ ∃ k ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
      cutMix A B k = w • outerPoint d ψ θ ∧
      A.2.2 < A.1*ψ θ ∧ B.1*ψ θ < B.2.2 := by
  let X (k : ℝ) := (1-k)*A.1+k*B.1
  let y (k : ℝ) := (1-k)*A.2.1+k*B.2.1
  let z (k : ℝ) := (1-k)*A.2.2+k*B.2.2
  let slope (k : ℝ) := y k/X k
  have cX : Continuous X := by dsimp [X]; fun_prop
  have cy : Continuous y := by dsimp [y]; fun_prop
  have cz : Continuous z := by dsimp [z]; fun_prop
  have xx {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : X k ∈ Icc m M :=
    convex_Icc m M xA xB (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel 1 k)
  have sy {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1) : |slope k| ≤ Y/m := by
    have yy : y k ∈ Icc (-Y) Y := convex_Icc (-Y) Y (abs_le.mp yA) (abs_le.mp yB)
      (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel 1 k)
    change |y k / X k| ≤ Y/m
    rw [abs_div,abs_of_pos (hm.trans_le (xx hk).1)]
    exact div_le_div₀ ((abs_nonneg _).trans yA) (abs_le.mpr yy) hm (xx hk).1
  have cs : ContinuousOn slope (Icc 0 1) := cy.continuousOn.div cX.continuousOn
    fun _ hk => (hm.trans_le (xx hk).1).ne'
  let diff (k : ℝ) := z k-X k*ψ (slope k)
  have cd : ContinuousOn diff (Icc 0 1) := cz.continuousOn.sub
    (cX.continuousOn.mul (cont.comp cs (fun _ hk => abs_le.mp (sy hk))))
  have mM := hm.trans_le (xA.1.trans xA.2)
  have bound {t a : ℝ} (ht : |t| ≤ Y/m) (ha : a ∈ Icc m M) : |a*ψ t| ≤ H := by
    rw [abs_mul,abs_of_pos (hm.trans_le ha.1)]
    calc a*|ψ t| ≤ M*(H/M) := mul_le_mul ha.2 (height t ht) (abs_nonneg _) mM.le
         _ = H := by field_simp
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have lower : diff 0 < 0 := by
    have bnd := (abs_le.mp (bound (sy i0) xA)).1
    simpa [diff,z,X] using! sub_neg.mpr (lo.trans_le bnd)
  have upper : 0 < diff 1 := by
    have bnd := (abs_le.mp (bound (sy i1) xB)).2
    simpa [diff,z,X] using! sub_pos.mpr (bnd.trans_lt hi)
  obtain ⟨k,hk,eq⟩ := intermediate_value_Icc zero_le_one cd (show 0 ∈ Icc (diff 0) (diff 1) from
    ⟨lower.le,upper.le⟩)
  have strict : k ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_le_of_ne hk.1 (fun e => lower.ne (e.symm ▸ eq)),
     lt_of_le_of_ne hk.2 (fun e => upper.ne' (e ▸ eq))⟩
  let θ := slope k
  have ht : |θ| ≤ Y/m := sy hk
  have xpos := hm.trans_le (xx hk).1
  have beyond : X k < d θ := (xx hk).2.trans_lt (far θ ht)
  have dp := xpos.trans beyond
  let w := X k / d θ
  have wd : w*d θ = X k := div_mul_cancel₀ _ dp.ne'
  have wy : X k*θ = y k := by dsimp [θ,slope]; field_simp
  have wz : z k = X k*ψ θ := sub_eq_zero.mp eq
  refine ⟨θ,ht,k,strict,w,⟨div_pos xpos dp,(div_lt_one dp).mpr beyond⟩,?_,
    lo.trans_le (abs_le.mp (bound ht xA)).1,(abs_le.mp (bound ht xB)).2.trans_lt hi⟩
  apply Prod.ext
  · exact wd.symm
  · apply Prod.ext
    · change y k = w*(d θ*θ)
      rw [←mul_assoc,wd,wy]
    · change z k = w*(d θ*ψ θ)
      rw [←mul_assoc,wd,wz]

theorem symmetric_focal_cut_exists (x y z d ψ : ℝ → ℝ) {m M C D b η : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hC : 0 ≤ C) (hD : 0 ≤ D) (hb : 0 < b) (he : 0 < η)
    (source : ∀ᶠ s in 𝓝 (0:ℝ), x s ∈ Icc m M ∧ |y s| ≤ C*s^2)
    (jet : Tendsto (fun s => z s/s^3) (𝓝[≠] 0) (𝓝 b))
    (height : ∀ t ∈ Icc (-η) η, |ψ t| ≤ D*t^2)
    (far : ∀ t ∈ Icc (-η) η, M < d t) (cont : ContinuousOn ψ (Icc (-η) η)) :
    ∃ r > (0:ℝ), ∀ h ∈ Ioo (0:ℝ) r, ∀ δ : ℝ, 0 ≤ δ →
      ∃ θ, |θ| ≤ (C*h^2)/m ∧ ∃ k ∈ Ioo (0:ℝ) 1, ∃ w ∈ Ioo (0:ℝ) 1,
        cutMix (sourceCut x y z (-h) δ) (sourceCut x y z h δ) k = w • outerPoint d ψ θ ∧
        z (-h)+δ*(-h) < x (-h)*ψ θ ∧ x h*ψ θ < z h+δ*h := by
  let B := M*D*(C/m)^2
  have nonneg : 0 ≤ B := by dsimp [B]; positivity
  have signs := regularized_height_sign z hb (C := 1) zero_le_one nonneg jet
  have slopeSmall : ∀ᶠ s in 𝓝 (0:ℝ), C*s^2/m < η :=
    (show ContinuousAt (fun s:ℝ => C*s^2/m) 0 by fun_prop).tendsto.eventually_lt_const (by simpa using! he)
  obtain ⟨r,rp,win⟩ := Metric.mem_nhds_iff.mp ((source.and slopeSmall).and
    (eventually_nhdsWithin_iff.mp signs))
  refine ⟨r,rp,?_⟩
  intro h hh δ hd
  have hin : |h| < r := by simpa [abs_of_pos hh.1] using! hh.2
  have pos := win (show h ∈ Metric.ball (0:ℝ) r by simpa [Metric.mem_ball,Real.dist_eq] using! hin)
  have neg := win (show -h ∈ Metric.ball (0:ℝ) r by simpa [Metric.mem_ball,Real.dist_eq] using! hin)
  let H := B*h^4
  have sign {s : ℝ} (eq : s = h ∨ s = -h) (U : ℝ) (absU : |U| ≤ H) :
      0 < s*(z s+δ*s-U) := by
    rcases eq with hs|hs
    · rw [hs]
      exact pos.2 hh.1.ne' (h^2) U δ (by simp [abs_of_nonneg (sq_nonneg h)])
        (by simpa [H,←pow_mul] using! absU) hd
    · rw [hs]
      exact neg.2 (neg_ne_zero.mpr hh.1.ne') ((-h)^2) U δ (by simp [abs_of_nonneg (sq_nonneg (-h))])
        (by simpa [H,←pow_mul] using! absU) hd
  have Hn : 0 ≤ H := mul_nonneg nonneg (by positivity)
  have boundL := sign (s := -h) (.inr rfl) (-H) (by simp [abs_of_nonneg Hn])
  have boundR := sign (s := h) (.inl rfl) H (by simp [abs_of_nonneg Hn])
  have below : z (-h)+δ*(-h) < -H := sub_neg.mp (neg_of_mul_pos_right boundL (neg_nonpos.mpr hh.1.le))
  have above : H < z h+δ*h := sub_pos.mp (pos_of_mul_pos_right boundR hh.1.le)
  have inDom {t : ℝ} (ht : |t| ≤ C*h^2/m) : t ∈ Icc (-η) η :=
    abs_le.mp (ht.trans pos.1.2.le)
  apply radial_pencil_cuts_segment (sourceCut x y z (-h) δ) (sourceCut x y z h δ)
    (Y := C*h^2) (H := H) hm neg.1.1.1 pos.1.1.1 (by simpa [sourceCut] using! neg.1.1.2)
    pos.1.1.2 below above d ψ
  · intro t ht
    have sq : t^2 ≤ (C*h^2/m)^2 := by
      simpa using! pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc |ψ t| ≤ D*t^2 := height _ (inDom ht)
         _ ≤ D*(C*h^2/m)^2 := mul_le_mul_of_nonneg_left sq hD
         _ = H/M := by dsimp [H,B]; field_simp <;> ring
  · exact fun t ht => far t (inDom ht)
  · apply cont.mono
    exact fun t ht => inDom (abs_le.mpr ht)

end Trefoil.MovingFocus
