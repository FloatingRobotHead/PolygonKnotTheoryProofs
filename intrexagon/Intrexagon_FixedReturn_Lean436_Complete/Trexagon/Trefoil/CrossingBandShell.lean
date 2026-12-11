import TrexagonCompat
import Trefoil.BandTwistOffSphere
import Trefoil.SphericalRailMotion

namespace Trefoil.Tangle
open Set Filter Metric Topology SplitBand
open scoped Topology
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc

theorem full_band_spherical_shell (D : (ℝ × ℂ) ≃ₜ Space) {k r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (rp : 0<r) (interior : c∈Ioo (0:ℝ) 1)
    (core : ∀ s∈Icc (0:ℝ) 1, D (centeredBand k (0,s)) ∈ sphere 0 r ↔ s=c)
    (ends : ∀ w∈Icc (-1:ℝ) 1, ∀ s∈({0,1} : Set ℝ), D (centeredBand k (w,s)) ∉ sphere 0 r)
    {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (der : HasStrictFDerivAt (fun p => ‖D (centeredBand k p)‖^2-r^2) L (0,c))
    (transverse : L (0,1)≠0) :
    ∃ (H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (δ : ℝ) (g : ℝ × ℝ → ℝ),
      Continuous (fun p : Time × (ℝ × ℂ) => H p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℂ) => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t s x, s∉Ioo (0:ℝ) 1 ∨ 1≤‖x‖ → H t (s,x)=(s,x)) ∧
      δ∈Ioo (0:ℝ) r ∧ g (0,r)=c ∧
      ContinuousOn g (Icc (-1:ℝ) 1 ×ˢ Icc (r-δ) (r+δ)) ∧
      ∀ w∈Icc (-1:ℝ) 1, ∀ ρ∈Icc (r-δ) (r+δ),
        g (w,ρ)∈Ioo (0:ℝ) 1 ∧ ∀ s∈Icc (0:ℝ) 1,
          D (H 1 (centeredBand k (w,s))) ∈ sphere 0 ρ ↔ s=g (w,ρ) := by
  let B (p : ℝ × ℝ) := centeredBand k p
  have cb : Continuous B := by dsimp [B,centeredBand]; fun_prop
  let f (p : ℝ × ℝ) := ‖D (B p)‖^2-r^2
  have cf : Continuous f := ((D.continuous.comp cb).norm.pow 2).sub continuous_const
  have level (p : ℝ × ℝ) (ρ : ℝ) (pos : 0<ρ) : f p=ρ^2-r^2 ↔ D (B p)∈sphere 0 ρ := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [f]; constructor
    · intro h; nlinarith [norm_nonneg (D (B p))]
    · intro h; rw [h]
  have orig (s) (hs : s∈Icc (0:ℝ) 1) : f (0,s)=0 ↔ s=c := by simpa using! (level (0,s) r rp).trans (core s hs)
  obtain ⟨g,g₀,germ⟩ := regular_levels_on_strip f cf interior orig der transverse
  obtain ⟨η,ep,near⟩ := Metric.mem_nhds_iff.mp germ
  let d := min 1 (η/2)
  have dp : 0<d := lt_min zero_lt_one (half_pos ep)
  have d1 : d≤1 := min_le_left ..
  have dw {w : ℝ} (hw : w∈Icc (-1:ℝ) 1) : dist (d*w) 0<η := by
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos dp]
    exact (mul_le_of_le_one_right dp.le (abs_le.mpr hw)).trans_lt ((min_le_right ..).trans_lt (half_lt_self ep))
  let tips := f '' (Icc (-1:ℝ) 1 ×ˢ ({0,1} : Set ℝ))
  have compact : IsCompact tips := (isCompact_Icc.prod ((finite_singleton (1:ℝ)).insert 0).isCompact).image cf
  have off : (0:ℝ)∉tips := by
    rintro ⟨⟨w,s⟩,⟨hw,hs⟩,eq⟩
    exact ends w hw s hs ((level _ r rp).mp (by simpa using! eq))
  obtain ⟨μ,mp,gap⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds off)
  let M := {p ∈ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 | |f p|≤μ/2}
  let hits := Prod.snd '' M
  have hc : IsCompact hits :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le cf.abs continuous_const)).image continuous_snd
  have inside : hits ⊆ Ioo (0:ℝ) 1 := by
    rintro s ⟨⟨w,s⟩,⟨⟨hw,hs⟩,small⟩,rfl⟩
    have miss : f (w,s)∉tips := gap (by rw [mem_ball,Real.dist_eq,sub_zero]; exact small.trans_lt (half_lt_self mp))
    exact ⟨lt_of_le_of_ne hs.1 (fun h => miss ⟨_,⟨hw,Or.inl h.symm⟩,rfl⟩),
      lt_of_le_of_ne hs.2 (fun h => miss ⟨_,⟨hw,Or.inr h⟩,rfl⟩)⟩
  obtain ⟨v,v₀,v₁,rangeV⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl hc.isClosed
    (Set.disjoint_left.mpr (fun _ out h => out (inside h)))
  let width : C(ℝ,ℝ) := ⟨fun s => (1-v s)+v s*d,by fun_prop⟩
  have bounds (s : ℝ) : width s∈Ioc (0:ℝ) 1 := by
    have h := convex_Icc d 1 (right_mem_Icc.mpr d1) (left_mem_Icc.mpr d1)
      (sub_nonneg.mpr (rangeV s).2) (rangeV s).1 (sub_add_cancel 1 (v s))
    simpa [width] using! And.intro (dp.trans_le h.1) h.2
  obtain ⟨H,ch,ci,start,fix,im⟩ := band_width_motion nk sk width bounds (fun s out => by simp [width,v₀ out])
  let lev (ρ : ℝ) := ρ^2-r^2
  have cont : Continuous lev := by dsimp [lev]; fun_prop
  have base : lev r=0 := sub_self _
  obtain ⟨e,e0,safe⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x:=r)) (min η (μ/2)) (lt_min ep (half_pos mp))
  let δ := min e r/2
  have δp : 0<δ := half_pos (lt_min e0 rp)
  have δr : δ<r := by dsimp [δ]; linarith [min_le_right e r]
  let coord (p : ℝ × ℝ) := (d*p.1,lev p.2)
  have cc : Continuous coord := (continuous_const.mul continuous_fst).prodMk (cont.comp continuous_snd)
  have sizes (ρ) (h : ρ∈Icc (r-δ) (r+δ)) : |lev ρ|<min η (μ/2) := by
    have close : dist ρ r<e := by
      rw [Real.dist_eq,abs_lt]; dsimp [δ] at h
      constructor <;> linarith [h.1,h.2,min_le_left e r]
    simpa only [base,Real.dist_eq,sub_zero] using! safe close
  have good (w ρ) (hw : w∈Icc (-1:ℝ) 1) (hr : ρ∈Icc (r-δ) (r+δ)) :
      coord (w,ρ)∈ball ((0:ℝ),(0:ℝ)) η := by
    change max (dist (d*w) 0) (dist (lev ρ) 0) < η
    exact max_lt (dw hw) (by simpa only [Real.dist_eq,sub_zero] using! (sizes ρ hr).trans_le (min_le_left ..))
  refine ⟨H,δ,g ∘ coord,ch,ci,start,fix,⟨δp,δr⟩,by simpa [coord,base] using! g₀,?_,?_⟩
  · intro z hz; exact ((near (good _ _ hz.1 hz.2)).1.comp cc.continuousAt).continuousWithinAt
  · intro w hw ρ hr
    obtain ⟨_,inner,iff⟩ := near (good w ρ hw hr)
    refine ⟨inner,?_⟩
    intro s hs
    rw [im _ hw,←level _ ρ (by linarith [hr.1])]
    have widthAt (m) (hm : m∈Ioc (0:ℝ) 1) (hit : f (m*w,s)=lev ρ) : width s=d := by
      have bound : |m*w|≤1 := by rw [abs_mul,abs_of_pos hm.1]; exact mul_le_one₀ hm.2 (abs_nonneg w) (abs_le.mpr hw)
      have membership : s∈hits := ⟨(m*w,s),⟨⟨abs_le.mp bound,hs⟩,by rw [hit]; exact ((sizes _ hr).trans_le (min_le_right ..)).le⟩,rfl⟩
      simp [width,v₁ membership]
    constructor
    · intro hit
      have eq := widthAt _ (bounds s) hit
      rw [eq] at hit
      exact (iff s hs).mp hit
    · intro same
      have h := (iff s hs).mpr same
      rwa [widthAt d ⟨dp,d1⟩ h]

theorem common_shell_on_crossing_bands (D : (ℝ × ℂ) ≃ₜ Space) {k m r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sm : |m|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand m) 0 (halfTurn true) {0,1})
    (rp : 0<r) (interior : c∈Ioo (0:ℝ) 1)
    (core : ∀ s∈Icc (0:ℝ) 1, D (centeredBand k (0,s)) ∈ sphere 0 r ↔ s=c)
    (ends : ∀ w∈Icc (-1:ℝ) 1, ∀ s∈({0,1} : Set ℝ), D (centeredBand k (w,s)) ∉ sphere 0 r)
    {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (der : HasStrictFDerivAt (fun p => ‖D (centeredBand k p)‖^2-r^2) L (0,c))
    (transverse : L (0,1)≠0) :
    ∃ (H J : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (δ : ℝ) (g : ℝ × ℝ → ℝ),
      (∀ F∈({H,J} : Set (Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ))),
        Continuous (fun p : Time × (ℝ × ℂ) => F p.1 p.2) ∧
        Continuous (fun p : Time × (ℝ × ℂ) => (F p.1).symm p.2) ∧ (∀ x, F 0 x=x) ∧
        ∀ t s x, s≤0 ∨ 1≤s ∨ 1≤‖x‖ → F t (s,x)=(s,x)) ∧
      δ∈Ioo (0:ℝ) r ∧ g (0,r)=c ∧ ContinuousOn g (Icc (-1:ℝ) 1 ×ˢ Icc (r-δ) (r+δ)) ∧
      ∀ ρ∈Icc (r-δ) (r+δ), ∀ z u : Time,
        g (2*u.val-1,ρ)∈Ioo (0:ℝ) 1 ∧
        (D (H 1 (chordBand k (z,u)))∈sphere 0 ρ ↔ z.val=g (2*u.val-1,ρ)) ∧
        (D (J 1 (chordBand m (z,u)))∈sphere 0 ρ ↔ z.val=g (2*u.val-1,ρ)) ∧
        (z.val=g (2*u.val-1,ρ) → J 1 (chordBand m (z,u))=H 1 (chordBand k (z,u))) := by
  obtain ⟨H,δ,g,cf,ci,z₀,fix,bounds,base,cont,graph⟩ :=
    full_band_spherical_shell D nk sk rp interior core ends der transverse
  let rad (x : ℝ × ℂ) := ‖D (H 1 x)‖
  let S := rad ⁻¹' Icc (r-δ) (r+δ)
  have cl : IsClosed S := isClosed_Icc.preimage (D.continuous.comp (H 1).continuous).norm
  have strip (u : Time) : 2*u.val-1∈Icc (-1:ℝ) 1 :=
    ⟨by linarith [u.property.1],by linarith [u.property.2]⟩
  have first (ρ) (hr : ρ∈Icc (r-δ) (r+δ)) (z u : Time) :
      D (H 1 (chordBand k (z,u)))∈sphere 0 ρ ↔ z.val=g (2*u.val-1,ρ) := by
    have h := (graph _ (strip u) _ hr).2 _ z.property
    rwa [centeredBand_chordBand] at h
  have atEnd (u : Time) : chordBand k (0,u)∉S := by
    intro mem
    let ρ := rad (chordBand k (0,u))
    have on : D (H 1 (chordBand k (0,u)))∈sphere 0 ρ := mem_sphere_zero_iff_norm.mpr rfl
    have eq := (first ρ mem 0 u).mp on
    exact (graph _ (strip u) ρ mem).1.1.ne eq
  obtain ⟨F,ff,fi,fz,fx,pair⟩ := localize_band_twist_off_closed sk sm lo hi S cl atEnd
  let J (t : Time) := (F t).trans (H t)
  have fixH (t s x) (out : s≤0 ∨ 1≤s ∨ 1≤‖x‖) : H t (s,x)=(s,x) := by
    apply fix
    rcases out with h|h|h
    · exact Or.inl (fun v => not_lt_of_ge h v.1)
    · exact Or.inl (fun v => not_lt_of_ge h v.2)
    · exact Or.inr h
  refine ⟨H,J,δ,g,?_,bounds,base,cont,?_⟩
  · intro G hG
    rcases hG with h|h
    · obtain rfl : G=H := h; exact ⟨cf,ci,z₀,fixH⟩
    · obtain rfl : G=J := h
      refine ⟨cf.comp (continuous_fst.prodMk ff),fi.comp (continuous_fst.prodMk ci),?_,?_⟩
      · intro x; change H 0 (F 0 x)=x; rw [fz,z₀]
      · intro t s x out; change H t (F t (s,x))=(s,x); rw [fx t s x out,fixH t s x out]
  · intro ρ hr z u
    obtain ⟨same,equal⟩ := pair (z,u)
    have membership {x} (h : D (H 1 x)∈sphere 0 ρ) : x∈S := by
      change ‖D (H 1 x)‖∈Icc _ _
      rwa [mem_sphere_zero_iff_norm.mp h]
    have yes := first ρ hr z u
    have matchAt (h : z.val=g (2*u.val-1,ρ)) :
        F 1 (chordBand m (z,u))=chordBand k (z,u) := equal (membership (yes.mpr h))
    refine ⟨(graph _ (strip u) _ hr).1,yes,⟨?_,?_⟩,fun h => congrArg (H 1) (matchAt h)⟩
    · intro on
      change D (H 1 (F 1 (chordBand m (z,u))))∈sphere 0 ρ at on
      rwa [equal (same.mp (membership on)),yes] at on
    · intro h
      change D (H 1 (F 1 (chordBand m (z,u))))∈sphere 0 ρ
      rw [matchAt h]; exact yes.mpr h

end
end Trefoil.Tangle
