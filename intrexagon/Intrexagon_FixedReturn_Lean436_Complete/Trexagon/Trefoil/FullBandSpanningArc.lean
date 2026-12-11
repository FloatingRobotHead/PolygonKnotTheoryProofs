import TrexagonCompat
import Trefoil.BandTwistLocalization
import Trefoil.ThinBandSpanningArc
import Mathlib.Topology.UrysohnsLemma

namespace Trefoil.Tangle
open Set Metric Filter Topology
open scoped Topology
noncomputable section
open private disk_action_motion from Trefoil.BandTwistLocalization
open private nonvanishing_strand strand_in_disk from CrossingBands
open private unique_level_on_thin_strip from Trefoil.ThinBandSpanningArc

private noncomputable def fullStrand (k : ℝ) : C(ℝ,ℂ) :=
  (crossingStrand k).comp ⟨projIcc 0 1 zero_le_one,(LipschitzWith.projIcc zero_le_one).continuous⟩

noncomputable def centeredBand (k : ℝ) (p : ℝ × ℝ) : ℝ × ℂ :=
  (p.2,((1+(p.1:ℂ))/2)*fullStrand k p.2)

theorem centeredBand_chordBand (k : ℝ) (z u : Time) :
    centeredBand k (2*u.val-1,z.val)=chordBand k (z,u) := by
  refine Prod.ext rfl ?_
  change ((1+((2*u.val-1:ℝ):ℂ))/2)*_ = _
  simp only [fullStrand,ContinuousMap.comp_apply,ContinuousMap.coe_mk,projIcc_val]
  push_cast; unfold chordBand; ring

private noncomputable def midFrame (v : C(ℝ,ℂ)) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := (p.1,2*p.2-v p.1)
  invFun p := (p.1,(p.2+v p.1)/2)
  left_inv := by rintro ⟨s,x⟩; simp
  right_inv := by rintro ⟨s,x⟩; simp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem band_width_motion {k : ℝ} (nk : k≠0) (small : |k|<1/4)
    (width : C(ℝ,ℝ)) (bounds : ∀ s, width s ∈ Ioc (0:ℝ) 1)
    (ends : ∀ s, s ∉ Ioo (0:ℝ) 1 → width s=1) :
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Continuous (fun p : Time × (ℝ × ℂ) => H p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℂ) => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t s x, s ∉ Ioo (0:ℝ) 1 ∨ 1≤‖x‖ → H t (s,x)=(s,x)) ∧
      ∀ w ∈ Icc (-1:ℝ) 1, ∀ s, H 1 (centeredBand k (w,s)) = centeredBand k (width s*w,s) := by
  let v := fullStrand k
  let a : C(ℝ,ℝ) := ⟨fun s => ‖v s‖,v.continuous.norm⟩
  let b : C(ℝ,ℝ) := width*a
  have ha (s : ℝ) : a s ∈ Ioo (0:ℝ) 1 :=
    ⟨norm_pos_iff.mpr (nonvanishing_strand nk _),strand_in_disk small _⟩
  have hb (s : ℝ) : b s ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos (bounds s).1 (ha s).1,(mul_le_of_le_one_left (ha s).1.le (bounds s).2).trans_lt (ha s).2⟩
  obtain ⟨J,cf,ci,start,fix,act⟩ := disk_action_motion a b 0 ha hb
  let F := midFrame v
  let H (t : Time) := (F.trans (J t)).trans F.symm
  have coords (w s : ℝ) : F (centeredBand k (w,s))=(s,(w:ℂ)*v s) := by
    refine Prod.ext rfl ?_; change 2*(((1+(w:ℂ))/2)*v s)-v s=(w:ℂ)*v s; ring
  refine ⟨H,F.symm.continuous.comp (cf.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))),
    F.symm.continuous.comp (ci.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))),?_,?_,?_⟩
  · intro x; change F.symm (J 0 (F x))=x; rw [start,F.symm_apply_apply]
  · intro t s x outside
    apply F.symm_apply_eq.mpr
    apply fix
    rcases outside with out|out
    · right; exact ⟨by change a s=width s*a s; rw [ends s out,one_mul],rfl⟩
    · left
      have h := norm_sub_norm_le (2*x) (v s)
      have hn : ‖2*x‖=2*‖x‖ := by rw [norm_mul]; norm_num
      change 1 ≤ ‖2*x-v s‖
      rw [hn] at h; linarith [show ‖v s‖<1 from (ha s).2]
  · intro w hw s
    apply F.symm_apply_eq.mpr
    change J 1 (F (centeredBand k (w,s)))=F (centeredBand k (width s*w,s))
    rw [coords,coords]
    have inner : ‖(w:ℂ)*v s‖ ≤ a s := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hw)
    rw [act s _ inner]
    have ratio : b s/a s=width s := by change width s*a s/a s=width s; field_simp [(ha s).1.ne']
    simp [ratio,mul_assoc]

theorem spanning_arc_on_full_crossing_band (D : (ℝ × ℂ) ≃ₜ Space) {k r s₀ : ℝ}
    (nk : k≠0) (small : |k|<1/4) (rp : 0<r) (interior : s₀ ∈ Ioo (0:ℝ) 1)
    (core : ∀ s ∈ Icc (0:ℝ) 1, D (centeredBand k (0,s)) ∈ sphere 0 r ↔ s=s₀)
    (ends : ∀ w ∈ Icc (-1:ℝ) 1, ∀ s ∈ ({0,1} : Set ℝ), D (centeredBand k (w,s)) ∉ sphere 0 r)
    {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (der : HasStrictFDerivAt (fun p => ‖D (centeredBand k p)‖^2-r^2) L (0,s₀))
    (transverse : L (0,1) ≠ 0) :
    ∃ H : Time → (ℝ × ℂ) ≃ₜ (ℝ × ℂ), Continuous (fun p : Time × (ℝ × ℂ) => H p.1 p.2) ∧
      Continuous (fun p : Time × (ℝ × ℂ) => (H p.1).symm p.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t s x, s ∉ Ioo (0:ℝ) 1 ∨ 1≤‖x‖ → H t (s,x)=(s,x)) ∧
      ∃ g : ℝ → ℝ, g 0=s₀ ∧ (∀ w ∈ Icc (-1:ℝ) 1, g w ∈ Ioo (0:ℝ) 1) ∧
        IsEmbedding (fun w : Icc (-1:ℝ) 1 => centeredBand k (w.val,g w.val)) ∧
        ∀ w ∈ Icc (-1:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1,
          D (H 1 (centeredBand k (w,s))) ∈ sphere 0 r ↔ s=g w := by
  let B (p : ℝ × ℝ) := centeredBand k p
  have cb : Continuous B := by dsimp [B,centeredBand]; fun_prop
  let f (p : ℝ × ℝ) := ‖D (B p)‖^2-r^2
  have cf : Continuous f := ((D.continuous.comp cb).norm.pow 2).sub continuous_const
  have level (p : ℝ × ℝ) : f p=0 ↔ D (B p) ∈ sphere 0 r := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [f]; constructor
    · intro h; nlinarith [norm_nonneg (D (B p))]
    · intro h; rw [h,sub_self]
  obtain ⟨g,g₀,_,near⟩ := unique_level_on_thin_strip f cf interior
    (fun s hs => (level _).trans (core s hs)) der transverse
  obtain ⟨η,pos,valid⟩ := Metric.mem_nhds_iff.mp near
  let d := min 1 (η/2)
  have dp : 0<d := lt_min zero_lt_one (half_pos pos)
  have d1 : d ≤ 1 := min_le_left ..
  have dw {w : ℝ} (hw : w ∈ Icc (-1:ℝ) 1) :
      d*w ∈ ball (0:ℝ) η := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos dp]
    exact (mul_le_of_le_one_right dp.le (abs_le.mpr hw)).trans_lt
      ((min_le_right ..).trans_lt (half_lt_self pos))
  let M := {p ∈ Icc (-1:ℝ) 1 ×ˢ Icc (0:ℝ) 1 | f p=0}
  let hits := Prod.snd '' M
  have compact : IsCompact hits :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_eq cf continuous_const)).image continuous_snd
  have within : hits ⊆ Ioo (0:ℝ) 1 := by
    rintro s ⟨⟨w,t⟩,⟨⟨hw,ht⟩,eq⟩,rfl⟩
    have n (h : t ∈ ({0,1} : Set ℝ)) := ends w hw t h ((level _).mp eq)
    exact ⟨(lt_of_le_of_ne ht.1 (fun h => n (Or.inl h.symm))),
      lt_of_le_of_ne ht.2 (fun h => n (Or.inr h))⟩
  obtain ⟨v,v₀,v₁,rangeV⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl
    compact.isClosed (Set.disjoint_left.mpr (fun _ outside inside => outside (within inside)))
  let width : C(ℝ,ℝ) := ⟨fun s => (1-v s)+v s*d,by fun_prop⟩
  have bounds (s : ℝ) : width s ∈ Ioc (0:ℝ) 1 := by
    have h := convex_Icc d 1 (right_mem_Icc.mpr d1) (left_mem_Icc.mpr d1)
      (sub_nonneg.mpr (rangeV s).2) (rangeV s).1 (sub_add_cancel 1 (v s))
    change 0 < (1-v s)+v s*d ∧ (1-v s)+v s*d ≤ 1
    simpa using! And.intro (dp.trans_le h.1) h.2
  have ext (s : ℝ) (out : s ∉ Ioo (0:ℝ) 1) : width s=1 := by
    have z : v s=0 := v₀ out
    simp [width,z]
  have atHit {s : ℝ} (h : s ∈ hits) : width s=d := by
    have e : v s=1 := v₁ h
    simp [width,e]
  obtain ⟨H,ch,ci,start,fix,im⟩ := band_width_motion nk small width bounds ext
  let G (w : ℝ) := g (d*w)
  have cgarg : Continuous (fun w : Icc (-1:ℝ) 1 => d*w.val) := continuous_const.mul continuous_subtype_val
  have gc : Continuous (fun w : Icc (-1:ℝ) 1 => G w.val) := by
    apply continuous_iff_continuousAt.mpr
    intro w
    exact (valid (dw w.property)).1.comp (x := w) cgarg.continuousAt
  have embed : IsEmbedding (fun w : Icc (-1:ℝ) 1 => B (w.val,G w.val)) := by
    apply ((cb.comp (continuous_subtype_val.prodMk gc)).isClosedEmbedding ?_).isEmbedding
    intro p q eq
    have y : G p.val=G q.val := congrArg Prod.fst eq
    have z := congrArg Prod.snd eq
    change ((1+(p.val:ℂ))/2)*fullStrand k (G p.val)=((1+(q.val:ℂ))/2)*fullStrand k (G q.val) at z
    rw [y] at z
    have c := mul_right_cancel₀ (show fullStrand k (G q.val)≠0 from nonvanishing_strand nk _) z
    apply Subtype.ext
    apply Complex.ofReal_injective
    linear_combination 2*c
  refine ⟨H,ch,ci,start,fix,G,by simpa [G] using! g₀,fun w hw => (valid (dw hw)).2.1,embed,?_⟩
  intro w hw s hs
  rw [im _ hw,←level]
  have controls : ∀ c ∈ Ioc (0:ℝ) 1, f (c*w,s)=0 → s ∈ hits := by
    intro c hc zero
    have size : |c*w| ≤ 1 := by
      rw [abs_mul,abs_of_pos hc.1]
      exact mul_le_one₀ hc.2 (abs_nonneg w) (abs_le.mpr hw)
    exact ⟨(c*w,s),⟨⟨abs_le.mp size,hs⟩,zero⟩,rfl⟩
  have equivalence := (valid (dw hw)).2.2 s hs
  constructor
  · intro zero
    exact equivalence.mp (atHit (controls _ (bounds s) zero) ▸ zero)
  · intro eq
    have zero := equivalence.mpr eq
    rwa [atHit (controls d ⟨dp,d1⟩ zero)]

end
end Trefoil.Tangle
