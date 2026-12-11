import TrexagonCompat
import GraphGermSeparation

namespace Trefoil.GraphMotion
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 1600000

theorem incident_arcs_separated {f g : ℝ → Space} {U V : Space}
    (cf : Continuous f) (cg : Continuous g)
    (same : f 0=g 0) (hf : HasDerivAt f U 0) (hg : HasDerivAt g V 0)
    (ind : LinearIndependent ℝ ![U,V])
    (only : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f s=g t → s=0 ∧ t=0) :
    ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      s+t≤C*dist (f s) (g t) := by
  obtain ⟨δ,δp,C,Cp,localBound⟩ := transverse_germs_separated same hf hg ind
  let d := min δ (1/2:ℝ)
  have dp : 0<d := lt_min δp (by norm_num)
  let W : Set (ℝ×ℝ) := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩
    {z | d≤max z.1 z.2}
  have compact : IsCompact W := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.max continuous_snd))
  have nonempty : W.Nonempty := ⟨(1,1),by
    refine ⟨⟨by simp,by simp⟩,?_⟩
    change d≤max (1:ℝ) 1
    have h : d≤(1/2:ℝ) := min_le_right ..
    norm_num
    linarith⟩
  obtain ⟨z,hz,minimum⟩ := compact.exists_isMinOn nonempty
    (((cf.comp continuous_fst).dist (cg.comp continuous_snd)).continuousOn)
  let r := dist (f z.1) (g z.2)
  have rp : 0<r := dist_pos.mpr (by
    intro eq
    obtain ⟨a,b⟩ := only z.1 hz.1.1 z.2 hz.1.2 eq
    have bad := hz.2
    change d≤max z.1 z.2 at bad
    rw [a,b,max_self] at bad
    exact (not_le_of_gt dp) bad)
  refine ⟨max C (2/r),lt_of_lt_of_le Cp (le_max_left ..),?_⟩
  intro s hs t ht
  by_cases near : s≤d ∧ t≤d
  · exact (localBound s ⟨hs.1,near.1.trans (min_le_left ..)⟩
      t ⟨ht.1,near.2.trans (min_le_left ..)⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
  · have outside : (s,t)∈W := by
      refine ⟨⟨hs,ht⟩,?_⟩
      change d≤max s t
      by_cases sd : s≤d
      · have td : d<t := lt_of_not_ge (fun h => near ⟨sd,h⟩)
        exact td.le.trans (le_max_right ..)
      · exact (lt_of_not_ge sd).le.trans (le_max_left ..)
    have bound : r≤dist (f s) (g t) := @minimum (s,t) outside
    calc
      s+t≤2 := by linarith [hs.2,ht.2]
      _ = (2/r)*r := by field_simp
      _ ≤ (2/r)*dist (f s) (g t) :=
        mul_le_mul_of_nonneg_left bound (div_nonneg (by norm_num) rp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) dist_nonneg

theorem compatible_incident_displacements
    {f g d e : ℝ → Space} {C k : ℝ≥0}
    (separation : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      s+t≤C*dist (f s) (g t))
    (dl : LipschitzOnWith k d (Icc (0:ℝ) 1))
    (el : LipschitzOnWith k e (Icc (0:ℝ) 1)) (same : d 0=e 0) :
    ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      dist (d s) (e t)≤(k*C)*dist (f s) (g t) := by
  intro s hs t ht
  have one := dl.dist_le_mul s hs 0 (by simp)
  have two := el.dist_le_mul 0 (by simp) t ht
  have triangle := dist_triangle (d s) (d 0) (e t)
  rw [same] at triangle
  simp only [Real.dist_eq,sub_zero,zero_sub,abs_neg,abs_of_nonneg hs.1,
    abs_of_nonneg ht.1] at one two
  have bound := mul_le_mul_of_nonneg_left (separation s hs t ht) k.property
  rw [same] at one
  exact (triangle.trans (add_le_add one two)).trans (by simpa only [mul_add,mul_assoc] using! bound)

theorem compatible_opposite_incident_displacements
    {f g d e : ℝ → Space} {C k : ℝ≥0}
    (separation : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      s+(1-t)≤C*dist (f s) (g t))
    (dl : LipschitzOnWith k d (Icc (0:ℝ) 1))
    (el : LipschitzOnWith k e (Icc (0:ℝ) 1)) (same : d 0=e 1) :
    ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      dist (d s) (e t)≤(k*C)*dist (f s) (g t) := by
  intro s hs t ht
  have one := dl.dist_le_mul s hs 0 (by simp)
  have two := el.dist_le_mul 1 (by simp) t ht
  have triangle := dist_triangle (d s) (d 0) (e t)
  rw [same] at one triangle
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.mpr ht.2)] at one two
  have bound := mul_le_mul_of_nonneg_left (separation s hs t ht) k.property
  exact (triangle.trans (add_le_add one two)).trans (by simpa only [mul_add,mul_assoc] using! bound)

theorem parallel_arcs_separated {f g : ℝ → Space} {U₀ V₀ U₁ V₁ : Space}
    (cf : Continuous f) (cg : Continuous g)
    (same₀ : f 0=g 0) (same₁ : f 1=g 1)
    (hf₀ : HasDerivAt f U₀ 0) (hg₀ : HasDerivAt g V₀ 0)
    (hf₁ : HasDerivAt f U₁ 1) (hg₁ : HasDerivAt g V₁ 1)
    (ind₀ : LinearIndependent ℝ ![U₀,V₀]) (ind₁ : LinearIndependent ℝ ![U₁,V₁])
    (only : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f s=g t →
      (s=0 ∧ t=0) ∨ (s=1 ∧ t=1)) :
    ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      min (s+t) ((1-s)+(1-t))≤C*dist (f s) (g t) := by
  obtain ⟨δ₀,δ₀p,C₀,C₀p,local₀⟩ := transverse_germs_separated same₀ hf₀ hg₀ ind₀
  have hf : HasDerivAt (fun s : ℝ => f (1-s)) (-U₁) 0 := by
    have base : HasDerivAt f U₁ (1-(0:ℝ)) := by simpa using! hf₁
    simpa using! base.scomp 0 ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0))
  have hg : HasDerivAt (fun s : ℝ => g (1-s)) (-V₁) 0 := by
    have base : HasDerivAt g V₁ (1-(0:ℝ)) := by simpa using! hg₁
    simpa using! base.scomp 0 ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_id 0))
  have ind : LinearIndependent ℝ ![-U₁,-V₁] := by simpa using! ind₁
  obtain ⟨δ₁,δ₁p,C₁,C₁p,local₁⟩ := transverse_germs_separated
    (by simpa using! same₁) hf hg ind
  let d := min (min δ₀ δ₁) (1/4:ℝ)
  have dp : 0<d := lt_min (lt_min δ₀p δ₁p) (by norm_num)
  have d₀ : d≤δ₀ := (min_le_left ..).trans (min_le_left ..)
  have d₁ : d≤δ₁ := (min_le_left ..).trans (min_le_right ..)
  let W : Set (ℝ×ℝ) := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩
    {z | d≤max z.1 z.2 ∧ d≤max (1-z.1) (1-z.2)}
  have compact : IsCompact W := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (continuous_fst.max continuous_snd)).inter
      (isClosed_le continuous_const
        ((continuous_const.sub continuous_fst).max (continuous_const.sub continuous_snd))))
  have nonempty : W.Nonempty := ⟨(0,1),by
    have h : d≤(1/4:ℝ) := min_le_right ..
    refine ⟨⟨by simp,by simp⟩,?_,?_⟩ <;> dsimp <;> norm_num <;> linarith⟩
  obtain ⟨z,hz,minimum⟩ := compact.exists_isMinOn nonempty
    (((cf.comp continuous_fst).dist (cg.comp continuous_snd)).continuousOn)
  let r := dist (f z.1) (g z.2)
  have rp : 0<r := dist_pos.mpr (by
    intro eq
    rcases only z.1 hz.1.1 z.2 hz.1.2 eq with ⟨a,b⟩|⟨a,b⟩
    · have bad := hz.2.1
      change d≤max z.1 z.2 at bad
      rw [a,b,max_self] at bad
      exact (not_le_of_gt dp) bad
    · have bad := hz.2.2
      change d≤max (1-z.1) (1-z.2) at bad
      rw [a,b,sub_self,max_self] at bad
      exact (not_le_of_gt dp) bad)
  let C := max C₀ (max C₁ (2/r))
  refine ⟨C,lt_of_lt_of_le C₀p (le_max_left ..),?_⟩
  intro s hs t ht
  by_cases near₀ : s≤d ∧ t≤d
  · exact (min_le_left ..).trans ((local₀ s ⟨hs.1,near₀.1.trans d₀⟩
      t ⟨ht.1,near₀.2.trans d₀⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg))
  by_cases near₁ : 1-s≤d ∧ 1-t≤d
  · have le := local₁ (1-s) ⟨sub_nonneg.mpr hs.2,near₁.1.trans d₁⟩
      (1-t) ⟨sub_nonneg.mpr ht.2,near₁.2.trans d₁⟩
    simp only [sub_sub_cancel] at le
    exact (min_le_right ..).trans (le.trans
      (mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) dist_nonneg))
  have outer {x y : ℝ} (h : ¬(x≤d ∧ y≤d)) : d≤max x y := by
    by_cases xd : x≤d
    · exact (lt_of_not_ge (fun yd => h ⟨xd,yd⟩)).le.trans (le_max_right ..)
    · exact (lt_of_not_ge xd).le.trans (le_max_left ..)
  have outside : (s,t)∈W := ⟨⟨hs,ht⟩,outer near₀,outer near₁⟩
  have bound : r≤dist (f s) (g t) := @minimum (s,t) outside
  calc
    min (s+t) ((1-s)+(1-t))≤s+t := min_le_left ..
    _ ≤ 2 := by linarith [hs.2,ht.2]
    _ = (2/r)*r := by field_simp
    _ ≤ (2/r)*dist (f s) (g t) :=
      mul_le_mul_of_nonneg_left bound (div_nonneg (by norm_num) rp.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) dist_nonneg

theorem compatible_parallel_displacements
    {f g d e : ℝ → Space} {C k : ℝ≥0}
    (separation : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      min (s+t) ((1-s)+(1-t))≤C*dist (f s) (g t))
    (dl : LipschitzOnWith k d (Icc (0:ℝ) 1))
    (el : LipschitzOnWith k e (Icc (0:ℝ) 1))
    (same₀ : d 0=e 0) (same₁ : d 1=e 1) :
    ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      dist (d s) (e t)≤(k*C)*dist (f s) (g t) := by
  intro s hs t ht
  have via (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (same : d v=e v) :
      dist (d s) (e t)≤(k:ℝ)*(dist s v+dist t v) := by
    have one := dl.dist_le_mul s hs v hv
    have two := el.dist_le_mul v hv t ht
    have triangle := dist_triangle (d s) (d v) (e t)
    rw [same] at one triangle
    exact (triangle.trans (add_le_add one two)).trans_eq (by rw [dist_comm v t];ring)
  have one : dist (d s) (e t)≤(k:ℝ)*(s+t) := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hs.1,abs_of_nonneg ht.1] using!
      via 0 (by simp) same₀
  have two : dist (d s) (e t)≤(k:ℝ)*((1-s)+(1-t)) := by
    simpa only [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hs.2),
      abs_of_nonpos (sub_nonpos.mpr ht.2),neg_sub] using via 1 (by simp) same₁
  have small : dist (d s) (e t)≤(k:ℝ)*min (s+t) ((1-s)+(1-t)) := by
    rcases le_total (s+t) ((1-s)+(1-t)) with le|le
    · rwa [min_eq_left le]
    · rwa [min_eq_right le]
  exact small.trans (by
    simpa only [mul_assoc] using! mul_le_mul_of_nonneg_left (separation s hs t ht) k.property)

theorem disjoint_arc_distance_bound {f g : ℝ → Space}
    (cf : Continuous f) (cg : Continuous g)
    (apart : Disjoint (f '' Icc (0:ℝ) 1) (g '' Icc (0:ℝ) 1)) :
    ∃C>0,∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      1≤C*dist (f s) (g t) := by
  obtain ⟨δ,δp,gap⟩ := Metric.exists_pos_forall_lt_edist
    (isCompact_Icc.image cf) (isCompact_Icc.image cg).isClosed apart
  have dp : 0<(δ:ℝ) := δp
  refine ⟨(δ:ℝ)⁻¹,inv_pos.mpr dp,?_⟩
  intro s hs t ht
  have lower := gap (f s) ⟨s,hs,rfl⟩ (g t) ⟨t,ht,rfl⟩
  rw [edist_nndist,ENNReal.coe_lt_coe] at lower
  have h : (δ:ℝ)≤dist (f s) (g t) := (show (δ:ℝ)<dist (f s) (g t) from lower).le
  calc
    1=(δ:ℝ)⁻¹*δ := (inv_mul_cancel₀ dp.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr dp.le)

theorem disjoint_displacements_bound
    {f g d e : ℝ → Space} {C k : ℝ≥0}
    (separation : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      1≤C*dist (f s) (g t))
    (db : ∀s∈Icc (0:ℝ) 1,‖d s‖≤k)
    (eb : ∀s∈Icc (0:ℝ) 1,‖e s‖≤k) :
    ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,
      dist (d s) (e t)≤(2*k*C)*dist (f s) (g t) := by
  intro s hs t ht
  have small : dist (d s) (e t)≤2*(k:ℝ) :=
    (dist_le_norm_add_norm (d s) (e t)).trans (by linarith [db s hs,eb t ht])
  have estimate := mul_le_mul_of_nonneg_left (separation s hs t ht)
    (mul_nonneg (show (0:ℝ)≤2 by norm_num) k.property)
  exact small.trans (by simpa only [mul_one,mul_assoc] using! estimate)

end
end Trefoil.GraphMotion
