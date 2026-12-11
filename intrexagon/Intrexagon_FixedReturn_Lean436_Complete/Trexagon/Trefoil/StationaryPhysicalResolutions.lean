import TrexagonCompat
import Trefoil.ResolvedShortcutChambers
import Trefoil.StationaryBumpSites
import Trefoil.TwoArcCircle

namespace Trefoil.OneHole.Extraction
open Set Filter Metric GraphMetric Topology
open scoped Topology
noncomputable section

namespace SourceBumps
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ} (D : SourceBumps K a t n)

noncomputable def actualAmplitudes (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) :=
  (p.1,fun j => p.2 j+(D.chart j).height p.1)

theorem continuous_amplitudes : Continuous D.actualAmplitudes :=
  continuous_fst.prodMk (continuous_pi fun j => ((continuous_apply j).comp continuous_snd).add
    ((D.chart j).continuous_height.comp continuous_fst))

@[simp] theorem central_amplitudes (v : Fin n → ℝ) : D.actualAmplitudes (t,v)=(t,v) := by
  simp [actualAmplitudes,fun j => (D.chart j).height_at]

noncomputable def corner (ρ : ℝ) (bits : Fin n → Bool) : Fin n → ℝ := fun j => if bits j then ρ else -ρ

noncomputable def resolve (ρ : ℝ) (bits : Fin n → Bool) := D.family.trace (t,corner ρ bits)

noncomputable def physicalBits (s : ℝ) : Fin n → Bool := fun j => decide (0 < -(D.chart j).height s)

theorem bent_within_room (b : Fin n → ℝ) {j : Fin n} {u : ℝ}
    (inside : u ∈ ball (D.site j) (D.bump j).rOut)
    (small : |b j| *‖(D.chart j).normal‖<D.radius j) : D.bent b u∈D.room j := by
  apply D.buffer j
  change dist (D.bent b u) (K.curve (D.site j)) < 2*D.radius j
  have d1 := D.source_inside j inside
  have d2 : dist (D.bent b u) (K.curve u) ≤ |b j| *‖(D.chart j).normal‖ := by
    rw [D.bent_on b inside,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (D.bump j).nonneg]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (D.bump j).le_one) (norm_nonneg _)
  exact (dist_triangle (D.bent b u) (K.curve u) (K.curve (D.site j))).trans_lt (by
    change dist (K.curve u) (K.curve (D.site j))<D.radius j at d1
    linarith)

theorem chamber_box (turn : t∈Ioo a (a+1))
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (terminal : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (actual : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s) :
    ∃ d>0, ∀ s : ℝ, dist s t<d → ∀ z : Fin n → ℝ, (∀ j, |z j|<d) →
      let p := D.actualAmplitudes (s,z)
      D.family.regularEdges p ∧ (∀ j, |p.2 j| *‖(D.chart j).normal‖<D.radius j) ∧
      (D.clear s p.2 ↔ ∀ j, z j≠0) ∧
      ((∀ j, z j≠0) → D.family.onlyJoins p) := by
  let base : ℝ × (Fin n → ℝ) := (t,0)
  have reg := D.regular_near turn anchor terminal
  have scaled : ∀ᶠ q in 𝓝 base, D.family.regularEdges (D.actualAmplitudes q) :=
    D.continuous_amplitudes.continuousAt.eventually (by simpa [base] using! reg)
  have magnitude (j : Fin n) : ∀ᶠ q in 𝓝 base, |(D.actualAmplitudes q).2 j| *‖(D.chart j).normal‖<D.radius j := by
    have cv := ((continuous_apply j).comp D.continuous_amplitudes.snd).abs.mul
      (continuous_const (y:=‖(D.chart j).normal‖))
    exact cv.continuousAt.eventually_lt continuousAt_const (by simpa [base] using! D.positive j)
  have time (P : ℝ → Prop) (near : ∀ᶠ s in 𝓝 t, P s) : ∀ᶠ q in 𝓝 base, P q.1 :=
    continuous_fst.continuousAt.eventually near
  have all := scaled.and ((Filter.eventually_all.mpr magnitude).and
    ((time _ (D.clear_iff_avoid_heights actual)).and ((time _ D.endpoints_fixed).and
    (time _ (Ioi_mem_nhds turn.1)))))
  obtain ⟨d,dp,valid⟩ := Metric.mem_nhds_iff.mp all
  refine ⟨d,dp,?_⟩
  intro s small z bound
  have inBall : (s,z)∈ball base d := by
    change max (dist s t) (dist z 0)<d
    exact max_lt small ((dist_pi_lt_iff dp).mpr fun j => by simpa [Real.dist_eq] using! bound j)
  obtain ⟨regular,mag,wall,ends,order⟩ := valid inBall
  have iff : D.clear s (D.actualAmplitudes (s,z)).2 ↔ ∀ j, z j≠0 := by
    rw [wall]; simp only [actualAmplitudes,ne_eq,add_eq_right]
  exact ⟨regular,mag,iff,fun ok => D.joins_of_clear order (ends _) regular.2.1 (iff.mpr ok)⟩

private theorem interpolate (x y u : ℝ) (hu : u∈Icc (0:ℝ) 1) {d : ℝ}
    (hx : |x|<d) (hy : |y|<d) : |(1-u)*x+u*y|<d := by
  obtain ⟨lx,ux⟩ := abs_lt.mp hx
  obtain ⟨ly,uy⟩ := abs_lt.mp hy
  rw [abs_lt]
  rcases eq_or_lt_of_le hu.2 with eq|lt
  · subst u; simpa using! abs_lt.mp hy
  · constructor <;> nlinarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr ux),
      mul_pos (sub_pos.mpr lt) (sub_pos.mpr lx),mul_nonneg hu.1 (sub_nonneg.mpr uy.le),
      mul_nonneg hu.1 (sub_nonneg.mpr ly.le)]

theorem physical_resolution_below {bound : ℝ} (bp : 0<bound) (turn : t∈Ioo a (a+1))
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (terminal : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (actual : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s) :
    ∃ ρ>0, ρ<bound ∧
      (∀ bits, ∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧ range f=D.resolve ρ bits) ∧
      (∀ bits j u, u∈ball (D.site j) (D.bump j).rOut → D.bent (corner ρ bits) u∈D.room j) ∧
      (∀ b : Fin n → ℝ, (∀ j, |b j|≤ρ) → (D.clear t b ↔ ∀ j, b j≠0)) ∧
      ∀ᶠ s in 𝓝 t, s≠t → AmbientIsotopic (shortcut K a s) (D.resolve ρ (D.physicalBits s)) := by
  obtain ⟨d,dp,box⟩ := D.chamber_box turn anchor terminal actual
  let ρ := min d bound/2
  have mp := lt_min dp bp
  have rp : 0<ρ := half_pos mp
  have rd : ρ<d := (half_lt_self mp).trans_le (min_le_left ..)
  have limit : ρ<bound := (half_lt_self mp).trans_le (min_le_right ..)
  have mag (bits : Fin n → Bool) (j) : |corner ρ bits j|=ρ := by
    cases h : bits j <;> simp [corner,h,abs_of_pos rp]
  have nz (bits : Fin n → Bool) (j) : corner ρ bits j ≠ 0 := by
    intro zero; exact rp.ne' (by simpa [zero] using! (mag bits j).symm)
  have use (bits) := box t (by simpa using! dp) (corner ρ bits) (fun j => (mag bits j).trans_lt rd)
  simp only [central_amplitudes] at use
  refine ⟨ρ,rp,limit,fun bits => D.family.embedded_circle (use bits).1.2.1 ((use bits).2.2.2 (nz bits)),
    fun bits j u inside => D.bent_within_room _ inside ((use bits).2.1 j),?_,?_⟩
  · intro b bound
    simpa only [central_amplitudes] using! (box t (by simpa using! dp) b (fun j => (bound j).trans_lt rd)).2.2.1
  have heights (j : Fin n) : ∀ᶠ s in 𝓝 t, |(D.chart j).height s|<d :=
    (D.chart j).continuous_height.abs.continuousAt.eventually_lt continuousAt_const (by simpa [(D.chart j).height_at] using! dp)
  filter_upwards [ball_mem_nhds t dp,Filter.eventually_all.mpr heights,
    D.clear_iff_avoid_heights actual,actual,Ioi_mem_nhds turn.1] with s near small walls clean order
  intro away
  have clear0 : D.clear s 0 := by
    intro u hu w hw; rw [D.bent_zero]
    exact fun eq => clean away ⟨u,hu,w,hw,eq⟩
  let start (j : Fin n) := -(D.chart j).height s
  let finish := corner ρ (D.physicalBits s)
  have startN (j : Fin n) : start j≠0 := neg_ne_zero.mpr ((walls 0).mp clear0 j).symm
  have sign (j : Fin n) : (0<start j ∧ 0<finish j) ∨ (start j<0 ∧ finish j<0) := by
    by_cases h : 0<start j
    · exact .inl ⟨h,by simpa [finish,corner,physicalBits,←show start j= -_ from rfl,h] using! rp⟩
    · exact .inr ⟨lt_of_le_of_ne (le_of_not_gt h) (startN j),by
        simpa [finish,corner,physicalBits,←show start j= -_ from rfl,h] using! neg_lt_zero.mpr rp⟩
  let path (u : ℝ) : ℝ × (Fin n → ℝ) :=
    ((1-u)*s+u*t,fun j => (1-u)*start j+u*finish j)
  have cv : Continuous path := by unfold path; fun_prop
  let knot (u : ℝ) := D.family.trace (D.actualAmplitudes (path u))
  have motion (u : ℝ) (hu : u∈Icc (0:ℝ) 1) : ∀ᶠ v in 𝓝 u, AmbientIsotopic (knot u) (knot v) := by
    have st : dist (path u).1 t<d := by
      rw [Real.dist_eq]
      change |(1-u)*s+u*t-t|<d
      rw [show (1-u)*s+u*t-t=(1-u)*(s-t)+u*0 by ring]
      exact interpolate _ _ _ hu (by simpa [Real.dist_eq] using! near) (by simpa using! dp)
    have inside (j : Fin n) : |(path u).2 j|<d := interpolate _ _ _ hu
      (by simpa [start] using! small j) ((mag _ j).trans_lt rd)
    have off (j : Fin n) : (path u).2 j≠0 := by
      change (1-u)*start j+u*finish j ≠ 0
      rcases eq_or_lt_of_le hu.2 with eq|lt
      · subst u; simpa using! nz (D.physicalBits s) j
      · rcases sign j with pos|neg
        · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) pos.1) (mul_nonneg hu.1 pos.2.le)).ne'
        · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr lt) neg.1) (mul_nonpos_of_nonneg_of_nonpos hu.1 neg.2.le)).ne
    have regular := box (path u).1 st (path u).2 inside
    exact (D.continuous_amplitudes.comp cv).continuousAt.eventually
      (D.family.local_motion regular.1 (regular.2.2.2 off))
  have isotopy := family_motion_on_connected knot isPreconnected_Icc motion
    (left_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)) (right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1))
  have pathStart : D.actualAmplitudes (path 0)=(s,0) := by simp [path,actualAmplitudes,start]; rfl
  have pathEnd : D.actualAmplitudes (path 1)=(t,finish) := by simp [path,actualAmplitudes,fun j => (D.chart j).height_at]
  change AmbientIsotopic (D.family.trace (D.actualAmplitudes (path 0))) (D.family.trace (D.actualAmplitudes (path 1))) at isotopy
  rw [pathStart,pathEnd,D.trace_at_zero order] at isotopy
  exact isotopy

theorem physical_resolution (turn : t∈Ioo a (a+1))
    (anchor : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve a])
    (terminal : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t])
    (actual : ∀ᶠ s in 𝓝 t, s≠t → ¬contact K a s) :
    ∃ ρ>0,
      (∀ bits, ∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧ range f=D.resolve ρ bits) ∧
      (∀ bits j u, u∈ball (D.site j) (D.bump j).rOut → D.bent (corner ρ bits) u∈D.room j) ∧
      (∀ b : Fin n → ℝ, (∀ j, |b j|≤ρ) → (D.clear t b ↔ ∀ j, b j≠0)) ∧
      ∀ᶠ s in 𝓝 t, s≠t → AmbientIsotopic (shortcut K a s) (D.resolve ρ (D.physicalBits s)) := by
  obtain ⟨ρ,pos,_,data⟩ := D.physical_resolution_below one_pos turn anchor terminal actual
  exact ⟨ρ,pos,data⟩

end SourceBumps
end
end Trefoil.OneHole.Extraction
