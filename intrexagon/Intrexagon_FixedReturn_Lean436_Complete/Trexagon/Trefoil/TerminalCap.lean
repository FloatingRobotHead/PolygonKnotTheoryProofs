import TrexagonCompat
import Trefoil.StartingCap
import Trefoil.ArcReplacement

namespace Trefoil.Cap
open Set Filter Metric
open scoped Topology

theorem distinct_anchor (K : AnalyticKnot) {a u : ℝ} (ha : a ∈ Ico 0 1)
    (hu : u ∈ Ioo a (a+1)) : K.curve u ≠ K.curve a := by
  intro eq
  by_cases h : u<1
  · exact hu.1.ne' (K.embedded ⟨ha.1.trans hu.1.le,h⟩ ha eq)
  · have e : K.curve (u-1) = K.curve a := by rw [←K.periodic (u-1),sub_add_cancel]; exact eq
    have := K.embedded (show u-1 ∈ Ico 0 1 from ⟨by linarith, by linarith [ha.2,hu.2]⟩) ha e
    linarith [hu.2]

theorem all_terminal_caps (K : AnalyticKnot) {a : ℝ} (ha : a ∈ Ico 0 1) :
    ∃ b<a+1, ∀ t ∈ Ioo b (a+1), t ∈ Ioo a (a+1) ∧ ¬contact K a t ∧
      AmbientIsotopic (range K.curve) (shortcut K a t) := by
  have coord : ∃ j, deriv K.curve a j ≠ 0 := by
    by_contra! h
    exact K.regular a (by ext j; exact h j)
  obtain ⟨j,v⟩ := coord
  let w := deriv K.curve a j
  let x (s : ℝ) : ℝ := w*K.curve s j
  have X (s) : AnalyticAt ℝ x s := analyticAt_const.mul (K.coordAt j s)
  have xp : 0<deriv x a := by
    rw [show deriv x a=w*deriv (fun s => K.curve s j) a from
      ((K.coordAt j a).differentiableAt.hasDerivAt.const_mul w).deriv,coordinate_velocity]
    exact mul_self_pos.mpr v
  have cx : Continuous K.curve := continuous_iff_continuousAt.mpr fun s => (K.analytic s trivial).continuousAt
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (continuousAt_const.eventually_lt (X a).deriv.continuousAt xp)
  let R := min (r/2) (1/4)
  have Rpos : 0<R := lt_min (by linarith) (by norm_num)
  have Rr : R<r := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have Rs : R≤1/4 := min_le_right ..
  have mono : StrictMonoOn x (Icc (a-R) (a+R)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (fun s _ => (X s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    apply H; rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2]
  let J := Icc (a+R) (a+1-R)
  have comp : IsCompact (K.curve '' J) := isCompact_Icc.image cx
  have outside : K.curve a ∈ (K.curve '' J)ᶜ := by
    rintro ⟨u,hu,eq⟩
    exact distinct_anchor K ha ⟨by linarith [hu.1],by linarith [hu.2]⟩ eq
  obtain ⟨ρ,hρ,ballFree⟩ := Metric.mem_nhds_iff.mp (comp.isClosed.isOpen_compl.mem_nhds outside)
  let p : Space →L[ℝ] ℝ := w • EuclideanSpace.proj j
  let ε := ρ/3
  have epos : 0<ε := by dsimp [ε]; positivity
  have near : ∀ᶠ s in 𝓝 (a+1), K.curve s ∈ ball (K.curve a) (ε/4) := by
    rw [←K.periodic a]; exact cx.continuousAt.eventually (ball_mem_nhds _ (show 0<ε/4 from div_pos epos (by norm_num)))
  obtain ⟨δ,hδ,close⟩ := Metric.mem_nhds_iff.mp near
  let d := min δ R
  have hd : 0<d := lt_min hδ Rpos
  have dr : d≤R := min_le_right ..
  have dd : d≤δ := min_le_left ..
  refine ⟨a+1-d,by linarith,?_⟩
  intro t ht
  have ta : a<t := by linarith [ht.1]
  have per (v : ℝ) : x (v-1)=x v := by simp [x,show K.curve (v-1)=K.curve v by simpa using! (K.periodic (v-1)).symm]
  have window (u) (hu : u ∈ Icc t (a+1)) : u-1 ∈ Icc (a-R) (a+R) := by
    constructor <;> linarith [ht.1,hu.1,hu.2]
  have inc : StrictMonoOn (p ∘ K.curve) (Icc t (a+1)) := by
    intro u hu v hv lt
    change x u<x v; rw [←per u,←per v]
    exact mono (window _ hu) (window _ hv) (sub_lt_sub_right lt _)
  let S := K.curve '' Icc a t
  have localArc : ∀ u ∈ Icc t (a+1), K.curve u ∈ closedBall (K.curve a) (ε/4) := by
    intro u hu
    rw [mem_closedBall]; apply le_of_lt
    apply close
    rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,ht.1]
  have safe : ∀ z ∈ S, 2*ε≤dist z (K.curve a) ∨ p z≤p (K.curve t) ∨ p (K.curve (a+1))≤p z := by
    rintro _ ⟨u,hu,rfl⟩
    by_cases early : u ≤ a+R
    · right;right
      change x (a+1) ≤ x u
      rw [show x (a+1)=x a by simp [x,K.periodic a]]
      exact mono.monotoneOn ⟨by linarith,by linarith⟩ ⟨by linarith [hu.1],early⟩ hu.1
    by_cases late : a+1-R ≤ u
    · right;left
      change x u ≤ x t; rw [←per u,←per t]
      exact mono.monotoneOn ⟨by linarith,by linarith [hu.2,ht.2]⟩
        (window _ (left_mem_Icc.mpr ht.2.le)) (sub_le_sub_right hu.2 _)
    · left
      have far : ρ ≤ dist (K.curve u) (K.curve a) := by
        apply le_of_not_gt
        intro hnear
        exact ballFree (show K.curve u ∈ ball (K.curve a) ρ from hnear)
          ⟨u,⟨le_of_not_ge early,le_of_not_ge late⟩,rfl⟩
      dsimp [ε];linarith
  have H := replace_graph K.curve cx ht.2 p inc (K.curve a) ε epos localArc S safe
  have entire : S ∪ K.curve '' Icc t (a+1) = range K.curve := by
    ext y; constructor
    · rintro (⟨u,_,rfl⟩|⟨u,_,rfl⟩) <;> exact ⟨u,rfl⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,hv,eq⟩ := K.periodic.exists_mem_Ico zero_lt_one u a
      rcases le_total v t with h|h
      · exact Or.inl ⟨v,⟨hv.1,h⟩,eq.symm⟩
      · exact Or.inr ⟨v,⟨h,hv.2.le⟩,eq.symm⟩
  refine ⟨⟨ta,ht.2⟩,?_,by rwa [entire,K.periodic a] at H⟩
  rintro ⟨u,hu,s,hs,eq⟩
  have order := inc (left_mem_Icc.mpr ht.2.le) (right_mem_Icc.mpr ht.2.le) ht.2
  change p (K.curve t)<p (K.curve (a+1)) at order
  rw [K.periodic a] at order
  have P := congrArg p eq
  simp only [edge,map_add,map_smul,smul_eq_mul] at P
  rcases safe _ ⟨u,⟨hu.1.le,hu.2.le⟩,rfl⟩ with far|left|right
  · have A := localArc (a+1) (right_mem_Icc.mpr ht.2.le)
    rw [K.periodic a] at A
    have D := convex_closedBall _ _ A (localArc t (left_mem_Icc.mpr ht.2.le))
      (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel ..)
    have distU : dist (K.curve u) (K.curve a) ≤ ε/4 := eq ▸ D
    linarith
  · nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr order)]
  · rw [K.periodic a] at right
    nlinarith [mul_pos hs.1 (sub_pos.mpr order)]

theorem terminal_regular_time (K : AnalyticKnot) (hk : ¬IsUnknot (range K.curve)) {a : ℝ}
    (ha : a ∈ Ico 0 1) : (regularTimes K a False).Nonempty := by
  obtain ⟨b,lt,h⟩ := all_terminal_caps K ha
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr lt
  obtain ⟨m,no,iso⟩ := h t ht
  exact ⟨t,m,no,iff_false_intro (fun trivialK => hk (iso.trans trivialK))⟩

end Trefoil.Cap
