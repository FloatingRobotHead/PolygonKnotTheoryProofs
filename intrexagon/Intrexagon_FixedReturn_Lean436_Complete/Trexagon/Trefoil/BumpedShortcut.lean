import TrexagonCompat
import Trefoil.TwoArcDeformation
import Trefoil.TransverseResolutionSite
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Trefoil.OneHole.Extraction
open Set Filter Metric GraphMetric
open scoped Topology
noncomputable section

structure SourceBumps (K : AnalyticKnot) (a t : ℝ) (n : ℕ) where
  site : Fin n → ℝ
  covers : range site=physicalSites K a t
  injective : Function.Injective site
  chart : ∀ j, ChordHeightSite K a t (site j)
  bump : ∀ j, ContDiffBump (site j)
  localizes : ∀ j, ball (site j) (bump j).rOut ⊆ (chart j).neighborhood ∩ Ioo a t
  upper : ∀ j, site j+(bump j).rOut<t
  room : Fin n → Set Space
  openRoom : ∀ j, IsOpen (room j)
  disjoint : Pairwise (fun i j => Disjoint (room i) (room j))
  radius : Fin n → ℝ
  positive : ∀ j, 0<radius j
  buffer : ∀ j, ball (K.curve (site j)) (2*radius j) ⊆ room j
  source_inside : ∀ j, MapsTo K.curve (ball (site j) (bump j).rOut)
    (ball (K.curve (site j)) (radius j))

namespace SourceBumps
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ} (D : SourceBumps K a t n)

noncomputable def bent (b : Fin n → ℝ) (u : ℝ) : Space :=
  K.curve u + ∑ j, (b j * D.bump j u) • (D.chart j).normal

@[simp] theorem bent_zero (u : ℝ) : D.bent 0 u=K.curve u := by simp [bent]

theorem source_room {j : Fin n} {u : ℝ} (inside : u∈ball (D.site j) (D.bump j).rOut) :
    K.curve u∈D.room j := D.buffer j
      (ball_subset_ball (by linarith [D.positive j]) (D.source_inside j inside))

theorem bent_on (b : Fin n → ℝ) {j : Fin n} {u : ℝ}
    (inside : u∈ball (D.site j) (D.bump j).rOut) :
    D.bent b u = K.curve u+(b j * D.bump j u) • (D.chart j).normal := by
  unfold bent
  rw [Finset.sum_eq_single j]
  · intro k _ ne
    have off : u∉ball (D.site k) (D.bump k).rOut := fun h =>
      disjoint_left.mp (D.disjoint ne) (D.source_room h) (D.source_room inside)
    rw [(D.bump k).zero_of_le_dist (not_lt.mp off),mul_zero,zero_smul]
  · simp

theorem bent_off (b : Fin n → ℝ) {u : ℝ}
    (off : ∀ j, u∉ball (D.site j) (D.bump j).rOut) : D.bent b u=K.curve u := by
  simp [bent,fun j => (D.bump j).zero_of_le_dist (not_lt.mp (off j))]

noncomputable def rawArc (q : ℝ × (Fin n → ℝ)) (which : Bool) (s : ℝ) : Space :=
  if which then edge (D.bent q.2 a) (D.bent q.2 q.1) s else D.bent q.2 (a+s*(q.1-a))

private theorem smooth_bent : ContDiff ℝ 2 (fun q : (Fin n → ℝ) × ℝ => D.bent q.1 q.2) := by
  have ck := K.analytic.contDiff (n:=2)
  have bumps (i : Fin n) : ContDiff ℝ 2 (D.bump i : ℝ → ℝ) := (D.bump i).contDiff
  unfold bent
  apply ContDiff.add (ck.comp contDiff_snd)
  apply ContDiff.sum
  intro j _
  have coord : ContDiff ℝ 2 (fun q : (Fin n → ℝ) × ℝ => q.1 j) := by fun_prop
  exact (coord.mul ((bumps j).comp contDiff_snd)).smul contDiff_const

private theorem smooth_arc (which : Bool) :
    ContDiff ℝ 2 (fun z : (ℝ × (Fin n → ℝ)) × ℝ => D.rawArc z.1 which z.2) := by
  have cv := D.smooth_bent
  have c {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (b : X → Fin n → ℝ) (u : X → ℝ) (cb : ContDiff ℝ 2 b) (cu : ContDiff ℝ 2 u) :
      ContDiff ℝ 2 (fun x => D.bent (b x) (u x)) := by
    have hx : ContDiff ℝ 2 (fun x : X => (b x,u x)) := cb.prodMk cu
    have hc := cv.comp hx
    exact hc
  cases which <;> simp only [rawArc,Bool.false_eq_true,if_false,if_true,edge] <;> fun_prop (disch := apply c <;> fun_prop)

noncomputable def family : TwoArcFamily (ℝ × (Fin n → ℝ)) where
  arc := D.rawArc
  slope := fun q which s => fderiv ℝ (fun z : (ℝ × (Fin n → ℝ)) × ℝ => D.rawArc z.1 which z.2) (q,s) (0,1)
  values := fun which => (D.smooth_arc which).continuous
  slopes := fun which => ((D.smooth_arc which).continuous_fderiv (by norm_num)).clm_apply continuous_const
  derivative := by
    intro q which s
    have outer := D.smooth_arc which
    have outerD := outer.contDiffAt.hasStrictFDerivAt_fderiv (x:=(q,s)) (by norm_num)
    exact outerD.comp_hasStrictDerivAt s ((hasStrictDerivAt_const s q).prodMk (hasStrictDerivAt_id s))
  joined := by
    rintro q s (rfl|rfl) <;> simp [rawArc,edge]

theorem trace_at_zero {s : ℝ} (as' : a<s) : D.family.trace (s,0) = shortcut K a s := by
  have param : range (fun u : Time => a+(u:ℝ)*(s-a))=Icc a s := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩; change a ≤ a+u.val*(s-a) ∧ a+u.val*(s-a) ≤ s; constructor <;> nlinarith [u.property.1,u.property.2,mul_nonneg u.property.1 (sub_nonneg.mpr as'.le),mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr as'.le)]
    · intro hx
      refine ⟨⟨(x-a)/(s-a),div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr as'.le),
        (div_le_one (sub_pos.mpr as')).mpr (by linarith [hx.2])⟩,?_⟩
      change a+((x-a)/(s-a))*(s-a)=x
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr as'.ne')]; ring
  have source : range (fun u : Time => K.curve (a+(u:ℝ)*(s-a)))=K.curve '' Icc a s := by
    rw [←param,←range_comp]; rfl
  have chord : range (fun u : Time => edge (K.curve a) (K.curve s) u) = edge (K.curve s) (K.curve a) '' Icc 0 1 := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨1-(u:ℝ),⟨sub_nonneg.mpr u.property.2,by linarith [u.property.1]⟩,?_⟩
      unfold edge; module
    · rintro ⟨v,hv,rfl⟩
      refine ⟨⟨1-v,sub_nonneg.mpr hv.2,by linarith [hv.1]⟩,?_⟩
      unfold edge; module
  change (⋃ b : Bool, range (fun u : Time => D.rawArc (s,0) b u))=_
  have both (g : Bool → Set Space) : (⋃ b, g b)=g false∪g true := by
    ext x; simp only [mem_iUnion,mem_union]; constructor
    · rintro ⟨b,mem⟩; cases b <;> tauto
    · exact fun h => h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  rw [both]; simp [rawArc,source,chord,shortcut]

end SourceBumps
end
end Trefoil.OneHole.Extraction
