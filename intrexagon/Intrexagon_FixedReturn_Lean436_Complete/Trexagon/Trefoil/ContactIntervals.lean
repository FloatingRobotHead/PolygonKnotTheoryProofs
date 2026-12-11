import TrexagonCompat
import Trefoil.ContactBoundary
import Trefoil.AnalyticBranches

namespace Trefoil
open Set Filter Metric
open scoped Topology

private theorem interval_in_image {B : ℝ → ℝ} {C : Set ℝ} (A : AnalyticAt ℝ B 0)
    (hits : ∀ᶠ r in 𝓝 (0:ℝ), B r∈C) (moves : ∀ᶠ r in 𝓝[≠] (0:ℝ), B r≠B 0) :
    (interior C).Nonempty := by
  obtain ⟨R,pos,ok⟩ := Metric.mem_nhds_iff.mp (hits.and A.eventually_analyticAt)
  have near : ∀ᶠ r in 𝓝[>] (0:ℝ), r∈ball 0 R := mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ pos)
  have right : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) := nhdsWithin_mono _ (fun _ h => (show (0:ℝ)<_ from h).ne')
  obtain ⟨r,ne,inside,positive⟩ := ((moves.filter_mono right).and
    (near.and self_mem_nhdsWithin)).exists
  have hr : 0<r := positive
  have sub : Icc 0 r ⊆ ball 0 R := by
    intro s hs;rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hs.1]
    exact hs.2.trans_lt (by simpa [mem_ball,Real.dist_eq,abs_of_pos hr] using! inside)
  have cont : ContinuousOn B (Icc 0 r) := fun s h => (ok (sub h)).2.continuousAt.continuousWithinAt
  have contained : B '' Icc 0 r ⊆ C := by rintro _ ⟨s,h,rfl⟩; exact (ok (sub h)).1
  rcases lt_or_gt_of_ne ne with less|more
  · exact (nonempty_Ioo.mpr less).mono (interior_maximal
      ((Ioo_subset_Icc_self.trans (intermediate_value_Icc' hr.le cont)).trans contained) isOpen_Ioo)
  · exact (nonempty_Ioo.mpr more).mono (interior_maximal
      ((Ioo_subset_Icc_self.trans (intermediate_value_Icc hr.le cont)).trans contained) isOpen_Ioo)

private theorem angular_coordinate_changes (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a b : ℝ} {i j : Fin 3} (diff : j≠i) (D : K.curve b i-K.curve a i≠0) :
    let f (s : ℝ) := (K.curve s j-K.curve a j)/(K.curve s i-K.curve a i)
    ¬∀ᶠ s in 𝓝 b, f s=f b := by
  dsimp only
  let d (s : ℝ) (k : Fin 3) := K.curve s k-K.curve a k
  let c := d b j/d b i
  let N := EuclideanSpace.proj (𝕜 := ℝ) j - c • EuclideanSpace.proj i
  intro flat
  apply np
  have eq : (fun s => N (K.curve s-K.curve a)) =ᶠ[𝓝 b] fun _ => 0 := by
    filter_upwards [flat,((K.coordAt i b).sub analyticAt_const).continuousAt.eventually_ne D] with s H ne
    change d s j-c*d s i=0
    exact sub_eq_zero.mpr ((div_eq_iff ne).mp H)
  have A : AnalyticOnNhd ℝ (fun s => N (K.curve s-K.curve a)) univ := fun s _ => radial_analytic K a s N
  have global := A.eq_of_eventuallyEq (show AnalyticOnNhd ℝ (fun _ : ℝ => (0:ℝ)) univ from fun _ _ => analyticAt_const) eq
  refine ⟨N,?_,?_⟩
  · intro zero
    have E := congrArg (fun F : Space →L[ℝ] ℝ => F (EuclideanSpace.single j 1)) zero
    simp [N,PiLp.single_apply,diff,Ne.symm diff] at E
  · have all (s : ℝ) : N (K.curve s)=N (K.curve a) :=
      sub_eq_zero.mp (by simpa only [map_sub] using! congrFun global s)
    exact fun s => (all s).trans (all 0).symm

theorem interval_of_accumulating_incidence (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {a b u z : ℝ} (ha : a ∈ Ico 0 1) (hb : b ∈ Ioo a (a+1)) (hu : u ∈ Ioo a b)
    (hz : z ∈ Ioo (0:ℝ) 1) (E : K.curve u=edge (K.curve a) (K.curve b) z)
    (cl : (!₂[b,u,z] : Space) ∈ closure {p : Space | p 0≠b ∧
      K.curve (p 1)=edge (K.curve a) (K.curve (p 0)) (p 2)}) :
    (interior {t ∈ Ioo a (a+1) | contact K a t}).Nonempty := by
  let d (s : ℝ) (k : Fin 3) := K.curve s k-K.curve a k
  have A (s : ℝ) (k : Fin 3) : AnalyticAt ℝ (fun t => d t k) s := (K.coordAt k s).sub analyticAt_const
  obtain ⟨i,I⟩ : ∃ i, d b i≠0 := by
    by_contra! H;exact Cap.distinct_anchor K ha hb (by ext k;exact sub_eq_zero.mp (H k))
  obtain ⟨j,ji⟩ : ∃ j : Fin 3,j≠i := exists_ne i
  let V (s : ℝ) := (d s i)⁻¹ • (K.curve s-K.curve a)
  let f (s : ℝ) := d s j/d s i
  have av (s) (h : d s i≠0) : AnalyticAt ℝ V s :=
    ((A s i).fun_inv h).fun_smul ((K.analytic s trivial).sub analyticAt_const)
  have af (s) (h : d s i≠0) : AnalyticAt ℝ f s := (A s j).div (A s i) h
  have ray {s t k : ℝ} (H : K.curve s=edge (K.curve a) (K.curve t) k) :
      K.curve s-K.curve a=k • (K.curve t-K.curve a) := by rw [H];unfold edge;module
  have proj {s t k : ℝ} (H : K.curve s=edge (K.curve a) (K.curve t) k) (l : Fin 3) :
      d s l=k*d t l := congrArg (fun v : Space => v l) (ray H)
  have matchV {s t k : ℝ} (H : K.curve s=edge (K.curve a) (K.curve t) k) (hk : k≠0) :
      V s=V t := by dsimp [V];rw [proj H i,ray H,smul_smul,mul_inv_rev, mul_assoc,inv_mul_cancel₀ hk,mul_one]
  have matchF {s t k : ℝ} (H : K.curve s=edge (K.curve a) (K.curve t) k) (hk : k≠0) :
      f s=f t := by dsimp [f];rw [proj H j,proj H i,mul_div_mul_left _ _ hk]
  have J : d u i≠0 := (proj E i) ▸ mul_ne_zero hz.1.ne' I
  obtain ⟨X⟩ := power_coordinate_exists (af b I) (angular_coordinate_changes K np ji I)
  obtain ⟨Y⟩ := power_coordinate_exists (af u J) (angular_coordinate_changes K np ji J)
  obtain ⟨p,H,P⟩ := mem_closure_iff_seq_limit.mp cl
  have lim (k : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).continuous.continuousAt.tendsto.comp P)
  have T : Tendsto (fun n => p n 0) atTop (𝓝 b) := lim 0
  have W : Tendsto (fun n => p n 1) atTop (𝓝 u) := lim 1
  have S : Tendsto (fun n => p n 2) atTop (𝓝 z) := lim 2
  have nz := S.eventually (isOpen_ne.mem_nhds hz.1.ne')
  obtain ⟨B,U,b0,u0,aB,aU,moves,matchRay⟩ :=
    analytic_branch_of_coincidences (av b I) (av u J) X Y (matchF E hz.1.ne').symm T W (fun n => (H n).1)
      (nz.mono (fun n e => (matchF (H n).2 e).symm)) (nz.mono (fun n e => (matchV (H n).2 e).symm))
  apply interval_in_image aB _ (by simpa [b0] using! moves)
  let Z (r : ℝ) := d (U r) i / d (B r) i
  have Tb : Tendsto B (𝓝 0) (𝓝 b) := b0 ▸ aB.continuousAt.tendsto
  have Tu : Tendsto U (𝓝 0) (𝓝 u) := u0 ▸ aU.continuousAt.tendsto
  have ratio : Tendsto Z (𝓝 0) (𝓝 z) := by
    have val : d u i / d b i=z := by rw [proj E i];field_simp
    exact val ▸ (((A u i).continuousAt.tendsto.comp Tu).div ((A b i).continuousAt.tendsto.comp Tb) I)
  filter_upwards [matchRay,Tb.eventually (isOpen_Ioo.mem_nhds hb),tendsto_const_nhds.eventually_lt Tu hu.1,
    Tu.eventually_lt Tb hu.2,ratio.eventually (isOpen_Ioo.mem_nhds hz),
    Tb.eventually ((A b i).continuousAt.eventually_ne I),Tu.eventually ((A u i).continuousAt.eventually_ne J)]
    with r M hB lo hi hz' denominator numerator
  refine ⟨hB,U r,⟨lo,hi⟩,Z r,hz',?_⟩
  ext k
  have c := congrArg (fun v : Space => v k) M
  change (d (B r) i)⁻¹*d (B r) k=(d (U r) i)⁻¹*d (U r) k at c
  change K.curve (U r) k=(1-Z r)*K.curve a k+Z r*K.curve (B r) k
  field_simp [denominator,numerator] at c
  dsimp [Z];field_simp [denominator];dsimp [d] at c ⊢;linarith only [c]

theorem generic_finite_iff_empty_interior (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Finite ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad → Exposed K a →
      let C := {t ∈ Ioo a (a+1) | contact K a t}
      C.Finite ↔ interior C=∅ := by
  obtain ⟨bad,finite,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  refine ⟨bad,finite,?_⟩
  intro a ha good support
  let C := {t ∈ Ioo a (a+1) | contact K a t}
  constructor
  · intro fin;exact interior_eq_empty_iff_dense_compl.mpr (fin.countable.dense_compl ℝ)
  · intro empty
    apply Classical.byContradiction
    intro inf
    obtain ⟨l,r,L,R,sub⟩ := compact_contact_window K ha
    obtain ⟨b,hb,acc⟩ := (show C.Infinite from inf).exists_accPt_of_subset_isCompact isCompact_Icc sub
    have I : b ∈ Ioo a (a+1) := ⟨L.trans_le hb.1,lt_of_le_of_lt hb.2 R⟩
    have restricted : b ∈ closure {t ∈ Ioo a (a+1) | t ∈ ({b}ᶜ : Set ℝ) ∧ contact K a t} :=
      mem_closure_iff_frequently.mpr ((accPt_iff_frequently.mp acc).mono (fun _ ⟨ne,i,c⟩ => ⟨i,ne,c⟩))
    obtain ⟨u,hu,z,hz,E,H⟩ | ⟨tan,no⟩ := lift_contact_limit K {b}ᶜ ha support I restricted
    · exact (interval_of_accumulating_incidence K np ha I hu hz E H).ne_empty empty
    · exact no (jets a ha good b I tan)

end Trefoil
