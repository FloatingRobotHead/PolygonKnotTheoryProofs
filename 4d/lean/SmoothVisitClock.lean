import TailClockMotion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
namespace KnotRemanence.Oriented.PullValue
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- A smooth increasing diffeomorphism of time with strictly positive speed. -/
structure SmoothVisitClock where
  map : ℝ ≃ₜ ℝ
  smooth : ContDiff ℝ ∞ map
  speed : ∀ t, 0 < deriv map t

namespace SmoothVisitClock

def refl : SmoothVisitClock := ⟨Homeomorph.refl _,contDiff_id,fun t => by
  change 0 < deriv id t; simp⟩

theorem increasing (f : SmoothVisitClock) : StrictMono f.map := strictMono_of_deriv_pos f.speed

def symm (f : SmoothVisitClock) : SmoothVisitClock where
  map := f.map.symm
  smooth := f.map.contDiff_symm_deriv (fun t => (f.speed t).ne')
    (fun t => ((f.smooth.differentiable (by simp) t).hasDerivAt)) f.smooth
  speed t := by
    let u := f.map.symm t
    have d := f.map.toOpenPartialHomeomorph.hasDerivAt_symm (a := t) (mem_univ _) (f.speed u).ne'
      ((f.smooth.differentiable (by simp) u).hasDerivAt)
    exact d.deriv ▸ inv_pos.mpr (f.speed u)

def trans (f g : SmoothVisitClock) : SmoothVisitClock where
  map := f.map.trans g.map
  smooth := g.smooth.comp f.smooth
  speed t := by
    have dt := ((g.smooth.differentiable (by simp) (f.map t)).hasDerivAt).comp t
      ((f.smooth.differentiable (by simp) t).hasDerivAt)
    exact dt.deriv ▸ mul_pos (g.speed _) (f.speed _)

private theorem expand {c a b : ℝ} (ca : c<a) (ab : a≤b) :
    ∃ f : SmoothVisitClock, (∀ u, u≤c → f.map u=u) ∧ (∀ u, a≤u → f.map u=u+(b-a)) := by
  let bump := fun u : ℝ => (b-a)*Real.smoothTransition ((u-c)/(a-c))
  let G := fun u : ℝ => u+bump u
  have hsm : ContDiff ℝ ∞ bump := by
    unfold bump; fun_prop
  have smooth : ContDiff ℝ ∞ G := contDiff_id.add hsm
  have mono : Monotone bump := by
    intro u v uv
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub_right uv _) (sub_nonneg.mpr ca.le))) (sub_nonneg.mpr ab)
  have speed (t) : 0 < deriv G t := by
    have eq := ((hasDerivAt_id t).add ((hsm.differentiable (by simp) t).hasDerivAt)).deriv
    change deriv G t=1+deriv bump t at eq
    rw [eq]
    linarith [mono.deriv_nonneg (x:=t)]
  have fixed (u) (hu : u≤c) : G u=u := by
    simp [G,bump,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hu) (sub_nonneg.mpr ca.le))]
  have tail (u) (hu : a≤u) : G u=u+(b-a) := by
    simp [G,bump,Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr ca)).mpr
      (sub_le_sub_right hu _))]
  have onto : Function.Surjective G := by
    intro y
    let l := min c y; let r := max a y
    have hl : l ≤ y := min_le_right ..; have hr : y ≤ r := le_max_right ..
    obtain ⟨z,_,eq⟩ := intermediate_value_Icc (hl.trans hr) smooth.continuous.continuousOn
      (show y ∈ Icc (G l) (G r) by rw [fixed _ (min_le_left ..),tail _ (le_max_left ..)]; exact ⟨hl,by linarith⟩)
    exact ⟨z,eq⟩
  let f := ((strictMono_of_deriv_pos speed).orderIsoOfSurjective G onto).toHomeomorph
  exact ⟨⟨f,smooth,speed⟩,fixed,tail⟩

private theorem shift {c a b : ℝ} (ca : c<a) (cb : c<b) :
    ∃ f : SmoothVisitClock, (∀ u, u≤c → f.map u=u) ∧ (∀ u, a≤u → f.map u=u+(b-a)) := by
  rcases le_total a b with h|h
  · exact expand ca h
  · obtain ⟨g,left,right⟩ := expand cb h
    refine ⟨g.symm,fun u hu => g.map.injective (by change g.map (g.map.symm u)=g.map u; rw [g.map.apply_symm_apply,left u hu]),?_⟩
    intro u hu
    apply g.map.injective
    change g.map (g.map.symm u)=g.map (u+(b-a))
    rw [g.map.apply_symm_apply,right _ (by linarith)]; ring

private theorem ordered_clock_germs {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    ∃ (e : SmoothVisitClock) (q : ℝ), StrictMono e.map ∧
      (∀ j, ∀ᶠ u in 𝓝 (x j), e.map u = y j + (u-x j)) ∧
      ∀ u, (∀ i, x i ≤ u) → e.map u = u+q := by
  induction n with
  | zero =>
    exact ⟨refl,0,strictMono_id,fun i => Fin.elim0 i,fun _ _ => (add_zero _).symm⟩
  | succ n ih =>
    obtain ⟨e,q,he,germs,tail⟩ := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      (hx.comp Fin.strictMono_castSucc) (hy.comp Fin.strictMono_castSucc)
    let l := Fin.last n
    let a := e.map (x l)
    let b := y l
    have below (j : Fin n) : x j.castSucc < x l := hx (Fin.castSucc_lt_last j)
    have old (j : Fin n) : e.map (x j.castSucc) = y j.castSucc := by simpa using (germs j).self_of_nhds
    obtain ⟨m,ma,mb,mc⟩ : ∃ m : ℝ, m<a ∧ m<b ∧ ∀ j : Fin n, y j.castSucc ≤ m := by
      cases n with
      | zero => exact ⟨min a b - 1,by linarith [min_le_left a b],by linarith [min_le_right a b],fun j => Fin.elim0 j⟩
      | succ n =>
        let j := Fin.last n
        exact ⟨y j.castSucc,(old j) ▸ he (below j),hy (Fin.castSucc_lt_last j),
          fun i => hy.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))⟩
    obtain ⟨c,mc',cd⟩ := exists_between (lt_min ma mb)
    have ca := cd.trans_le (min_le_left a b)
    have cb := cd.trans_le (min_le_right a b)
    let eps := min (a-c) (b-c)/2
    have epsPos : 0<eps := half_pos (lt_min (sub_pos.mpr ca) (sub_pos.mpr cb))
    have ca' : c<a-eps := by dsimp [eps]; linarith [min_le_left (a-c) (b-c)]
    have cb' : c<b-eps := by dsimp [eps]; linarith [min_le_right (a-c) (b-c)]
    obtain ⟨f,fixed,ftail⟩ := shift ca' cb'
    have valueA : a = x l+q := tail _ (fun i => (below i).le)
    have above : ∀ᶠ u in 𝓝 (x l), ∀ i : Fin n, (x ∘ Fin.castSucc) i ≤ u := by
      apply Filter.eventually_all.mpr
      intro i; filter_upwards [Ioi_mem_nhds (below i)] with u hu using hu.le
    refine ⟨e.trans f,q+(b-a),f.increasing.comp he,?_,?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have event : ∀ᶠ u in 𝓝 (x l), a-eps<e.map u := e.map.continuous.continuousAt
            (Ioi_mem_nhds (show a-eps<e.map (x l) by change a-eps<a;linarith))
        filter_upwards [above,event] with u hu hu'
        change f.map (e.map u) = b + (u-x l)
        rw [show f.map (e.map u)=e.map u+((b-eps)-(a-eps)) from ftail _ hu'.le,tail _ hu,valueA]
        ring
      · have event : ∀ᶠ u in 𝓝 (x i.castSucc), e.map u<c := e.map.continuous.continuousAt
            (Iio_mem_nhds (show e.map (x i.castSucc)<c from (old i) ▸ ((mc i).trans_lt mc')))
        filter_upwards [event,germs i] with u hu hg
        change f.map (e.map u)=_
        rw [fixed _ hu.le]
        exact hg
    · intro u hu
      have hu' : a-eps ≤ e.map u := by have := he.monotone (hu l); change e.map (x l)-eps ≤ e.map u;linarith
      change f.map (e.map u)=_
      rw [show f.map (e.map u)=e.map u+((b-eps)-(a-eps)) from ftail _ hu',tail _ (fun j => hu _)]
      ring

/-- Align ordered marked parameters by an increasing homeomorphism which is
an exact translation near each marked parameter. -/
theorem finite_smooth_visit_clock {J : Type*} [Finite J] (x y : J → ℝ)
    (hx : Function.Injective x) (ord : ∀ i j, x i < x j → y i < y j) :
    ∃ e : SmoothVisitClock, StrictMono e.map ∧ ∀ i, ∀ᶠ u in 𝓝 (x i), e.map u = y i + (u-x i) := by
  classical
  let _ := Fintype.ofFinite J
  let S := Finset.univ.image x
  let g₀ : J → S := fun i => ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have hg : Function.Bijective g₀ := by
    refine ⟨fun _ _ h => hx (congrArg Subtype.val h),?_⟩
    rintro ⟨z,hz⟩; obtain ⟨i,_,he⟩ := Finset.mem_image.mp hz
    exact ⟨i,Subtype.ext he⟩
  let g := Equiv.ofBijective g₀ hg
  let E := S.orderIsoOfFin rfl
  let X : Fin S.card → ℝ := fun i => (E i).val
  let Y : Fin S.card → ℝ := fun i => y (g.symm (E i))
  have hh (z : S) : x (g.symm z) = z.val := congrArg Subtype.val (g.apply_symm_apply z)
  have hX : StrictMono X := fun _ _ hir => E.strictMono hir
  have hY : StrictMono Y := by
    intro i j h; apply ord; rw [hh,hh]; exact hX h
  obtain ⟨e,_,he,hm,_⟩ := ordered_clock_germs X Y hX hY
  refine ⟨e,he,fun i => ?_⟩
  have ev := hm (E.symm (g i))
  dsimp only [X,Y] at ev
  simpa only [E.apply_symm_apply,g.symm_apply_apply,show (g i).val = x i from rfl] using ev

#print axioms finite_smooth_visit_clock
end SmoothVisitClock
end
end KnotRemanence.Oriented.PullValue
