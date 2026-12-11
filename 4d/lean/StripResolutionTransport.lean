import PlacedStripMotion
import PeriodicPull
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Topology
open scoped ContDiff
noncomputable section

private def radial (u : ℝ) := 1-Real.cos (u*(2*Real.pi))

private theorem radial_nonneg (u : ℝ) : 0≤radial u := sub_nonneg.mpr (Real.cos_le_one _)

private theorem radial_strict : StrictMonoOn radial (Icc 0 (1/2)) := by
  intro u hu v hv h
  apply sub_lt_sub_left
  apply Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hu.1 (by positivity)) _ (mul_lt_mul_of_pos_right h (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hv.2 Real.pi_pos.le]

theorem clock_bound (r t : ℝ) : |clock r t| ≤ 1/2 := by
  apply abs_le.mpr
  unfold clock
  constructor <;> linarith [Int.fract_nonneg (t-r+1/2),Int.fract_lt_one (t-r+1/2)]

private theorem radial_clock (r t : ℝ) : radial |clock r t|=radial (t-r) := by
  have even (x : ℝ) : radial |x|=radial x := by
    cases le_total x 0 with
    | inl h => simp [radial,abs_of_nonpos h]
    | inr h => simp [abs_of_nonneg h]
  rw [even]
  unfold clock radial Int.fract
  rw [show (t-r+1/2-↑⌊t-r+1/2⌋-1/2)*(2*Real.pi)=(t-r)*(2*Real.pi)-↑⌊t-r+1/2⌋*(2*Real.pi) by ring,
     Real.cos_sub_int_mul_two_pi]

structure Collar (r ρ ε : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f 1
  inner : ∀ t, |clock r t| ≤ ρ → f t=1
  outer : ∀ t, ε ≤ |clock r t| → f t=0
  bounds : ∀ t, f t ∈ Icc 0 1

theorem collar_exists (r : ℝ) {ρ ε : ℝ} (hr : 0<ρ) (w : ρ<ε) (e : ε≤1/2) :
    Nonempty (Collar r ρ ε) := by
  have i : ρ ∈ Icc 0 (1/2:ℝ) := ⟨hr.le,w.le.trans e⟩
  have o : ε ∈ Icc 0 (1/2:ℝ) := ⟨(hr.trans w).le,e⟩
  have pos := radial_strict (show (0:ℝ)∈Icc 0 (1/2:ℝ) by norm_num) i hr
  have gap := radial_strict i o w
  let β : ContDiffBump (0:ℝ) := ⟨radial ρ, radial ε,by simpa [radial] using pos,gap⟩
  refine ⟨⟨fun t => β (radial (t-r)),β.contDiff.comp (by unfold radial; fun_prop),?_,?_,?_,fun t => ⟨β.nonneg,β.le_one⟩⟩⟩
  · intro t; dsimp only; unfold radial
    rw [show (t+1-r)*(2*Real.pi)=(t-r)*(2*Real.pi)+2*Real.pi by ring,Real.cos_add_two_pi]
  · intro t h
    apply β.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (radial_nonneg _),←radial_clock]
    exact radial_strict.monotoneOn ⟨abs_nonneg _,clock_bound _ _⟩ i h
  · intro t h
    apply β.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (radial_nonneg _),←radial_clock]
    exact radial_strict.monotoneOn o ⟨abs_nonneg _,clock_bound _ _⟩ h

variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

private theorem remote_clock (t : ℝ) : S.curve (E.remote+clock E.remote t)=S.curve t := by
  unfold clock Int.fract
  rw [show E.remote+(t-E.remote+1/2-↑⌊t-E.remote+1/2⌋-1/2)=t-↑⌊t-E.remote+1/2⌋ by ring]
  simpa using S.periodic.sub_int_mul_eq (x:=t) ⌊t-E.remote+1/2⌋

def liftAt (f : ℝ → Plane) (h : ℝ → ℝ) (t : ℝ) : PullSpace := pullPoint (f t).1 (f t).2 (h t)

private theorem collar_outside {ρ u z h : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (uW : |u| ≤ B.width)
    (off : ρ < |u|) :
    pullPoint (B.chart (E.a,u)).1 (B.chart (E.a,u)).2 h ∉ spatial B L ρ '' normalPrism z := by
  rintro ⟨p,hp,eq⟩
  have py := (normal_mem.mp hp).1.2
  have uy : |ρ*(p 1)| ≤ ρ := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.mpr py)
  have inn : (L.f (p 0),ρ*(p 1)) ∈ B.chart.source :=
    B.inside ⟨⟨(L.range_bound _).1.le,(L.range_bound _).2.le⟩,abs_le.mp (uy.trans hw)⟩
  have near : (E.a,u) ∈ B.chart.source := B.inside ⟨⟨by linarith [B.positive],by linarith [E.before,B.positive]⟩,abs_le.mp uW⟩
  have coinc := B.chart.injOn inn near (congrArg pullProjection eq)
  have y : ρ*(p 1)=u := congrArg Prod.snd coinc
  exact off.not_ge (y ▸ uy)

private theorem height_outside {ρ z h : ℝ} (q : Plane) (far : 1 < |h-z|) :
    pullPoint q.1 q.2 h ∉ spatial B L ρ '' normalPrism z := by
  rintro ⟨p,hp,eq⟩
  obtain ⟨lo,hi⟩ := (normal_mem.mp hp).2
  have he : p 2 = h := congrFun eq 2
  exact far.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem transport_profiles {ρ ε z : ℝ} (hr : 0<ρ) (re : ρ<ε) (eh : ε≤1/2) (ew : ε≤B.width) :
    ∃ (β : Collar E.remote ρ ε) (H : AmbientIsotopy PullSpace),
    ∀ (g : ℝ → ℝ), (∀ t, ε ≤ |clock E.remote t| → 1 < |g t-z|) →
      let h := fun t => β.f t*z+(1-β.f t)*g t
      ∀ t, H.homeomorph 1 (liftAt S.curve h t) = liftAt (pulled B L ρ) h t := by
  obtain ⟨β⟩ := collar_exists E.remote hr re eh
  obtain ⟨H,act,fix,_⟩ := placed_motion B L hr (re.le.trans ew) z
  refine ⟨β,H,fun g far t => ?_⟩
  let u := clock E.remote t
  let h := β.f t*z+(1-β.f t)*g t
  have old : S.curve t=B.chart (E.a,u) := (B.left u |>.trans (remote_clock (E:=E) t)).symm
  by_cases inner : |u| ≤ ρ
  · have hz : h=z := by simp [h,β.inner t inner]
    let y := u/ρ
    have yb : |y|≤1 := by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).mpr inner
    have cy : ρ*y=u := by dsimp [y]; field_simp
    have rect : pullProjection (SmoothPull.strand z 0 y) ∈ normalRect := by
      refine ⟨?_,abs_le.mp yb⟩
      norm_num [SmoothPull.strand,pullProjection,pullPoint]
    have start : spatial B L ρ (SmoothPull.strand z 0 y) = liftAt S.curve (fun _ => h) t := by
      have xx : SmoothPull.strand z 0 y 0 = -(1/16) := by simp [SmoothPull.strand,pullPoint]
      unfold spatial liftAt
      rw [xx,L.start,old,hz]
      change pullPoint (B.chart (E.a,ρ*y)).1 (B.chart (E.a,ρ*y)).2 z = _
      rw [cy]
    have stop : spatial B L ρ (SmoothPull.strand z 1 y) = liftAt (pulled B L ρ) (fun _ => h) t := by
      change pullPoint (B.chart (pushed L ρ u,ρ*y)).1 (B.chart (pushed L ρ u,ρ*y)).2 z =
        pullPoint (B.chart (pushed L ρ u,u)).1 (B.chart (pushed L ρ u,u)).2 h
      rw [cy,hz]
    exact start ▸ ((act 1 (SmoothPull.strand z 0 y) rect).trans ((congrArg _ (SmoothPull.moves_strand z 1 y)).trans stop))
  · have static := pulled_fixed B L hr (le_of_not_ge inner)
    have off : liftAt S.curve (fun _ => h) t ∉ spatial B L ρ '' normalPrism z := by
      by_cases hε : ε≤|u|
      · have h0 : h=g t := by simp [h,β.outer t hε]
        exact height_outside B L (S.curve t) (h0 ▸ far t hε)
      · unfold liftAt
        rw [old]
        exact collar_outside B L hr (re.le.trans ew) ((le_of_not_ge hε).trans ew) (lt_of_not_ge inner)
    exact (fix 1 _ off).trans (by unfold liftAt; rw [static])

end
end KnotRemanence.Oriented.EdgeStrip.Selected
