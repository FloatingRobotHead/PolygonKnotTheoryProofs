import TrexagonCompat
import PhysicalFiberLinear
import Trefoil.PhysicalInsetReduction

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology NNReal
noncomputable section

private noncomputable def clip (x : Space) : ℝ := max (min (x 1) 2) (-2)
private noncomputable def mask (T : Set Space) (ρ : ℝ) (x : Space) : ℝ := min (infDist x T) ρ
private noncomputable def speed (T : Set Space) (ρ : ℝ) (x : Space) : ℝ := -(mask T ρ x*clip x)/4
private noncomputable def sideVector : Space := packLinear (0,1)

private theorem step_lipschitz (T : Set Space) {ρ : ℝ} (hp : 0<ρ) (small : ρ≤1) :
    LipschitzWith (3/4) (fun x => speed T ρ x • sideVector) := by
  have proj : LipschitzWith 1 (fun x : Space => x 1) :=
    LipschitzWith.of_dist_le_mul (fun x y => by simpa using! PiLp.dist_apply_le x y (1 : Fin 3))
  have lc : LipschitzWith 1 clip := (proj.min_const 2).max_const (-2)
  have lm : LipschitzWith 1 (mask T ρ) := (lipschitz_infDist_pt T).min_const ρ
  have nv : ‖sideVector‖=1 := by rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]; norm_num [sideVector]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have dc := lc.dist_le_mul x y
  have dm := lm.dist_le_mul x y
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at dc dm
  have cm : |clip y|≤2 := abs_le.mpr ⟨le_max_right ..,max_le (min_le_right ..) (by norm_num)⟩
  have mm : |mask T ρ x|≤1 := by
    unfold mask
    rw [abs_of_nonneg (le_min infDist_nonneg hp.le)]; exact (min_le_right ..).trans small
  have bound := abs_add_le (mask T ρ x*(clip x-clip y)) ((mask T ρ x-mask T ρ y)*clip y)
  rw [abs_mul,abs_mul] at bound
  have h1 := mul_le_mul mm dc (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul dm cm (abs_nonneg _) dist_nonneg
  rw [dist_eq_norm,←sub_smul,norm_smul,nv,mul_one,Real.norm_eq_abs]
  change |-(mask T ρ x*clip x)/4 - -(mask T ρ y*clip y)/4| ≤ (3/4:ℝ)*dist x y
  rw [show -(mask T ρ x*clip x)/4 - -(mask T ρ y*clip y)/4 =
    -(mask T ρ x*(clip x-clip y)+(mask T ρ x-mask T ρ y)*clip y)/4 by ring,abs_div,abs_neg]
  rw [abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith

theorem narrow_protected_rectangle (Z : Set Time) (zc : IsCompact Z) {c : Time} (mark : c∈Z)
    (T : Set (ℝ × ℂ)) (tc : IsClosed T) (tn : T.Nonempty)
    (dis : ∀ z∈Z, ∀ u : Time, coord (z,u)∉T) {δ : ℝ} (δp : 0<δ) :
    ∃ (H : (ℝ × ℂ) ≃ₜ (ℝ × ℂ)) (d : ℝ), d∈Ioc (0:ℝ) 1 ∧ d<δ ∧
      (∀ p∈T, H p=p) ∧ (∀ z : ℝ, H (z,0)=(z,0)) ∧
      (∀ z u : Time, ∃ v : Time, H (coord (z,u))=coord (z,v)) ∧
      (∀ z∈Z, ∀ u : Time, H (coord (z,u))=(z.val,((d*u.val:ℝ):ℂ))) ∧
      ContDiffAt ℝ 1 (fun p => H p) (c.val,0) := by
  let J := packLinear.toHomeomorph
  let F := J '' T
  have fc : IsClosed F := J.isClosedMap _ tc
  let K := (J ∘ coord) '' (Z ×ˢ (univ : Set Time))
  have kc : IsCompact K := (zc.prod isCompact_univ).image
    (J.continuous.comp (by unfold coord; fun_prop))
  have kmark : J (c.val,0)∈K := ⟨(c,0),⟨mark,mem_univ _⟩,by simp [coord]⟩
  obtain ⟨m,hm,minDist⟩ := kc.exists_isMinOn ⟨_,kmark⟩ (continuous_infDist_pt F).continuousOn
  have clear (x) (hx : x∈K) : x∉F := by
    obtain ⟨⟨z,u⟩,⟨hz,_⟩,rfl⟩ := hx
    rintro ⟨p,hp,eq⟩
    exact dis z hz u ((J.injective eq) ▸ hp)
  have mp := (fc.notMem_iff_infDist_pos (tn.image J)).mp (clear m hm)
  let ρ := min 1 (infDist m F/2)
  have rp : 0<ρ := lt_min one_pos (half_pos mp)
  have r1 : ρ≤1 := min_le_left ..
  have full (p : Space) (hp : p∈K) : ρ < infDist p F :=
    ((min_le_right ..).trans_lt (half_lt_self mp)).trans_le (minDist hp)
  let q := 1-ρ/4
  have qp : 0<q := by dsimp [q]; linarith
  have q1 : q<1 := by dsimp [q]; linarith
  obtain ⟨G,_,_,act⟩ := small_displacement_motion
    (show (3/4:ℝ≥0)<1 by exact_mod_cast (show (3/4:ℝ)<1 by norm_num)) (step_lipschitz F rp r1)
  let g := J.trans ((G 1).trans J.symm)
  have value (p : ℝ × ℂ) : g p=p+speed F ρ (J p) • ((0,1):ℝ × ℂ) := by
    apply J.injective
    change packLinear (packLinear.symm (G 1 (J p)))=_
    rw [packLinear.apply_symm_apply,act]
    change _=packLinear (p+_ • _)
    rw [map_add,map_smul]
    simp [J,sideVector]
  have weight (x : Space) : mask F ρ x∈Icc (0:ℝ) 1 :=
    ⟨le_min infDist_nonneg rp.le,(min_le_right ..).trans r1⟩
  have action (z u : Time) : g (coord (z,u))=
      (z.val,(((1-mask F ρ (J (coord (z,u)))/4)*u.val:ℝ):ℂ)) := by
    rw [value]
    have clipEq : clip (J (coord (z,u)))=u.val := by
      change max (min u.val 2) (-2)=u.val
      rw [min_eq_left (by linarith [u.property.2]),max_eq_left (by linarith [u.property.1])]
    apply Prod.ext
    · simp [coord]
    · simp only [speed,clipEq]
      simp [coord,Complex.real_smul]
      ring
  have fixes (p : ℝ × ℂ) (hp : p∈T) : g p=p := by
    have zero : infDist (J p) F=0 := infDist_zero_of_mem (mem_image_of_mem J hp)
    rw [value]; simp [speed,mask,zero,min_eq_left rp.le]
  have axis (z : ℝ) : g (z,0)=(z,0) := by
    rw [value]; simp [speed,clip,J]
  have smooth : ContDiffAt ℝ 1 g (c.val,0) := by
    have up := ((continuous_infDist_pt F).comp J.continuous).continuousAt.eventually_const_lt (full _ kmark)
    have reCont : Continuous (fun p : ℝ × ℂ => p.2.re) := Complex.continuous_re.comp continuous_snd
    have re := reCont.continuousAt (x:=(c.val,0)).eventually (isOpen_Ioo.mem_nhds
      (show ((0:ℂ).re)∈Ioo (-2:ℝ) 2 by norm_num))
    have eq : g =ᶠ[𝓝 (c.val,0)] (fun p : ℝ × ℂ => p+ (-(ρ*p.2.re)/4) • ((0,1):ℝ × ℂ)) := by
      filter_upwards [up,re] with p good mid
      rw [value]
      have mm : mask F ρ (J p)=ρ := min_eq_right good.le
      have yy : clip (J p)=p.2.re := (congrArg (fun t : ℝ => max t (-2)) (min_eq_left mid.2.le)).trans
        (max_eq_left mid.1.le)
      simp only [speed,mm,yy]
    have reSmooth : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => p.2.re) (c.val,0) :=
      Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_snd
    apply ContDiffAt.congr_of_eventuallyEq _ eq
    exact contDiffAt_id.add ((((contDiffAt_const.mul reSmooth).neg.div_const 4).smul contDiffAt_const))
  let H (n : ℕ) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := Nat.rec (Homeomorph.refl _) (fun _ e => e.trans g) n
  have fixed (n) {p} (hp : p∈T) : H n p=p := by
    induction n with
    | zero => rfl
    | succ n ih => change g (H n p)=p; rw [ih,fixes _ hp]
  have ax (n) (z : ℝ) : H n (z,0)=(z,0) := by
    induction n with
    | zero => rfl
    | succ n ih => change g (H n (z,0))=(z,0); rw [ih,axis]
  have seg (n) (z u : Time) : ∃ v : Time, H n (coord (z,u))=coord (z,v) := by
    induction n with
    | zero => exact ⟨u,rfl⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      let w := mask F ρ (J (coord (z,v)))
      have hw := weight (J (coord (z,v)))
      have lo : 0≤1-w/4 := by change w∈Icc (0:ℝ) 1 at hw; linarith [hw.2]
      have hi : 1-w/4≤1 := by change w∈Icc (0:ℝ) 1 at hw; linarith [hw.1]
      refine ⟨⟨(1-w/4)*v.val,⟨mul_nonneg lo v.property.1,
        (mul_le_of_le_one_left v.property.1 hi).trans v.property.2⟩⟩,?_⟩
      change g (H n (coord (z,u)))=_
      rw [hv,action]; rfl
  have thin (n) (z : Time) (hz : z∈Z) (u : Time) :
      H n (coord (z,u))=(z.val,((q^n*u.val:ℝ):ℂ)) := by
    induction n with
    | zero => simp [H,coord]
    | succ n ih =>
      let v : Time := ⟨q^n*u.val,⟨mul_nonneg (pow_nonneg qp.le _) u.property.1,
        (mul_le_of_le_one_left u.property.1 (pow_le_one₀ qp.le q1.le)).trans u.property.2⟩⟩
      have mm : mask F ρ (J (coord (z,v)))=ρ := min_eq_right (full _ ⟨(z,v),⟨hz,mem_univ _⟩,rfl⟩).le
      change g (H n (coord (z,u)))=_
      rw [show H n (coord (z,u))=coord (z,v) from ih,action,mm]
      simp only [v,pow_succ',mul_assoc,q]
  have sm (n) : ContDiffAt ℝ 1 (H n) (c.val,0) := by
    induction n with
    | zero => exact contDiffAt_id
    | succ n ih => exact (ax n c ▸ smooth).comp _ ih
  obtain ⟨n,h⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one qp.le q1).eventually_lt_const δp).exists
  exact ⟨H n,q^n,⟨pow_pos qp _,pow_le_one₀ qp.le q1.le⟩,h,fun _ hp => fixed n hp,
    ax n,seg n,thin n,sm n⟩

end
end Trefoil.Tangle.BandTrim
