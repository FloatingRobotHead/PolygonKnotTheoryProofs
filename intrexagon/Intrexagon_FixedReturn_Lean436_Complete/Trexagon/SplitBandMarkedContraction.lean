import TrexagonCompat
import Trefoil.RadialSplit

namespace Trefoil.SplitBand
open Set Filter Metric
open scoped Topology NNReal
noncomputable section

private def compressed (x : Space) : Space := (1 + ‖x‖)⁻¹ • x

private theorem norm_compressed (x : Space) : ‖compressed x‖ ≤ 1 := by
  have p : 0 < 1+‖x‖ := by positivity
  rw [compressed,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_eq_div,div_le_one p]
  linarith

private theorem compressed_lipschitz : LipschitzWith 2 compressed := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have scaled (z : Space) : (1+‖z‖) • compressed z=z := by
    rw [compressed,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  have e : (1+‖x‖) • (compressed x-compressed y)=(x-y)+(‖y‖-‖x‖) • compressed y := by
    calc
      _=x-(1+‖x‖) • compressed y := by rw [smul_sub,scaled x]
      _=(x-(1+‖y‖) • compressed y)+(‖y‖-‖x‖) • compressed y := by module
      _=_ := by rw [scaled y]
  have g := norm_add_le (x-y) ((‖y‖-‖x‖) • compressed y)
  rw [←e,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1+‖x‖)] at g
  have est := mul_le_mul (abs_norm_sub_norm_le y x) (norm_compressed y) (norm_nonneg _) (norm_nonneg _)
  rw [norm_sub_rev y x,mul_one] at est
  have monot := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+‖x‖ by linarith [norm_nonneg x]) (norm_nonneg (compressed x-compressed y))
  rw [one_mul] at monot
  change ‖compressed x-compressed y‖ ≤ (2:ℝ)*‖x-y‖
  linarith

private def weight (T : Set Space) (x : Space) := min (infDist x T) 1
private def displacement (T : Set Space) (x : Space) := (-(1/4:ℝ)) • (weight T x • compressed x)
private def rate (T : Set Space) (x : Space) := (1/4:ℝ) * weight T x / (1+‖x‖)

private theorem weight_nonneg (T : Set Space) (x : Space) : 0 ≤ weight T x :=
  le_min infDist_nonneg zero_le_one
private theorem weight_le (T : Set Space) (x : Space) : weight T x ≤ 1 := min_le_right ..
private theorem weight_lip (T : Set Space) : LipschitzWith 1 (weight T) :=
  (lipschitz_infDist_pt T).min_const 1

private theorem displacement_lip (T : Set Space) : LipschitzWith (3/4) (displacement T) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have eq : weight T x • compressed x-weight T y • compressed y =
      weight T x • (compressed x-compressed y) + (weight T x-weight T y) • compressed y := by module
  have est := norm_add_le (weight T x • (compressed x-compressed y)) ((weight T x-weight T y) • compressed y)
  rw [←eq,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg T x)] at est
  have first := mul_le_mul (weight_le T x) (compressed_lipschitz.dist_le_mul x y)
    (dist_nonneg (x:=compressed x) (y:=compressed y)) zero_le_one
  have second := mul_le_mul ((weight_lip T).dist_le_mul x y) (norm_compressed y) (norm_nonneg _) (by positivity)
  rw [one_mul] at first
  simp only [NNReal.coe_one,one_mul,mul_one,Real.dist_eq] at second
  change ‖displacement T x-displacement T y‖ ≤ ((3:ℝ)/4)*‖x-y‖
  rw [displacement,displacement,←smul_sub,norm_smul,Real.norm_eq_abs]
  norm_num [abs_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num)] at first ⊢
  simp only [dist_eq_norm] at first second
  linarith

private theorem rate_continuous (T : Set Space) : Continuous (rate T) :=
  (continuous_const.mul (weight_lip T).continuous).div (continuous_const.add continuous_norm) (fun x => by positivity)
private theorem rate_nonneg (T : Set Space) (x : Space) : 0 ≤ rate T x := by
  unfold rate; exact div_nonneg (mul_nonneg (by norm_num) (weight_nonneg T x)) (by positivity)
private theorem rate_lt_one (T : Set Space) (x : Space) : rate T x < 1 := by
  unfold rate
  rw [div_lt_one (by positivity : 0 < 1+‖x‖)]
  linarith [weight_le T x,norm_nonneg x]
private theorem displacement_eq (T : Set Space) (x : Space) : displacement T x = -rate T x • x := by
  unfold displacement rate compressed
  rw [smul_smul,smul_smul]; congr 1; ring

def returnSegment (B : Space) := axisPart B 0 1

theorem sphere_inter_returnSegment (B : Space) {r : ℝ} (rp : 0<r) (br : r≤‖B‖) :
    sphere 0 r ∩ returnSegment B = {(r/‖B‖) • B} := by
  have bp := rp.trans_le br
  ext y
  constructor
  · rintro ⟨on,⟨u,hu,rfl⟩⟩
    have e := mem_sphere_zero_iff_norm.mp on
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1] at e
    exact congrArg (fun a : ℝ => a • B) ((eq_div_iff bp.ne').mpr e)
  · rintro rfl
    have up := div_nonneg rp.le bp.le
    constructor
    · rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg up,div_mul_cancel₀ _ bp.ne']
    · exact ⟨_,⟨up,(div_le_one bp).mpr br⟩,rfl⟩

private theorem move_core (T : Set Space) (B : Space) (mark : B∈T) (t : Time) :
    (fun x : Space => x+(t:ℝ) • displacement T x) '' returnSegment B = returnSegment B := by
  let f (u : ℝ) := (1-(t:ℝ)*rate T (u • B))*u
  have rep (u : ℝ) : (u • B)+(t:ℝ) • displacement T (u • B)=f u • B := by
    rw [displacement_eq]; dsimp [f]; module
  have cont : Continuous f := by
    have cr : Continuous (fun u : ℝ => rate T (u • B)) := (rate_continuous T).comp (continuous_id.smul continuous_const)
    exact (continuous_const.sub (continuous_const.mul cr)).mul continuous_id
  have rB : rate T B=0 := by simp [rate,weight,infDist_zero_of_mem mark]
  have fz : f 0=0 := by simp [f]
  have fo : f 1=1 := by simp [f,rB]
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have h := mul_le_mul t.property.2 (rate_lt_one T (u • B)).le (rate_nonneg T _) zero_le_one
    have z := mul_nonneg t.property.1 (rate_nonneg T (u • B))
    refine ⟨f u,⟨mul_nonneg (by linarith) hu.1,?_⟩,(rep u).symm⟩
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-(t:ℝ)*rate T (u • B) ≤ 1) hu.1).trans (by simpa using! hu.2)
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,hu,same⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ)≤1) cont.continuousOn (by simpa [fz,fo] using! hv)
    exact ⟨u • B,⟨u,hu,rfl⟩, (rep u).trans (by rw [same])⟩

theorem radial_split_preserving_return {S T : Set Space} (hs : IsCompact S) (ht : IsClosed T)
    (sn : S.Nonempty) (tn : T.Nonempty) (clear : Disjoint (radial S) T) {ε : ℝ} (ep : 0<ε) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈T → H t x=x) ∧ (∀ t B, B∈T → H t '' returnSegment B=returnSegment B) ∧
      H 1 '' S ⊆ ball 0 ε := by
  obtain ⟨G,gc,gi,move⟩ := small_displacement_motion (show (3/4:ℝ≥0)<1 by exact_mod_cast (show (3/4:ℝ)<1 by norm_num)) (displacement_lip T)
  have scale (t : Time) (x : Space) : G t x=(1-(t:ℝ)*rate T x) • x := by rw [move,displacement_eq]; module
  have gr (t : Time) (B : Space) (hB : B∈T) : G t '' returnSegment B=returnSegment B := by
    simpa only [show ⇑(G t)=(fun x => x+(t:ℝ) • displacement T x) from funext (move t)] using! move_core T B hB t
  have gz (x : Space) : G 0 x=x := by simp [move]
  have gt (t : Time) (x : Space) (hx : x ∈ T) : G t x=x := by simp [scale,rate,weight,infDist_zero_of_mem hx]
  let R := radial S
  have hR : IsCompact R := radial_compact hs
  have inc (x : Space) (hx : x∈S) : x∈R := ⟨(1,x),⟨by simp,hx⟩,by simp⟩
  obtain ⟨x,hx,lo⟩ := hR.exists_isMinOn (sn.mono inc) (rate_continuous T).continuousOn
  have lo_pos : 0<rate T x := by
    have dd := (ht.notMem_iff_infDist_pos tn).mp (fun h => Set.disjoint_left.mp clear hx h)
    have wt : 0 < weight T x := lt_min dd zero_lt_one
    unfold rate; exact div_pos (mul_pos (by norm_num) wt) (by positivity)
  let q := 1-rate T x
  have qp : 0≤q := (sub_pos.mpr (rate_lt_one T x)).le
  have q1 : q<1 := sub_lt_self _ lo_pos
  obtain ⟨M, bound⟩ := hR.isBounded.exists_norm_le
  let P (n : ℕ) (t : Time) : Space ≃ₜ Space := Nat.rec (Homeomorph.refl Space) (fun _ e => e.trans (G t)) n
  have fcont (n : ℕ) : Continuous (fun z : Time × Space => P n z.1 z.2) := by
    induction n with
    | zero => simpa [P] using! (continuous_snd : Continuous (Prod.snd : Time × Space → Space))
    | succ n ih => exact gc.comp (continuous_fst.prodMk ih)
  have icont (n : ℕ) : Continuous (fun z : Time × Space => (P n z.1).symm z.2) := by
    induction n with
    | zero => simpa [P] using! (continuous_snd : Continuous (Prod.snd : Time × Space → Space))
    | succ n ih => exact ih.comp (continuous_fst.prodMk gi)
  have base (n : ℕ) (y : Space) : P n 0 y=y := by
    induction n with
    | zero => rfl
    | succ n ih => change G 0 (P n 0 y)=y; rw [ih,gz]
  have fixed (n : ℕ) (t : Time) (y : Space) (hy : y∈T) : P n t y=y := by
    induction n with
    | zero => rfl
    | succ n ih => change G t (P n t y)=y; rw [ih,gt t y hy]
  have core (n : ℕ) (t : Time) (B : Space) (hB : B∈T) : P n t '' returnSegment B=returnSegment B := by
    induction n with
    | zero => simp [P]
    | succ n ih => change (⇑(G t) ∘ ⇑(P n t)) '' _=_; rw [image_comp,ih,gr t B hB]
  have shrink (n : ℕ) (y : Space) (hy : y∈S) : ∃ a ∈ Icc (0:ℝ) (q^n), P n 1 y=a • y := by
    induction n with
    | zero => exact ⟨1,by simp,by simp [P]⟩
    | succ n ih =>
      obtain ⟨a,ha,eq⟩ := ih
      have hr : P n 1 y∈R := ⟨(a,y),⟨⟨ha.1,ha.2.trans (pow_le_one₀ qp q1.le)⟩,hy⟩,eq.symm⟩
      let k := 1-rate T (P n 1 y)
      have kh : 0 ≤ k := (sub_pos.mpr (rate_lt_one T _)).le
      have kq : k ≤ q := sub_le_sub_left (lo hr) _
      refine ⟨k*a,⟨mul_nonneg kh ha.1,by rw [pow_succ']; exact mul_le_mul kq ha.2 ha.1 qp⟩,?_⟩
      change G 1 (P n 1 y)=_
      rw [scale]
      change (1-1*rate T (P n 1 y)) • (P n 1 y)=(k*a) • y
      rw [one_mul]; change k • (P n 1 y) = _; rw [eq,smul_smul]
  have conv : Tendsto (fun n : ℕ => q^n * max M 1) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_atTop_nhds_zero_of_lt_one qp q1).mul_const (max M 1)
  obtain ⟨n,hn⟩ := (conv.eventually_lt_const ep).exists
  refine ⟨P n,fcont n,icont n,base n,fixed n,core n,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨a,ha,eq⟩ := shrink n y hy
  rw [eq,mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha.1]
  exact lt_of_le_of_lt (mul_le_mul ha.2 ((bound _ (inc _ hy)).trans (le_max_left ..)) (norm_nonneg _) (pow_nonneg qp _)) hn

theorem separating_sphere_at_return {S T tail : Set Space} {B : Space}
    (hs : IsCompact S) (ht : IsClosed T) (sn : S.Nonempty) (mark : B∈T)
    (terminal : tail ⊆ T) (clear : Disjoint (radial S) T) :
    ∃ r > 0, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈T → H t x=x) ∧ H 1 '' S ⊆ ball 0 r ∧ Disjoint (closedBall 0 r) T ∧
      sphere 0 r ∩ (H 1 '' (returnSegment B ∪ tail)) = {(r/‖B‖) • B} := by
  obtain ⟨x,hx⟩ := sn
  have zin : (0:Space)∈radial S := ⟨(0,x),⟨by simp,hx⟩,by simp⟩
  have outside : (0:Space)∈Tᶜ := fun h => Set.disjoint_left.mp clear zin h
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp (ht.isOpen_compl.mem_nhds outside)
  let r := d/2
  have rp : 0<r := half_pos dp
  have safe : Disjoint (closedBall 0 r) T := by
    apply Set.disjoint_left.mpr
    intro y hy h
    exact inside (show y∈ball 0 d from lt_of_le_of_lt (show dist y 0≤r from hy) (half_lt_self dp)) h
  have br : r<‖B‖ := lt_of_not_ge (fun h => Set.disjoint_left.mp safe (mem_closedBall_zero_iff.mpr h) mark)
  have bp := rp.trans br
  obtain ⟨H,cf,ci,start,fixing,core,last⟩ := radial_split_preserving_return hs ht ⟨x,hx⟩ ⟨B,mark⟩ clear rp
  refine ⟨r,rp,H,cf,ci,start,fixing,last,safe,?_⟩
  have fix_tail : H 1 '' tail=tail := by simpa using! (image_congr (f:=⇑(H 1)) (g:=id) (fun y hy => fixing 1 y (terminal hy)))
  rw [image_union,core 1 B mark,fix_tail]
  rw [inter_union_distrib_left,Disjoint.inter_eq (safe.mono_left sphere_subset_closedBall |>.mono_right terminal),
    union_empty,sphere_inter_returnSegment B rp br.le]

end
end Trefoil.SplitBand
