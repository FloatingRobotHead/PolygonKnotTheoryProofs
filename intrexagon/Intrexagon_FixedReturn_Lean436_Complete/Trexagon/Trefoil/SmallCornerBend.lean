import TrexagonCompat
import Trefoil.RelativeGraphBend
import Trefoil.AsymmetricSmoothing
import RestoreSingleContact

namespace Trefoil.Tangle
open Set Metric OneHole.Extraction
noncomputable section

private noncomputable def ramp (l r x : ℝ) := max 0 (min 1 ((x-l)/(r-l)))
private theorem ramp_range (l r x : ℝ) : ramp l r x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
private theorem ramp_below {l r x : ℝ} (h : l<r) (hx : x≤l) : ramp l r x=0 :=
  max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le)))
private theorem ramp_above {l r x : ℝ} (h : l<r) (hx : r≤x) : ramp l r x=1 := by
  simp [ramp,min_eq_left ((one_le_div (sub_pos.mpr h)).mpr (by linarith : r-l≤x-l))]
private theorem ramp_lerp {l r k : ℝ} (h : l<r) (hk : k∈Icc 0 1) :
    ramp l r ((1-k)*l+k*r)=k := by
  have e : ((1-k)*l+k*r-l)/(r-l)=k := by field_simp [(sub_pos.mpr h).ne'] <;> ring
  simp [ramp,e,min_eq_right hk.2,max_eq_right hk.1]

private noncomputable def profile (r s d b x : ℝ) := b*ramp r s x+(1-b)*ramp s d x
private theorem lerp_bounds {l r k : ℝ} (lr : l≤r) (hk : k∈Icc 0 1) :
    (1-k)*l+k*r∈Icc l r :=
  convex_Icc l r (left_mem_Icc.mpr lr) (right_mem_Icc.mpr lr)
    (sub_nonneg.mpr hk.2) hk.1 (sub_add_cancel ..)

private theorem lerp_exists {l r x : ℝ} (lr : l<r) (hx : x∈Icc l r) :
    ∃ k∈Icc (0:ℝ) 1, (1-k)*l+k*r=x := by
  let k := (x-l)/(r-l)
  refine ⟨k,⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr lr.le),
    (div_le_one (sub_pos.mpr lr)).mpr (by linarith [hx.2])⟩,?_⟩
  have eq : k*(r-l)=x-l := div_mul_cancel₀ _ (sub_pos.mpr lr).ne'
  linarith only [eq]

private theorem profile_pieces {r s d b : ℝ} (hr : 0<r) (hs : r<s) (hd : s<d)
    {k : ℝ} (hk : k∈Icc 0 1) :
    profile r s d b ((1-k)*0+k*r)=0 ∧
    profile r s d b ((1-k)*r+k*s)=k*b ∧
    profile r s d b ((1-k)*s+k*d)=(1-k)*b+k := by
  have h := lerp_bounds hr.le hk
  have j := lerp_bounds hs.le hk
  have m := lerp_bounds hd.le hk
  simp only [profile,ramp_below hs h.2,ramp_below hd (h.2.trans hs.le),
    ramp_lerp hs hk,ramp_below hd j.2,ramp_above hs m.1,ramp_lerp hd hk]
  constructor
  · ring
  · constructor <;> ring

private noncomputable def planePoint (X A P : Space) (tilt x y : ℝ) :=
  X + (1-x+tilt*y) • (A-X) + y • (P-X)

private theorem plane_lerp (X A P : Space) (tilt r s u v k : ℝ) :
    planePoint X A P tilt ((1-k)*r+k*s) ((1-k)*u+k*v)=
      edge (planePoint X A P tilt r u) (planePoint X A P tilt s v) k := by
  unfold planePoint edge; module

private theorem coordinates (X A P velocity : Space) (tilt : ℝ)
    (ind : LinearIndependent ℝ ![velocity,A-X,P-X]) :
    ∃ F : Space ≃ₜ (ℝ×ℝ×ℝ),
      (∀ x y, F (planePoint X A P tilt x y)=(x,0,y)) ∧
      ∀ U V : Space, (F U).1=(F V).1 → (F U).2.1=(F V).2.1 →
        U-V=((F U).2.2-(F V).2.2) • (tilt • (A-X)+(P-X)) := by
  let v : Fin 3 → Space := ![velocity,A-X,P-X]
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let L := basis.equivFunL
  have coord (i j : Fin 3) : L (v i) j = if i=j then 1 else 0 := by
    rw [←bv]; change basis.repr (basis i) j = _; simp [Finsupp.single_apply,eq_comm]
  let shear : (Fin 3 → ℝ) ≃ₜ (ℝ×ℝ×ℝ) := {
    toFun := fun q => (1-q 1+tilt*q 2,q 0,q 2)
    invFun := fun q => ![q.2.1,1-q.1+tilt*q.2.2,q.2.2]
    left_inv := by intro q; ext i; fin_cases i <;> simp <;> ring
    right_inv := by rintro ⟨x,z,y⟩; simp; ring
    continuous_toFun := by fun_prop
    continuous_invFun := by apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop }
  let F := ((Homeomorph.subRight X).trans L.toHomeomorph).trans shear
  have formula (Y : Space) : F Y=(1-L (Y-X) 1+tilt*L (Y-X) 2,L (Y-X) 0,L (Y-X) 2) := rfl
  have obs (x y : ℝ) : planePoint X A P tilt x y-X=(1-x+tilt*y) • v 1 + y • v 2 := by
    change X+_+_-X=_; abel
  refine ⟨F,?_,?_⟩
  · intro x y
    rw [formula,obs,map_add,map_smul,map_smul]
    simp [Pi.smul_apply,Pi.add_apply,coord]; ring
  · intro U V xx zz
    simp only [formula] at xx zz ⊢
    let du := L (U-X)
    let dv := L (V-X)
    have eq : U-V=(U-X)-(V-X) := by abel
    change U-V=(du 2-dv 2) • (tilt • v 1+v 2)
    apply L.injective
    rw [eq,map_sub,map_smul,map_add,map_smul]
    ext i
    change du i-dv i=(du 2-dv 2)*(tilt*L (v 1) i+L (v 2) i)
    fin_cases i <;> simp [coord] <;> dsimp [du,dv] <;> linarith

private theorem corner_graph (X A P : Space) {tilt a b : ℝ}
    (tt : 0<tilt) (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) :
    let d := 1+tilt
    let r := 1-a
    let s := 1+tilt*b
    let lo := profile r s d b
    let hi := ramp 0 d
    let point := planePoint X A P tilt
    (∀ x, lo x≤hi x ∧ hi x-lo x≤1) ∧
    (∀ x, lo x<hi x → ∀ y∈Icc (lo x) (hi x),
      point x y∈sector X A P ∧ x∈Ioo 0 d) ∧
    (fun x => point x (hi x)) '' Icc 0 d=segment ℝ A P ∧
    (fun x => point x (lo x)) '' Icc 0 d=cornerWithFeet X A P a b := by
  intro d r s lo hi point
  have hr : 0<r := sub_pos.mpr ha.2
  have rs : r<s := by dsimp [r,s]; linarith [mul_pos tt hb.1,ha.1]
  have sd : s<d := by dsimp [s,d]; linarith [mul_lt_mul_of_pos_left hb.2 tt]
  have rd := rs.trans sd
  have dp := hr.trans rd
  have atA : point 0 0=A := by dsimp [point,planePoint]; module
  have atP : point d 1=P := by dsimp [point,planePoint,d]; module
  have atF : point r 0=edge X A a := by dsimp [point,planePoint,r,edge]; module
  have atG : point s b=edge X P b := by dsimp [point,planePoint,s,edge]; module
  have lerp (u v y z k : ℝ) :
      point ((1-k)*u+k*v) ((1-k)*y+k*z)=edge (point u y) (point v z) k := plane_lerp ..
  have halves (x : ℝ) (hx : x∈Icc 0 d) :
      (0≤lo x ∧ lo x≤1) ∧ 0≤1-x+tilt*(lo x) ∧ d*(lo x)≤x := by
    have pieces := @profile_pieces r s d b hr rs sd
    by_cases h : x≤r
    · obtain ⟨k,hk,rfl⟩ := lerp_exists hr ⟨hx.1,h⟩
      rw [show lo _=0 from (pieces hk).1]
      have range := lerp_bounds hr.le hk
      dsimp only [r] at range
      constructor
      · exact ⟨le_rfl,zero_le_one⟩
      · dsimp only [r]; constructor <;> linarith only [range.1,range.2,ha.1]
    by_cases j : x≤s
    · obtain ⟨k,hk,rfl⟩ := lerp_exists rs ⟨le_of_not_ge h,j⟩
      rw [show lo _=_ from (pieces hk).2.1]
      refine ⟨⟨mul_nonneg hk.1 hb.1.le,mul_le_one₀ hk.2 hb.1.le hb.2.le⟩,?_,?_⟩
      · dsimp [s,r]; nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) ha.1.le]
      · dsimp [d,r,s]; nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (show 0≤1-a from hr.le),
          mul_nonneg hk.1 (sub_nonneg.mpr hb.2.le)]
    · obtain ⟨k,hk,rfl⟩ := lerp_exists sd ⟨le_of_not_ge j,hx.2⟩
      rw [show lo _=_ from (pieces hk).2.2]
      have range := lerp_bounds hb.2.le hk
      refine ⟨⟨hb.1.le.trans (by simpa using! range.1),by simpa using! range.2⟩,?_,?_⟩
      · dsimp [s,d]; ring_nf; exact le_rfl
      · dsimp [s,d]; nlinarith only [mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hb.2.le)]
  have outside {x : ℝ} (out : x∉Ioo 0 d) : lo x=hi x := by
    by_cases low : x≤0
    · simp [lo,hi,profile,ramp_below dp low,ramp_below rs (low.trans hr.le),
        ramp_below sd (low.trans (hr.trans rs).le)]
    · have high : d≤x := le_of_not_gt (fun h => out ⟨lt_of_not_ge low,h⟩)
      simp [lo,hi,profile,ramp_above dp high,ramp_above rs (sd.le.trans high),ramp_above sd high]
  have hi_at {x : ℝ} (hx : x∈Icc 0 d) : hi x=x/d := by
    simp [hi,ramp,max_eq_right (div_nonneg hx.1 dp.le),min_eq_right ((div_le_one dp).mpr hx.2)]
  have bounds (x : ℝ) : lo x≤hi x ∧ hi x-lo x≤1 := by
    by_cases h : x∈Ioo 0 d
    · have base := halves x (Ioo_subset_Icc_self h)
      exact ⟨(hi_at (Ioo_subset_Icc_self h)) ▸ (le_div_iff₀ dp).mpr (mul_comm d _ ▸ base.2.2),
        by linarith only [(ramp_range 0 d x).2,base.1.1,show hi x=ramp 0 d x from rfl]⟩
    · rw [outside h]; simp
  refine ⟨bounds,?_,?_,?_⟩
  · intro x strict y hy
    have hx : x∈Ioo 0 d := by_contra fun h => strict.ne (outside h)
    obtain ⟨low,alpha,_⟩ := halves x (Ioo_subset_Icc_self hx)
    refine ⟨?_,hx⟩
    rw [sector,corner_sweep]
    refine ⟨1-x+tilt*y,y,?_,low.1.trans hy.1,?_,rfl⟩
    · linarith only [alpha,mul_le_mul_of_nonneg_left hy.1 tt.le]
    · have h := (le_div_iff₀ dp).mp (hy.2.trans_eq (hi_at (Ioo_subset_Icc_self hx)))
      dsimp [d] at h; linarith
  · rw [segment_eq_image]
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨k,hk,rfl⟩ := lerp_exists dp hx
      refine ⟨k,hk,?_⟩
      change edge A P k=point _ (hi _)
      rw [show hi _=k from ramp_lerp dp hk,←atA,←atP,←lerp]; simp
    · rintro ⟨k,hk,rfl⟩
      refine ⟨_,lerp_bounds dp.le hk,?_⟩
      change point _ (hi _)=edge A P k
      rw [show hi _=k from ramp_lerp dp hk,←atA,←atP,←lerp]; simp
  · have piece {u v y z : ℝ} (uv : u<v)
        (val : ∀ k∈Icc (0:ℝ) 1, lo ((1-k)*u+k*v)=(1-k)*y+k*z) :
        (fun x => point x (lo x)) '' Icc u v=segment ℝ (point u y) (point v z) := by
      rw [segment_eq_image]
      ext w; constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨k,hk,rfl⟩ := lerp_exists uv hx
        exact ⟨k,hk,(val k hk ▸ lerp u v y z k).symm⟩
      · rintro ⟨k,hk,rfl⟩
        refine ⟨_,lerp_bounds uv.le hk,?_⟩
        change point _ (lo _)=edge _ _ k
        rw [val k hk,lerp]
    have p₁ := piece (y:=0) (z:=0) hr (fun k hk => by simpa using! (profile_pieces hr rs sd hk (b:=b)).1)
    have p₂ := piece (y:=0) (z:=b) rs (fun k hk => by simpa using! (profile_pieces hr rs sd hk (b:=b)).2.1)
    have p₃ := piece (y:=b) (z:=1) sd (fun k hk => by simpa using! (profile_pieces hr rs sd hk (b:=b)).2.2)
    have cover : Icc 0 d=(Icc 0 r ∪ Icc r s) ∪ Icc s d := by
      rw [Icc_union_Icc_eq_Icc hr.le rs.le,Icc_union_Icc_eq_Icc (hr.trans rs).le sd.le]
    rw [cover,image_union,image_union,p₁,p₂,p₃,atA,atP,atF,atG,cornerWithFeet,
      segment_symm ℝ (edge X P b) P]
    ext; simp only [mem_union]; tauto

theorem small_corner_bend (X A P velocity : Space)
    (ind : LinearIndependent ℝ ![velocity,A-X,P-X]) {a b η : ℝ}
    (ha : a∈Ioo (0:ℝ) 1) (hb : b∈Ioo (0:ℝ) 1) (positive : 0<η)
    {R : Set Space} (closed : IsClosed R)
    (safe : ∀ y∈sector X A P, y≠A → y≠P → y∉R) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time×Space => H z.1 z.2) ∧
      Continuous (fun z : Time×Space => (H z.1).symm z.2) ∧ (∀ y,H 0 y=y) ∧
      (∀ t y,y∈R → H t y=y) ∧
      (H 1 '' segment ℝ A P=cornerWithFeet X A P a b) ∧
      ∀ t y, dist (H t y) y ≤ dist P X+η := by
  let tilt := η/(‖A-X‖+1)
  have den : 0<‖A-X‖+1 := by positivity
  have tt : 0<tilt := div_pos positive den
  have small : tilt*‖A-X‖≤η := by
    have eq : tilt*(‖A-X‖+1)=η := div_mul_cancel₀ _ den.ne'
    linarith
  let d := 1+tilt
  let lo := profile (1-a) (1+tilt*b) d b
  let hi := ramp 0 d
  let point := planePoint X A P tilt
  obtain ⟨F,coord,disp⟩ := coordinates X A P velocity tilt ind
  obtain ⟨bounds,tracks,old,new⟩ := corner_graph X A P tt ha hb
  have endA : point 0 0=A := by dsimp [point,planePoint]; module
  have endP : point d 1=P := by dsimp [point,planePoint,d]; module
  have avoid (x) (strict : lo x<hi x) (y) (hy : y∈Icc (lo x) (hi x)) :
      (x,(0:ℝ),y)∉F '' R := by
    obtain ⟨hit,inside⟩ := tracks x strict y hy
    rintro ⟨w,hw,eq⟩
    have same : w=point x y := F.injective (eq.trans (coord x y).symm)
    subst w
    apply safe _ hit _ _ hw
    · intro h
      have e := (coord x y).symm.trans ((congrArg F (h.trans endA.symm)).trans (coord 0 0))
      exact inside.1.ne' (congrArg Prod.fst e)
    · intro h
      have e := (coord x y).symm.trans ((congrArg F (h.trans endP.symm)).trans (coord d 1))
      exact inside.2.ne (congrArg Prod.fst e)
  obtain ⟨M,cf,ci,z,fix,bend,motion⟩ := relative_graph_bend_controlled lo hi
    (by change Continuous (fun x => _*_+_*_); unfold ramp; fun_prop) (by change Continuous (fun x : ℝ => max 0 (min 1 ((x-0)/(d-0)))); fun_prop)
    (fun x => (bounds x).1) (F '' R) (F.isClosed_image.mpr closed) avoid
  let H (t : Time) := (F.trans (M t)).trans F.symm
  have act (t : Time) (y) : F (H t y)=M t (F y) := F.apply_symm_apply _
  refine ⟨H,F.symm.continuous.comp (cf.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))),
    F.symm.continuous.comp (ci.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))),?_,?_,?_,?_⟩
  · intro y; apply F.injective; rw [act,z]
  · intro t y hy; apply F.injective; rw [act,fix t _ (mem_image_of_mem F hy)]
  · rw [←old,←new,image_image]
    apply image_congr
    intro x _
    apply F.injective
    change F (H 1 (point x (hi x)))=F (point x (lo x))
    rw [act,coord,coord]; exact bend x
  · intro t y
    obtain ⟨xx,zz,mag⟩ := motion t (F y)
    have eq := disp (H t y) y ((act t y) ▸ xx) ((act t y) ▸ zz)
    rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,act]
    calc
      _ ≤ 1*‖tilt • (A-X)+(P-X)‖ := mul_le_mul_of_nonneg_right (mag.trans (bounds _).2) (norm_nonneg _)
      _ ≤ ‖tilt • (A-X)‖+‖P-X‖ := by simpa using! norm_add_le (tilt • (A-X)) (P-X)
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos tt,dist_eq_norm]; linarith

end
end Trefoil.Tangle
