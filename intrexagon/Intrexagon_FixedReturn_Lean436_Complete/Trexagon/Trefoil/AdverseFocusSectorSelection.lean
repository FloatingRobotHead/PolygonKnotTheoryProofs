import TrexagonCompat
import Trefoil.MovingFocusFourAttachments
import FocusEndpointPencil
import RegularSourceGraphs

namespace Trefoil.FocusCases
open Set Filter Metric Cone OneHole OneHole.Extraction Tangle
open scoped Topology
noncomputable section

private noncomputable def angleY (V : Space) := V 1 / V 0
private noncomputable def angleZ (V : Space) := V 2 / V 0

private theorem along (i : Fin 3) {τ : ℝ} (K : AnalyticKnot) :
    AnalyticAt ℝ (fun h : ℝ => K.curve (τ+h) i) 0 :=
  (K.coordAt i τ).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)

private theorem scale_angle (V : Space) {w : ℝ} (nw : w≠0) :
    angleY (w • V)=angleY V ∧ angleZ (w • V)=angleZ V := by
  simp [angleY,angleZ,PiLp.smul_apply,smul_eq_mul,mul_div_mul_left _ _ nw]

private theorem lateral_ray_graph {K : AnalyticKnot} {j x p : ℝ}
    (G : LateralHit K j x p) (xp : 0<x) (left : x<p) :
    ∃ (u f : ℝ → ℝ) (B : ℝ), 0<B ∧ AnalyticAt ℝ u 0 ∧ u 0=0 ∧
      AnalyticAt ℝ f 0 ∧ ∀ᶠ θ in 𝓝 (0:ℝ),
        angleY (K.curve (j+u θ))=θ ∧ angleZ (K.curve (j+u θ))=f θ ∧
        0≤f θ ∧ f θ≤B*θ^2 := by
  let X (s : ℝ) := K.curve (j+s) 0
  let Y (s : ℝ) := K.curve (j+s) 1
  let Z (s : ℝ) := K.curve (j+s) 2
  have xx : X 0=x := by simpa [X] using! G.level
  have yy : Y 0=0 := by simpa [Y] using! G.germ.self_of_nhds.1
  have xa : AnalyticAt ℝ X 0 := along 0 K
  have ya : AnalyticAt ℝ Y 0 := along 1 K
  have za : AnalyticAt ℝ Z 0 := along 2 K
  have xn : X 0≠0 := xx ▸ xp.ne'
  let slope (s : ℝ) := Y s/X s
  have sa : AnalyticAt ℝ slope 0 := ya.div xa xn
  have sd : deriv slope 0≠0 := by
    have dy : HasDerivAt Y (G.velocity 0) 0 :=
      G.hasDerivAt_transverse.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add j) (add_zero _).symm
        |>.congr_deriv (mul_one _)
    rw [show deriv slope 0=_ from (dy.div xa.differentiableAt.hasDerivAt xn).deriv,yy]
    simpa using! div_ne_zero (mul_ne_zero G.transverse xn) (pow_ne_zero 2 xn)
  obtain ⟨u,au,u0,_,right,_⟩ := MovingFocus.analytic_radial_local_inverse sa (by simp [slope,yy]) sd
  let f (θ : ℝ) := Z (u θ)/X (u θ)
  have af : AnalyticAt ℝ f 0 := (za.div xa xn).comp_of_eq au u0
  let R (h : ℝ) := G.height h * X h / (G.velocity h)^2
  have rcont : ContinuousAt R 0 := (G.ht_cont.mul xa.continuousAt).div
    (G.vel_cont.pow 2) (pow_ne_zero 2 G.transverse)
  have rpos : 0<R 0 := by
    dsimp [R]; rw [G.quadratic,xx]
    exact div_pos (mul_pos (div_pos (sq_pos_of_ne_zero G.transverse) (sub_pos.mpr left)) xp) (sq_pos_of_ne_zero G.transverse)
  have uu : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [u0] using! au.continuousAt.tendsto
  refine ⟨u,f,R 0+1,by linarith,au,u0,af,?_⟩
  filter_upwards [right,uu.eventually G.germ,uu.eventually (xa.continuousAt.eventually_ne xn),
    uu.eventually (G.vel_cont.eventually_ne G.transverse),
    uu.eventually (rcont.eventually (Ioo_mem_nhds rpos (lt_add_one _)))] with θ inv germ nonx nonv bounds
  have factor : f θ=R (u θ)*θ^2 := by
    calc
      _ = R (u θ)*(slope (u θ))^2 := by
        change Z (u θ)/X (u θ)=G.height (u θ)*X (u θ)/(G.velocity (u θ))^2*(Y (u θ)/X (u θ))^2
        rw [show Y (u θ)=_ from germ.1,show Z (u θ)=_ from germ.2]
        field_simp <;> ring
      _ = _ := by rw [inv]
  exact ⟨inv,rfl,factor ▸ mul_nonneg bounds.1.le (sq_nonneg _),
    factor ▸ mul_le_mul_of_nonneg_right bounds.2.le (sq_nonneg _)⟩

private theorem private_ray_above {K : AnalyticKnot} {c p : ℝ} (F : FocalHit K c p)
    (pos : 0<p) (adverse : F.vertical 0<0) (B : ℝ) :
    ∀ᶠ h in 𝓝 (0:ℝ), h<0 →
      B*(angleY (K.curve (c+h)))^2<angleZ (K.curve (c+h)) := by
  let X (h : ℝ) := K.curve (c+h) 0
  have x0 : X 0=p := by simpa [X] using! F.level
  have xc := (along (τ:=c) 0 K).continuousAt
  let g (h : ℝ) := h*B*(F.lateral h)^2-F.vertical h*X h
  have gc : ContinuousAt g 0 := ((continuousAt_id.mul continuousAt_const).mul
      (F.lat_cont.pow 2)).sub (F.vert_cont.mul xc)
  have gp : 0<g 0 := by simpa [g,x0] using! mul_neg_of_neg_of_pos adverse pos
  filter_upwards [gc.eventually (Ioi_mem_nhds gp),F.germ,
    xc.eventually (Ioi_mem_nhds (show 0<X 0 by rwa [x0]))] with h gap germ xpos
  intro hn
  have raw : B*(K.curve (c+h) 1)^2<K.curve (c+h) 2 * X h := by
    rw [germ.1,germ.2]
    have prod := mul_pos (pow_pos (neg_pos.mpr hn) 3) gap
    dsimp [g] at prod
    linarith only [prod]
  change B*(K.curve (c+h) 1/X h)^2<K.curve (c+h) 2/X h
  rw [div_pow,←mul_div_assoc]
  apply (div_lt_div_iff₀ (sq_pos_of_pos xpos) xpos).mpr
  nlinarith only [mul_lt_mul_of_pos_right raw xpos]

private theorem physical_ray_below {K : AnalyticKnot} {t d p : ℝ}
    (T : LateralHit K t d p) (right : p<d) (dpos : 0<d) :
    ∀ᶠ b in 𝓝 t, angleZ (K.curve b)≤0 := by
  have neg : T.height 0<0 := T.quadratic ▸
    div_neg_of_pos_of_neg (sq_pos_of_ne_zero T.transverse) (sub_neg.mpr right)
  have w : Tendsto (fun b : ℝ => b-t) (𝓝 t) (𝓝 0) := by
    simpa using! ((continuous_sub_right t).tendsto t)
  filter_upwards [w.eventually T.germ,w.eventually (T.ht_cont.eventually (Iio_mem_nhds neg)),
    (K.coordAt 0 t).continuousAt.eventually (Ioi_mem_nhds (T.level ▸ dpos))] with b germ hn xp
  apply div_nonpos_of_nonpos_of_nonneg _ xp.le
  simpa only [add_sub_cancel] using! germ.2.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn.le)

private theorem cont_angleY (V : Space) (nz : V 0≠0) : ContinuousAt angleY V :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 1).continuous.continuousAt.div
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.continuousAt nz

private theorem cont_angleZ (V : Space) (nz : V 0≠0) : ContinuousAt angleZ V :=
  (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 2).continuous.continuousAt.div
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.continuousAt nz

private theorem ray_recovery (S V : Space) (sx : 0<S 0) (vx : S 0<V 0)
    (y : angleY S=angleY V) (z : angleZ S=angleZ V) :
    ∃ k∈Ioo (0:ℝ) 1, S=k • V := by
  have vp := sx.trans vx
  refine ⟨S 0/V 0,⟨div_pos sx vp,(div_lt_one vp).mpr vx⟩,?_⟩
  have obs (i : Fin 3) (h : S i/S 0=V i/V 0) : S i=S 0/V 0*V i := by
    have eq := (div_eq_div_iff sx.ne' vp.ne').mp h
    field_simp
    linarith only [eq]
  ext j
  fin_cases j
  · simp [PiLp.smul_apply,smul_eq_mul,vp.ne']
  · exact obs 1 y
  · exact obs 2 z

theorem FocalInteriorGeometry.earlier_lateral_pierces {K : AnalyticKnot} {a t c j x : ℝ}
    (D : FocalInteriorGeometry K a t c) (G : LateralHit K j x D.apexLevel)
    (aj : a<j) (jc : j<c) (xp : 0<x) (left : x<D.apexLevel) :
    ∃ η>0, ∀ l r b : ℝ, dist l c<η → dist r c<η → dist b t<η → l<c →
      ∀ v∈Icc (0:ℝ) 1, ∀ w∈Ioo (0:ℝ) 1,
        edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w →
        ∃ s∈Ioo a l, ∃ q∈Icc (0:ℝ) 1, ∃ k∈Ioo (0:ℝ) 1,
          K.curve s=edge (K.curve a)
            (edge (edge (K.curve l) (K.curve r) v) (K.curve l) q) k := by
  obtain ⟨u,f,B,_,au,u0,af,graph⟩ := lateral_ray_graph G xp left
  let J := (j+c)/2
  let m := (x+D.apexLevel)/2
  have jm : j<J := by dsimp [J]; linarith
  have mc : J<c := by dsimp [J]; linarith
  have xm : x<m := by dsimp [m]; linarith
  have mp : m<D.apexLevel := by dsimp [m]; linarith
  have base : K.curve a=0 := by rw [lateral_at_rail D.anchor]; ext z; fin_cases z <;> rfl
  have fpos := D.apex_inside.1
  have cY : angleY (K.curve c)=0 := by rw [D.apex.at_rail]; simp [angleY,toSpace]
  let time (θ : ℝ) := j+u θ
  have ctime : ContinuousAt time 0 := continuousAt_const.add au.continuousAt
  have time0 : time 0=j := by simp [time,u0]
  let sourceX (θ : ℝ) := K.curve (time θ) 0
  have cxs : ContinuousAt sourceX 0 :=
    (K.coordAt 0 j).continuousAt.comp_of_eq ctime time0
  have xs : sourceX 0=x := by simp [sourceX,time0,G.level]
  have allTheta : ∀ᶠ θ in 𝓝 (0:ℝ),
      ContinuousAt f θ ∧ time θ∈Ioo a J ∧ sourceX θ∈Ioo (0:ℝ) m ∧
      angleY (K.curve (time θ))=θ ∧ angleZ (K.curve (time θ))=f θ ∧
      0≤f θ ∧ f θ≤B*θ^2 := by
    filter_upwards [af.eventually_analyticAt,ctime.eventually (Ioo_mem_nhds (time0 ▸ aj) (time0 ▸ jm)),
      cxs.eventually (Ioo_mem_nhds (xs ▸ xp) (xs ▸ xm)),graph] with θ ac h s hθ
    exact ⟨ac.continuousAt,h,s,hθ⟩
  let gap (Z : Space) := angleZ Z-f (angleY Z)
  have slopes : Tendsto angleY (𝓝 (K.curve c)) (𝓝 0) := by
    rw [←cY]; exact cont_angleY _ (D.apex.level ▸ fpos.ne')
  have surrounding := (slopes.eventually allTheta).and
    ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.continuousAt
       (x:=K.curve c) |>.eventually (Ioi_mem_nhds (show m<K.curve c 0 from D.apex.level ▸ mp)))
  obtain ⟨R,Rp,good⟩ := Metric.mem_nhds_iff.mp surrounding
  have near : ∀ᶠ l in 𝓝 c, K.curve l∈ball (K.curve c) R ∧ J<l :=
    (((K.analytic.contDiff (n:=1)).continuous.continuousAt.eventually (ball_mem_nhds _ Rp))).and
      (eventually_gt_nhds mc)
  have toZero : Tendsto (fun l : ℝ => l-c) (𝓝 c) (𝓝 0) := by
    simpa using! (continuous_sub_right c).tendsto c
  have above := toZero.eventually (private_ray_above D.apex fpos D.adverse B)
  obtain ⟨η,ep,window⟩ := Metric.mem_nhds_iff.mp (near.and above)
  obtain ⟨δ,dp,outer⟩ := Metric.mem_nhds_iff.mp
    (physical_ray_below D.terminal D.apex_inside.2 (fpos.trans D.apex_inside.2))
  refine ⟨min η δ,lt_min ep dp,?_⟩
  intro l r b hl hr hb before v hv w hw crossing
  obtain ⟨⟨pIn,Jl⟩,pAbove⟩ := window (hl.trans_le (min_le_left ..))
  have qIn := (window (hr.trans_le (min_le_left ..))).1.1
  let X := edge (K.curve l) (K.curve r) v
  let P := K.curve l
  have segment {U V : Space} (hu : U∈ball (K.curve c) R) (hv' : V∈ball (K.curve c) R)
      {q : ℝ} (hq : q∈Icc 0 1) : edge U V q∈ball (K.curve c) R :=
    convex_ball _ _ hu hv' (sub_nonneg.mpr hq.2) hq.1 (by ring)
  have xIn := segment pIn qIn hv
  have xGap : gap X≤0 := by
    have eq : X=w • K.curve b := by simpa [X,base,edge] using! crossing
    have hz := scale_angle (K.curve b) hw.1.ne'
    have hZ : angleZ X≤0 := by rw [eq,hz.2]; exact outer (hb.trans_le (min_le_right ..))
    exact sub_nonpos.mpr (hZ.trans (good xIn).1.2.2.2.2.2.1)
  have pGap : 0<gap P := by
    have h := pAbove (sub_neg.mpr before)
    simp only [add_sub_cancel] at h
    exact sub_pos.mpr ((good pIn).1.2.2.2.2.2.2.trans_lt h)
  have cg (V : Space) (hv' : V∈ball (K.curve c) R) : ContinuousAt gap V := by
    have goodV := good hv'
    have pos : 0<V 0 := (xp.trans xm).trans goodV.2
    exact (cont_angleZ _ pos.ne').sub (goodV.1.1.comp (cont_angleY _ pos.ne'))
  let path (q : ℝ) := edge X P q
  have cp : Continuous path := by unfold path edge; fun_prop
  have cpath : ContinuousOn (fun q => gap (path q)) (Icc 0 1) := fun q hq =>
    ((cg _ (segment xIn pIn hq)).comp cp.continuousAt).continuousWithinAt
  have start : gap (path 0)≤0 := by simpa [path,edge] using! xGap
  have finish : 0≤gap (path 1) := by simpa [path,edge] using! pGap.le
  obtain ⟨q,hq,zero⟩ := intermediate_value_Icc zero_le_one cpath ⟨start,finish⟩
  let V := path q
  have g := good (segment xIn pIn hq)
  let s := time (angleY V)
  have whereS : s∈Ioo a l := ⟨g.1.2.1.1,g.1.2.1.2.trans Jl⟩
  have zEq : angleZ (K.curve s)=angleZ V := g.1.2.2.2.2.1.trans (sub_eq_zero.mp zero).symm
  obtain ⟨k,hk,eq⟩ := ray_recovery (K.curve s) V g.1.2.2.1.1 (g.1.2.2.1.2.trans g.2)
    g.1.2.2.2.1 zEq
  exact ⟨s,whereS,q,hq,k,hk,by simpa only [base,edge,smul_zero,zero_add] using! eq⟩

private theorem affine_edge_image (F : Space ≃ᵃ[ℝ] Space) (A B : Space) (v : ℝ) :
    F (edge A B v)=edge (F A) (F B) v := by
  rw [affine_formula F (edge A B v),affine_formula F A,affine_formula F B]
  unfold edge
  rw [map_add,map_smul,map_smul]
  module

private theorem triangle_point {A P X : Space} {k q : ℝ} (hk : k∈Icc 0 1) (hq : q∈Icc 0 1) :
    edge A (edge X P q) k ∈ sector X A P := by
  rw [sector,corner_sweep]
  refine ⟨1-k,k*q,sub_nonneg.mpr hk.2,mul_nonneg hk.1 hq.1,?_,?_⟩
  · nlinarith only [mul_nonneg hk.1 (sub_nonneg.mpr hq.2)]
  · unfold edge; module

open private sector_cases from Trefoil.MovingFocusFourAttachments

theorem FocalInteriorGeometry.earlier_lateral_obstructs_events
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c j x : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c)
    (G : LateralHit (affineKnot K F) j x D.apexLevel)
    (span : t<a+1) (aj : a<j) (jc : j<c) (xp : 0<x) (left : x<D.apexLevel) :
    ∃ ε>0, ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E →
      ∃ s∈Ioo E.a (E.D.cut C.i).1, K.curve s∈C.attachmentSectors := by
  obtain ⟨η,pos,pierce⟩ := D.earlier_lateral_pierces G aj jc xp left
  obtain ⟨d,dp,cutNear⟩ := localized_cut_parameters_near K span pos
  refine ⟨min η d,lt_min pos dp,?_⟩
  intro E C loc
  have anc : E.a=a := loc.anchor
  subst a
  have label := C.active_site_eq loc
  subst c
  let l := (E.D.cut C.i).1
  let r := (E.D.cut C.i).2
  obtain ⟨_,li,ir,rL⟩ := E.D.order C.i C.site
  have lr := li.trans ir
  have close := cutNear E.D loc.bracket.2.1.le
    (fun j => (loc.support j).trans (ball_subset_ball (min_le_right ..))) C.i C.site
  have bl : dist E.b t<η := by
    rw [Real.dist_eq,abs_lt]
    have mn := min_le_left η d
    have times := E.times
    have br := loc.bracket
    constructor <;> linarith [br.1,br.2.2.2,times.2.1,times.2.2.1,times.2.2.2.1,times.2.2.2.2.1]
  obtain ⟨hv,hw⟩ := C.event_crossing_parameters
  have cross := congrArg F C.crossing
  simp only [affine_edge_image] at cross
  obtain ⟨s,hs,q,hq,k,hk,hit⟩ := pierce l r E.b (close l (left_mem_Icc.mpr lr.le))
    (close r (right_mem_Icc.mpr lr.le)) bl li C.v (Ioo_subset_Icc_self hv) C.w hw cross
  let X := edge (K.curve l) (K.curve r) C.v
  have orig : K.curve s=edge (K.curve E.a) (edge X (K.curve l) q) k := by
    apply F.injective
    dsimp only [X]
    simp only [affine_edge_image]
    exact hit
  have mem : K.curve s∈sector X (K.curve E.a) (K.curve l) :=
    orig ▸ triangle_point (Ioo_subset_Icc_self hk) hq
  refine ⟨s,hs,?_⟩
  rcases sector_cases mem with first|second|⟨g,h,lt,inside⟩
  · exact ((curve_distinct_short K hs.1 (by linarith [D.apex_time.2,hs.2,li])) first).elim
  · exact ((curve_distinct_short K hs.2 (by linarith [D.apex_time.2,hs.1,li])).symm second).elim
  · exact mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨lt,Or.inl inside⟩⟩⟩

theorem FocalInteriorGeometry.no_clear_event_with_earlier_site
    {K : AnalyticKnot} {F : Space ≃ᵃ[ℝ] Space} {a t c j : ℝ}
    (D : FocalInteriorGeometry (affineKnot K F) a t c) (span : t<a+1)
    (noHex : ¬HasTrefoilHexagon K) (spectator : j∈physicalSites K a t) (before : j<c) :
    ∃ ε>0, ∀ (E : Event K) (C : MarkedCrossingChart E.toCrossingWindow),
      LocalizedLoss K a t c ε E → ¬Disjoint C.attachmentSectors C.attachmentExterior := by
  obtain ⟨time,v,hv,hit⟩ := spectator
  let x := v*D.endLevel
  have dp := D.apex_inside.1.trans D.apex_inside.2
  have hx : x∈Ioo 0 D.endLevel := ⟨mul_pos hv.1 dp,by dsimp [x]; nlinarith [mul_pos (sub_pos.mpr hv.2) dp]⟩
  have site : (affineKnot K F).curve j=toSpace (x,0,0) := by
    have h := congrArg F hit
    rw [affine_edge_image] at h
    change (affineKnot K F).curve j=edge ((affineKnot K F).curve a) ((affineKnot K F).curve t) v at h
    rw [h,lateral_at_rail D.anchor,lateral_at_rail D.terminal]
    ext n; fin_cases n <;> simp [edge,toSpace,x,PiLp.smul_apply,PiLp.add_apply]
  have lower := D.before_apex span (fun h => noHex ((hasTrefoilHexagon_affine_iff K F).mp h))
    ⟨time.1,before⟩ hx site
  obtain ⟨G⟩ := D.ordinary j x time hx lower.ne site
  obtain ⟨ε,ep,bad⟩ := D.earlier_lateral_obstructs_events G span time.1 before hx.1 lower
  refine ⟨ε,ep,?_⟩
  intro E C loc clear
  obtain ⟨s,hs,inside⟩ := bad E C loc
  exact disjoint_left.mp clear inside (Or.inl (Or.inl ⟨s,Ioo_subset_Icc_self hs,rfl⟩))

end
end Trefoil.FocusCases
