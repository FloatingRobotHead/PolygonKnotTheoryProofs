import TrexagonCompat
import SideCanonicalModel
import AffineHexagonType
import SideCrossingDiagram
import StraightResolutions

namespace Trefoil.OneHole.Extraction.SideDiagram
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem frame_of_piercing {K : AnalyticKnot} {a x y l r b : ℝ} {P : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (base : LinearIndependent ℝ ![K.curve a-K.curve b,K.curve r-K.curve b])
    (side : SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P) :
    ∃ (g : Shape) (q : ℝ) (T : Space ≃ᵃ[ℝ] V), 0<q ∧
      T (K.curve a)=![-g.a,0,0] ∧ T (K.curve x)=![g.u,g.v,1] ∧
      T (K.curve y)=![g.s,g.v,-q] ∧ T (K.curve l)=![0,-g.b,0] ∧
      T (K.curve r)=![0,1,0] ∧ T (K.curve b)=![1,0,0] := by
  let A := K.curve a
  let X := K.curve x
  let Y := K.curve y
  let L := K.curve l
  let R := K.curve r
  let B := K.curve b
  let path := seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L
  change SingleDiskPiercing path (triangleRim P B R) (triangleDisk P B R) X Y at side
  obtain ⟨k,hk,inter,clear,N,c,op,flat⟩ := side
  let Q := edge X Y k
  have both : Q∈path∩triangleDisk P B R := inter ▸ mem_singleton _
  obtain ⟨β,γ,bp,gp,sum,eq⟩ := strict_interior_triangle_weights both.2 (disjoint_left.mp clear both.1)
  have hP : N P=c := flat _ ⟨(0,0),by simp [edge]⟩
  have hB : N B=c := flat _ ⟨(1,0),by simp [edge]⟩
  have hR : N R=c := flat _ ⟨(0,1),by simp [edge]⟩
  have hX : N (X-P)≠0 := by
    rw [map_sub,hP]; intro z; rw [z,zero_mul] at op; exact lt_irrefl _ op
  let α := 1-β-γ
  have hit : edge X Y k=α • P+β • B+γ • R := by
    change Q=_; rw [eq]; dsimp [α]; module
  have total : α+β+γ=1 := by dsimp [α]; ring
  obtain ⟨T,tb,ta,tr,tx,tl,ty⟩ := side_piercing_coordinates_at_marks hv hw pl pa base hk total hit N hX
    (show N (B-P)=0 by rw [map_sub,hB,hP,sub_self]) (show N (R-P)=0 by rw [map_sub,hR,hP,sub_self])
  exact tilted_frame_at hv hw hk (show 0<α by dsimp [α]; linarith) bp gp total T tb ta tr tx tl ty

theorem source_along_ray {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r : ℝ} (G : GoodCut K)
    (a : G.normal (K.curve (t 0))=G.level) (b : G.normal (K.curve (t 5))=G.level)
    (left : G.normal (K.curve l)=G.level) (right : G.normal (K.curve r)=G.level)
    (wall : OffPlaneResolution (K.curve ∘ t) G.normal G.level) (family : SourceResolutions K t l r)
    {D : Space} (transverse : G.normal D≠0) :
    ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → ∃ u, SourceAt K t l r u ∧ AmbientIsotopic
      (resolvedTrace K t u) (vertexTrace (K.curve ∘ t) (K.curve (t 5)+h • D)) := by
  let B := K.curve (t 5)
  let tangent := deriv K.curve (t 5)
  have nz : G.normal tangent≠0 := G.transverse _ b
  let ratio := G.normal D/G.normal tangent
  have rn : ratio≠0 := div_ne_zero transverse nz
  have rt : ratio*G.normal tangent=G.normal D := div_mul_cancel₀ _ nz
  let u (h : ℝ) := h*ratio
  obtain ⟨ε,ep,same⟩ := one_type_per_half_ball wall
  have cu : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa [u] using! (show Continuous u by dsimp [u]; fun_prop).tendsto (0:ℝ)
  have close (E : Space) : ∀ᶠ h : ℝ in 𝓝 0, B+h • E∈ball ((K.curve ∘ t) 5) ε := by
    apply (show Continuous (fun h : ℝ => B+h • E) by fun_prop).continuousAt.eventually
    apply isOpen_ball.mem_nhds; simpa [B] using! ep
  have straightMatch := source_matches_straight G a b left right wall family
  filter_upwards [cu.eventually family,cu.eventually straightMatch,cu.eventually (close tangent),close D] with h src matchK ct cd
  intro hn
  have un : u h≠0 := mul_ne_zero hn rn
  refine ⟨u h,src un,(matchK un).trans (same _ ct _ cd ?_)⟩
  simp only [map_add,map_smul,smul_eq_mul,show G.normal B=G.level from b,b,add_sub_cancel_left]
  change 0<((h*ratio)*G.normal tangent)*(h*G.normal D)
  rw [mul_assoc h,rt]
  exact mul_self_pos.mpr (mul_ne_zero hn transverse)

private theorem vertical_transverse {N : Space →L[ℝ] ℝ} {A R B Z : Space} {a : ℝ}
    {T : Space ≃ᵃ[ℝ] V} (ap : 0<a) (ta : T A=![-a,0,0]) (tr : T R=![0,1,0])
    (tb : T B=![1,0,0]) (na : N A=N B) (nr : N R=N B) (nz : N Z≠0) :
    N (T.linear.symm (![0,0,-1] : V))≠0 := by
  let C := T.linear.symm
  let e : V := ![1,0,0]
  let f : V := ![0,1,0]
  let d : V := ![0,0,-1]
  have diff (U : Space) : C (T U-T B)=U-B := by
    have h : T.linear (U-B)=T U-T B := T.toAffineMap.linearMap_vsub U B
    simp only [←h,C,LinearEquiv.symm_apply_apply]
  have av : T A-T B=(-a-1) • e := by rw [ta,tb]; funext i; fin_cases i <;> simp [e]
  have rv : T R-T B=f-e := by rw [tr,tb]
  have hA := congrArg N (diff A)
  rw [av, map_smul,map_smul,map_sub,na,sub_self] at hA
  have ne : N (C e)=0 := (mul_eq_zero.mp hA).resolve_left (show -a-1≠0 by linarith)
  have hR := congrArg N (diff R)
  rw [rv,map_sub,map_sub,map_sub,nr,sub_self,ne,sub_zero] at hR
  intro zero
  let z := T.linear Z
  have rep : z=(z 0) • e+(z 1) • f+(-(z 2)) • d := by
    funext i; fin_cases i <;> simp [e,f,d]
  have out := congrArg (fun x => N (C x)) rep
  change N (C z)=_ at out
  simp only [C,z,LinearEquiv.symm_apply_apply] at out
  apply nz
  rw [out]; change N (C (_+_+_))=0
  simp only [map_add,map_smul,ne,hR,show N (C d)=0 from zero,smul_zero,add_zero]

private theorem reframe (E : Space ≃ₜ Space) {S U : Set Space} (iso : AmbientIsotopic S U) :
    AmbientIsotopic (E '' S) (E '' U) := by
  obtain ⟨H,cf,ci,start,stop⟩ := iso
  let J (t : Time) := (E.symm.trans (H t)).trans E
  have forward : Continuous (fun p : Time × Space => J p.1 p.2) :=
    E.continuous.comp (cf.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  have backward : Continuous (fun p : Time × Space => (J p.1).symm p.2) :=
    E.continuous.comp (ci.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  refine ⟨J,forward,backward,?_,?_⟩
  · intro x; change E (H _ (E.symm x))=x; rw [start,E.apply_symm_apply]
  · rw [←stop,image_image,image_image]
    apply image_congr; intro x _
    change E (H _ (E.symm (E x)))=E (H _ x)
    rw [E.symm_apply_apply]

private noncomputable def euclidFrame (T : Space ≃ᵃ[ℝ] V) : Space ≃ᵃ[ℝ] Space :=
  T.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv.toAffineEquiv

private theorem frame_polygon (F : Space ≃ᵃ[ℝ] Space) (v : Fin 6 → Space) :
    F '' range (polygonMap v)=range (polygonMap (F ∘ v)) := by
  rw [←range_comp]; apply congrArg range; funext e
  obtain ⟨i,s⟩ := e
  simpa only [Function.comp_apply,polygonMap,edge,AffineMap.lineMap_apply_module] using!
    F.apply_lineMap (v i) (v (i+1)) s.val

theorem side_model_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ E : Space ≃ᵃ[ℝ] Space, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (E '' range (polygonMap standardVertices)) := by
  obtain ⟨x,y,_,_,_,cert,wall,_,raw⟩ := side_resolutions_of_piercing pair G ha hr hb side
  obtain ⟨al,lr,rb,short,_⟩ := pair
  have base := G.noThree b a r hb ha hr (curve_distinct_short K (by linarith) short).symm
    (curve_distinct_short K rb (by linarith)).symm (curve_distinct_short K (al.trans lr) (by linarith))
  obtain ⟨g,q,T,qp,ta,tx,ty,tl,tr,tb⟩ := frame_of_piercing hv hw pl pa base cert
  let t : Fin 6 → ℝ := ![a,x,y,l,r,b]
  have family : SourceResolutions K t l r := by
    filter_upwards [raw] with u ok; intro un
    have upd : Function.update t 5 (t 5+u)=![a,x,y,l,r,b+u] := by funext i; fin_cases i <;> rfl
    rw [upd]; exact ok un
  have e := congrArg G.normal (pl.symm.trans pa)
  simp only [edge,map_add,map_smul,smul_eq_mul,ha,hb,hr] at e
  have hl := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (1-v)*(G.normal (K.curve l)-G.level)=0 by linear_combination e)).resolve_left (sub_pos.mpr hv.2).ne')
  let D := T.linear.symm (![0,0,-1] : V)
  have nd : G.normal D≠0 := vertical_transverse g.ha ta tr tb (ha.trans hb.symm) (hr.trans hb.symm) (G.transverse b hb)
  have near := source_along_ray (t:=t) G ha hb hl hr wall family nd
  obtain ⟨δ,dp,small⟩ := Metric.eventually_nhds_iff.mp near
  let bound := (1-g.dTime)*q
  have bp : 0<bound := mul_pos (sub_pos.mpr (visit_order g).2.1.2) qp
  let h := min bound δ/2
  have hp : 0<h := half_pos (lt_min bp dp)
  have smallH : h<δ := (half_lt_self (lt_min bp dp)).trans_le (min_le_right ..)
  have hh : h∈Ioo 0 bound := ⟨hp,(half_lt_self (lt_min bp dp)).trans_le (min_le_left ..)⟩
  obtain ⟨u,src,matchK⟩ := small (y:=h) (by simpa [Real.dist_eq,abs_of_pos hp] using! smallH) hp.ne'
  let B := K.curve b
  let W := Function.update (K.curve ∘ t) 5 (B+h • D)
  let F := euclidFrame T
  have last : T (B+h • D)=![1,0,-h] := by
    rw [add_comm]
    change T ((h • D)+ᵥB)=_
    calc
      _ = T.linear (h • D)+T B := T.map_vadd' B _
      _ = _ := by
        rw [map_smul,show T.linear D=(![0,0,-1] : V) from T.linear.apply_symm_apply _,show T B=![1,0,0] from tb]
        funext j; fin_cases j <;> simp
  have cfg : F ∘ W=vertices g q h := by
    funext i; ext j
    fin_cases i
    · exact congrFun ta j
    · exact congrFun tx j
    · exact congrFun ty j
    · exact congrFun tl j
    · exact congrFun tr j
    · exact congrFun last j
  have image : F.symm '' range (polygonMap (vertices g q h))=range (polygonMap W) := by
    rw [←cfg,←frame_polygon,image_image]
    simp
  have motion := reframe F.symm.toHomeomorphOfFiniteDimensional (isotopic_standard g qp hh)
  change AmbientIsotopic (F.symm '' _) (F.symm '' _) at motion
  rw [image] at motion
  exact ⟨Function.update t 5 (t 5+u),src.1,src.2.1,src.2.2.1,F.symm,matchK.trans motion⟩

theorem side_source_isotopic_standard {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (np : ¬LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ E : Space ≃ᵃ[ℝ] Space, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (E '' range (polygonMap standardVertices)) :=
  side_model_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb hv hw pl pa side

theorem side_mirror_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (AffineHexagon.mirrorPoint m '' range (polygonMap standardVertices)) := by
  obtain ⟨t,order,span,emb,E,input⟩ :=
    side_model_of_piercing pair G ha hr hb hv hw pl pa side
  have model := model_embedded standardShape (q:=1) (h:=1/4) (by norm_num)
    (by norm_num [standardShape,Shape.dTime])
  obtain ⟨m,aff⟩ := AffineHexagon.affine_image_type E standardVertices model
  exact ⟨t,order,span,emb,m,input.trans aff⟩

theorem side_source_mirror_standard {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (np : ¬LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ m, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (AffineHexagon.mirrorPoint m '' range (polygonMap standardVertices)) :=
  side_mirror_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb hv hw pl pa side

theorem side_target_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P)
    (standard : ∃ n, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil n)) :
    HasTrefoilHexagon K := by
  obtain ⟨t,order,span,emb,m,input⟩ :=
    side_mirror_of_piercing pair G ha hr hb hv hw pl pa side
  obtain ⟨n,iso⟩ := standard
  have mirrored := reframe (AffineHexagon.mirrorHomeomorph m) iso
  change AmbientIsotopic (AffineHexagon.mirrorPoint m '' _) (AffineHexagon.mirrorPoint m '' torusTrefoil n) at mirrored
  rw [AffineHexagon.mirror_torus] at mirrored
  exact hexagon_of_cyclic_source_order K t order span emb _ (input.trans mirrored)

theorem side_standard_suffices {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (np : ¬LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P)
    (standard : ∃ n, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil n)) :
    HasTrefoilHexagon K :=
  side_target_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb hv hw pl pa side standard

theorem main_from_standard_and_curved (transfer : SmoothingTransfer)
    (standard : ∃ n, AmbientIsotopic (range (polygonMap standardVertices)) (torusTrefoil n))
    (curved : ∀ (K : AnalyticKnot) (a l r b : ℝ) (G : GoodCut K), ¬LiesInPlane K →
      NonsplitQuad K a l r b → G.normal (K.curve a)=G.level → G.normal (K.curve r)=G.level →
      G.normal (K.curve b)=G.level → CurvedDiskPiercing K a l r b → HasTrefoilHexagon K) : MainClaim := by
  intro K knotted
  obtain ⟨event⟩ := ordinary_event K knotted
  rcases transfer K knotted event with pair|done
  · obtain ⟨a,l,r,b,G,quad,ha,hr,hb⟩ := good_quad_selection K event knotted pair
    have np := nonplanar_of_knotted K knotted
    obtain ⟨P,⟨v,hv,w,hw,pl,pa⟩,side|curve⟩ := disk_piercing_of_good_cut np quad G ha hr hb
    · exact side_standard_suffices np quad G ha hr hb hv hw pl pa side standard
    · exact curved K a l r b G np quad ha hr hb curve
  · exact done

end
end Trefoil.OneHole.Extraction.SideDiagram
