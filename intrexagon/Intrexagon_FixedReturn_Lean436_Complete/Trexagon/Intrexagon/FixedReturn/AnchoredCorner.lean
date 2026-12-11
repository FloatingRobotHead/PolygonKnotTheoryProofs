import Intrexagon.FixedReturn.AnchoredRecognition
import IntrexagonCorner436

/-!
# Original corner obstructions with anchored good planes

The local side-piercing recognition argument is reused with its exact plane
requirements exposed.  Every required base triple includes a return anchor;
no unanchored noncollinearity or global Intrexagon theorem is used.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction OneHole.Extraction.SideDiagram
open scoped Topology
open private independent_three shift_pair from GoodPlaneExtraction
open private side_embedded_near_isolated off_plane_resolution off_seg reverse_seg
  from SixSourceResolutions
open private supported_base_triples from Intrexagon.FixedReturn.AnchoredRecognition
open private frame_of_piercing vertical_transverse reframe euclidFrame frame_polygon
  from SideSourceModel
noncomputable section

theorem side_resolutions_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (side : SideDiskPiercing K a l r b P) :
    ∃ x y, a<x ∧ x<y ∧ y<l ∧ SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P ∧ OffPlaneResolution (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) G.normal G.level ∧ OtherEdgesDisjoint (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) 3 ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,x,y,l,r,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve b := by
  obtain ⟨x,y,ax,xy,yl,k,hk,single,rims,outside,N,opp,nA,nL,nR,nB,unique,flatdisk⟩ := side
  have resolve := source_resolutions_at_cut pair G ha hr hb
  have tri := supported_base_triples pair G ha hr hb
  let times : Fin 4 → ℝ := ![a,l,r,b]
  let p (i : Fin 4) := K.curve (times i)
  have base (i) : N (p i)=N P := by
    fin_cases i <;> apply sub_eq_zero.mp <;> rw [←map_sub] <;> first | exact nA | exact nL | exact nR | exact nB
  have op : (N (K.curve x)-N P)*(N (K.curve y)-N P)<0 := by simpa only [map_sub] using! opp
  have uniq (t) : N (edge (K.curve x) (K.curve y) t)=N P ↔ t=k := by
    simpa only [map_sub,sub_eq_zero] using! unique t
  obtain ⟨isolated,good⟩ := side_embedded_near_isolated p (K.curve x) (K.curve y) N (N P) k base hk op uniq tri outside
  let W (h : ℝ) (i : Fin 6) := K.curve ((![a,x,y,l,r,b+h] : Fin 6 → ℝ) i)
  have cW : Continuous W := by
    apply continuous_pi; intro i; apply (K.analytic.contDiff (n:=1)).continuous.comp
    fin_cases i <;> dsimp <;> fun_prop
  have start : W 0=![p 0,K.curve x,K.curve y,p 1,p 2,p 3] := by
    funext i; fin_cases i <;> simp [W,p,times]
  have cfg : K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)=![p 0,K.curve x,K.curve y,p 1,p 2,p 3] := by funext i; fin_cases i <;> rfl
  have wall : OffPlaneResolution (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) G.normal G.level := by
    rw [show K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)=![p 0,K.curve x,K.curve y,p 1,p 2,p 3] from by funext i; fin_cases i <;> rfl]
    apply off_plane_resolution (v:=![p 0,K.curve x,K.curve y,p 1,p 2,p 3]) 3 4 (by decide) (by decide) G.normal G.level ha (by
      obtain ⟨v,hv,w,_,cross⟩ := pair.cross
      have e := congrArg G.normal cross
      simp only [edge,map_add,map_smul,smul_eq_mul,ha,hb,hr] at e
      have z : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr hv.2).ne')) hr
      (off_seg (X:=p 0) (Y:=p 1) (Z:=p 2) (tri 0 1 2 (by decide) (by decide) (by decide)))
    exact good
  rw [←start] at good
  have cert : SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P :=
    ⟨k,hk,single,rims,N,N P,op,fun y hy => sub_eq_zero.mp (by simpa only [map_sub] using! flatdisk y hy)⟩
  refine ⟨x,y,ax,xy,yl,cert,wall,cfg.symm ▸ isolated,?_⟩
  filter_upwards [(cW.tendsto 0).eventually good,resolve] with h stable resolved
  intro nz
  obtain ⟨rb,width,disj,sign⟩ := resolved nz
  have apart : Disjoint (seg (W h 3) (W h 4)) (seg (W h 5) (W h 0)) := by
    change Disjoint _ (seg (K.curve (b+h)) (K.curve a))
    rw [reverse_seg (K.curve (b+h))]; exact disj.symm
  refine ⟨?_,width,stable apart,sign⟩
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> first | exact ax | exact xy | exact yl | exact pair.lr | exact rb

theorem side_model_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P) :
    ∃ t : Fin 6 → ℝ, StrictMono t ∧ t 5<t 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ t)) ∧
      ∃ E : Space ≃ᵃ[ℝ] Space, AmbientIsotopic (range (polygonMap (K.curve ∘ t)))
        (E '' range (polygonMap standardVertices)) := by
  obtain ⟨x,y,_,_,_,cert,wall,_,raw⟩ := side_resolutions_of_piercing pair G ha hr hb side
  obtain ⟨al,lr,rb,short,_⟩ := pair
  have base := G.noThree b a r (Or.inr (Or.inl rfl)) hb ha hr (curve_distinct_short K (by linarith) short).symm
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

theorem side_mirror_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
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

theorem side_target_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space} {v w : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v) (pa : P=edge (K.curve a) (K.curve b) w)
    (side : SideDiskPiercing K a l r b P) :
    HasTrefoilHexagon K := by
  obtain ⟨t,order,span,emb,m,input⟩ :=
    side_mirror_of_piercing pair G ha hr hb hv hw pl pa side
  obtain ⟨n,iso⟩ := standard_torus_identification
  have mirrored := reframe (AffineHexagon.mirrorHomeomorph m) iso
  change AmbientIsotopic (AffineHexagon.mirrorPoint m '' _) (AffineHexagon.mirrorPoint m '' torusTrefoil n) at mirrored
  rw [AffineHexagon.mirror_torus] at mirrored
  exact hexagon_of_cyclic_source_order K t order span emb _ (input.trans mirrored)

/-- The manuscript's corner obstruction, with no private-loop assumptions. -/
theorem corner_incidence_supplies_hexagon
    {K : AnalyticKnot} {a l r b s v w : ℝ} {G : AnchoredGoodCut K a b} {P : Space}
    (cut : OriginalArcCut K a l r b G)
    (hs : s∈Ioo a l) (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (pl : P=edge (K.curve l) (K.curve r) v)
    (pa : P=edge (K.curve a) (K.curve b) w)
    (hit : Intrexagon.NewConeAlgebra.StrictIncidence (K.curve a) (K.curve s)
      P (K.curve b) (K.curve r)) : HasTrefoilHexagon K := by
  obtain ⟨al,lr,rb,short⟩ := cut.order
  obtain ⟨gl,gr⟩ := cut.hits
  have ga := G.left_hit
  have gb := G.right_hit
  obtain ⟨k,hk,α,β,γ,ap,bp,gp,total,bary⟩ := hit
  change edge (K.curve a) (K.curve s) k = _ at bary
  have onP : G.normal P=G.level := by simp [pa,edge,ga,gb]; ring
  have onE : G.normal (K.curve s)=G.level := by
    have eq := congrArg G.normal bary
    simp only [edge,map_add,map_smul,ga,gb,gr,onP,smul_eq_mul] at eq
    have rel : k*(G.normal (K.curve s)-G.level)=0 := by
      linear_combination eq + G.level*total
    exact sub_eq_zero.mp ((mul_eq_zero.mp rel).resolve_left hk.1.ne')
  have base := G.noThree b a r (Or.inr (Or.inl rfl)) gb ga gr
    (curve_distinct_short K (by linarith) short).symm
    (curve_distinct_short K rb (by linarith)).symm
    (curve_distinct_short K (al.trans lr) (by linarith))
  have shifted := shift_pair hw.2 base
  rw [←pa] at shifted
  have ind : LinearIndependent ℝ ![deriv K.curve s,K.curve b-P,K.curve r-P] :=
    independent_three (G.transverse s onE)
      (by rw [map_sub,gb,onP,sub_self]) (by rw [map_sub,gr,onP,sub_self]) shifted
  have six := side_six_of_corner_incidence (nonplanar_of_cutGeometry cut.geometry)
    hs hk hw pa ap bp gp total bary ind
  exact side_target_of_piercing cut.geometry G ga gr gb hv hw pl pa
    (side_rims_single_piercing hv hw pl pa ind six)


end
end Trefoil.FixedReturn
