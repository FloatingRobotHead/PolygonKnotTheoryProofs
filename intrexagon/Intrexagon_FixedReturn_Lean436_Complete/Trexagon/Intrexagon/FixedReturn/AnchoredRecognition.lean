import Intrexagon.FixedReturn.AnchoredConeGeometry
import NondevelopableTemplate

/-!
# Original trefoil recognition with anchored cutting planes

The source-resolution proofs here reuse the existing local comparison argument
with its actual noncollinearity requirements exposed.  All triples of the four
cutting-plane marks contain a return endpoint.  No globally good plane, old
main theorem, or unproved recognition supply is assumed.
-/

namespace Trefoil.FixedReturn
open Set Filter Metric OneHole OneHole.Extraction OneHole.Extraction.CurvedModel
open scoped Topology
open private independent_three height_edge from GoodPlaneExtraction
open private Turns off_plane_resolution off_seg reverse_seg from SixSourceResolutions
noncomputable section

theorem source_resolutions_at_cut {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
      ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
        r<b+h ∧ b+h<a+1 ∧ Disjoint (seg (K.curve a) (K.curve (b+h))) (seg (K.curve l) (K.curve r)) ∧
        ∃ s∈Ioo (0:ℝ) 1, ∃ t∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) s-edge (K.curve l) (K.curve r) t=z • deriv K.curve b := by
  obtain ⟨v,hv,w,hw,cross⟩ := pair.cross
  let P := edge (K.curve a) (K.curve b) w
  have hL : P = edge (K.curve l) (K.curve r) v := cross.symm
  have hA : P = edge (K.curve a) (K.curve b) w := rfl
  obtain ⟨_,_,rb,short,_,⟨j,_,old⟩,_⟩ := pair
  have dirs : LinearIndependent ℝ ![K.curve r-K.curve l,K.curve b-K.curve a] := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    have H := Fintype.linearIndependent_iff.mp old ![0,x 0,x 1] (by
      simpa [Fin.sum_univ_three,Fin.sum_univ_two] using! hx)
    fin_cases i
    · exact H 1
    · exact H 2
  have hP : G.normal P=G.level := by rw [hA,height_edge,ha,hb]; ring
  have hl : G.normal (K.curve l)=G.level := by
    rw [hL,height_edge,hr] at hP
    have zero : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination hP
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hv.2.ne'))
  have trans := independent_three (G.transverse b hb) (by rw [map_sub,hr,hl,sub_self])
    (by rw [map_sub,hb,ha,sub_self]) dirs
  have ends : ∀ᶠ h in 𝓝 (0:ℝ), b+h∈Ioo r (a+1) :=
    (continuousAt_const.add continuousAt_id).eventually (isOpen_Ioo.mem_nhds (by
      simpa using! (show b ∈ Ioo r (a+1) from ⟨rb,short⟩)))

  filter_upwards [ends,source_crossing_resolutions K hv hw (hL.symm.trans hA) trans] with h bound res
  intro off
  obtain ⟨s,hs,t,ht,z,eq,sign,unique⟩ := res
  refine ⟨bound.1,bound.2,Set.disjoint_left.mpr ?_,s,hs,t,ht,z,sign off,eq⟩
  rintro _ ⟨u,rfl⟩ ⟨v',hit⟩
  change edge (K.curve l) (K.curve r) v'=edge (K.curve a) (K.curve (b+h)) u at hit
  have zz := (unique u v' 0 (by rw [hit,sub_self,zero_smul])).2.2
  have pos := sign off
  rw [←zz,mul_zero] at pos
  exact (lt_irrefl _ pos)

theorem source_matches_straight {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r : ℝ} (G : AnchoredGoodCut K (t 0) (t 5))
    (a : G.normal (K.curve (t 0))=G.level) (b : G.normal (K.curve (t 5))=G.level)
    (left : G.normal (K.curve l)=G.level) (right : G.normal (K.curve r)=G.level)
    (wall : OffPlaneResolution (K.curve ∘ t) G.normal G.level) (family : SourceResolutions K t l r) :
    ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → AmbientIsotopic (resolvedTrace K t h) (straightTrace K t h) := by
  let B := K.curve (t 5)
  let V := deriv K.curve (t 5)
  let v := K.curve ∘ t
  let y (h : ℝ) := K.curve (t 5+h)
  let z (h : ℝ) := B+h • V
  obtain ⟨ε,hε,same⟩ := one_type_per_half_ball wall
  have cy : Continuous y := (K.analytic.contDiff (n:=1)).continuous.comp (continuous_const.add continuous_id)
  have cz : Continuous z := by dsimp [z]; fun_prop
  have by0 : y 0∈ball (v 5) ε := by simpa [v,y] using! hε
  have bz0 : z 0∈ball (v 5) ε := by simpa [v,z,B] using! hε
  have d : G.normal V≠0 := G.transverse (t 5) b
  filter_upwards [cy.continuousAt.eventually (isOpen_ball.mem_nhds by0),
    cz.continuousAt.eventually (isOpen_ball.mem_nhds bz0),family] with h hy hz src
  intro nonzero
  obtain ⟨_,_,_,i,hi,j,_,u,hit,eq⟩ := src nonzero
  have e := congrArg G.normal eq
  have coord : i*(G.normal (y h)-G.level)=u*G.normal V := by
    simp only [edge,map_sub,map_add,map_smul,smul_eq_mul,a,left,right] at e
    change i*(G.normal (K.curve (t 5+h))-G.level)=u*G.normal (deriv K.curve (t 5))
    linear_combination e
  have zz : G.normal (z h)-G.level=h*G.normal V := by simp [z,B,b]
  have sg : 0<(G.normal (y h)-G.level)*(G.normal (z h)-G.level) := by
    rw [zz]
    apply pos_of_mul_pos_right (a:=i) _ hi.1.le
    calc
      0 < (h*u)*(G.normal V)^2 := mul_pos hit (sq_pos_of_ne_zero d)
      _ = (i*(G.normal (y h)-G.level))*(h*G.normal V) := by rw [coord]; ring
      _ = _ := by ring
  have cfg : Function.update v 5 (y h)=resolvedVertices K t h := by
    funext i; by_cases eq : i=5
    · subst i; simp [resolvedVertices,y]
    · simp [resolvedVertices,v,Function.update_of_ne eq,eq]
  have eqTrace : vertexTrace v (y h)=resolvedTrace K t h := by rw [vertexTrace,cfg]; rfl
  rw [←eqTrace]; exact same _ hy _ hz sg

theorem source_along_ray {K : AnalyticKnot} {t : Fin 6 → ℝ} {l r : ℝ} (G : AnchoredGoodCut K (t 0) (t 5))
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

private theorem supported_base_triples {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    let p (i : Fin 4) := K.curve ((![a,l,r,b] : Fin 4 → ℝ) i)
    ∀ i j k : Fin 4, i≠j → i≠k → j≠k → Turns (p i) (p j) (p k) := by
  obtain ⟨al,lr,rb,short,⟨v,hv,w,hw,cross⟩,_⟩ := pair
  have height (A B : Space) (j : ℝ) : G.normal (edge A B j)=(1-j)*G.normal A+j*G.normal B := by simp [edge]
  have plane := congrArg G.normal cross
  rw [height,height,ha,hr,hb] at plane
  have hl : G.normal (K.curve l)=G.level := by
    have eq : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination plane
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hv.2.ne'))
  let times : Fin 4 → ℝ := ![a,l,r,b]
  let p (i : Fin 4) := K.curve (times i)
  have base (i) : G.normal (p i)=G.level := by fin_cases i <;> first | exact ha | exact hl | exact hr | exact hb
  have ordered : StrictMono times := by
    apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> first | exact al | exact lr | exact rb
  have neq (i j : Fin 4) (ij : i≠j) : p i≠p j := by
    have small (u v : Fin 4) : times u<times v+1 :=
      (ordered.monotone (show u≤3 by omega)).trans_lt (short.trans_le
        (add_le_add_left (ordered.monotone (Fin.zero_le v)) 1))
    rcases lt_or_gt_of_ne ij with h|h
    · exact (curve_distinct_short K (ordered h) (small j i)).symm
    · exact curve_distinct_short K (ordered h) (small i j)
  have tri (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) : Turns (p i) (p j) (p k) := by
    have anchored : times j=a ∨ times j=b ∨ times i=a ∨ times i=b ∨ times k=a ∨ times k=b := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [times]
    exact G.noThree _ _ _ anchored (base j) (base i) (base k)
      (neq _ _ ij) (neq _ _ jk.symm) (neq _ _ ik.symm)
  exact tri

set_option maxHeartbeats 1000000 in

theorem curved_resolutions_of_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, G.normal (K.curve s)≠G.level ∧ G.normal (K.curve f)≠G.level ∧ CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) ∧ OffPlaneResolution (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) G.normal G.level ∧ OtherEdgesDisjoint (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) 2 ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,s,l,r,f,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) x-edge (K.curve l) (K.curve r) y=z • deriv K.curve b := by
  obtain ⟨s,hs,f,hf,z,hz,single,rims,⟨ε,he,hit,ind⟩,N,nA,nE,flatdisk⟩ := curved
  have resolve := source_resolutions_at_cut pair G ha hr hb
  have tri := supported_base_triples pair G ha hr hb
  obtain ⟨al,lr,rb,short,⟨v,hv,w,hw,cross⟩,_⟩ := pair
  have height (A B : Space) (j : ℝ) : G.normal (edge A B j)=(1-j)*G.normal A+j*G.normal B := by simp [edge]
  have plane := congrArg G.normal cross
  rw [height,height,ha,hr,hb] at plane
  have hl : G.normal (K.curve l)=G.level := by
    have eq : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination plane
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hv.2.ne'))
  let times : Fin 4 → ℝ := ![a,l,r,b]
  let p (i : Fin 4) := K.curve (times i)
  have base (i) : G.normal (p i)=G.level := by fin_cases i <;> first | exact ha | exact hl | exact hr | exact hb
  have offF : G.normal (K.curve f)≠G.level := by
    intro bad
    let M := basisOfLinearIndependentOfCardEqFinrank ind
      (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
    have bv := coe_basisOfLinearIndependentOfCardEqFinrank ind
      (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
    have vanish (i : Fin 3) : G.normal (M i)=0 := by
      rw [show M i=![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] i from congrFun bv i]
      fin_cases i <;> simp [map_sub,ha,hr,hb,bad]
    have e := congrArg G.normal (M.sum_repr (deriv K.curve b))
    simp only [map_sum,map_smul,vanish,smul_zero,Finset.sum_const_zero] at e
    exact G.transverse b hb e.symm
  have offE : G.normal (K.curve s)≠G.level := by
    intro flat
    have eq := congrArg G.normal hit
    change G.normal (edge _ _ _)=_ at eq
    rw [height] at eq
    simp only [map_add,map_smul,smul_eq_mul,flat,ha,hb,hr] at eq
    have zero : (1-ε)*(G.normal (K.curve f)-G.level)=0 := by linear_combination -eq
    exact offF (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr he.2.ne')))
  let W (h : ℝ) (i : Fin 6) := K.curve ((![a,s,l,r,f,b+h] : Fin 6 → ℝ) i)
  have cW : Continuous W := by
    apply continuous_pi; intro i
    apply (K.analytic.contDiff (n:=1)).continuous.comp
    fin_cases i <;> dsimp <;> fun_prop
  have start : W 0=![p 0,K.curve s,p 1,p 2,K.curve f,p 3] := by
    funext i; fin_cases i <;> simp [W,p,times]
  obtain ⟨isolated,good⟩ := curved_hexagon_embedded_near_isolated p (K.curve s) (K.curve f) G.normal G.level base offE offF tri rims
  have cfg : K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)=![p 0,K.curve s,p 1,p 2,K.curve f,p 3] := by funext i; fin_cases i <;> rfl
  have wall : OffPlaneResolution (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) G.normal G.level := by
    rw [show K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)=![p 0,K.curve s,p 1,p 2,K.curve f,p 3] from by funext i; fin_cases i <;> rfl]
    apply off_plane_resolution (v:=![p 0,K.curve s,p 1,p 2,K.curve f,p 3]) 2 3 (by decide) (by decide) G.normal G.level ha hl hr
      (off_seg (X:=p 0) (Y:=p 1) (Z:=p 2) (tri 0 1 2 (by decide) (by decide) (by decide)))
    exact good
  rw [←start] at good
  have bound : ∀ᶠ h in 𝓝 (0:ℝ), f<b+h := (continuousAt_const.add continuousAt_id).eventually
    (isOpen_Ioi.mem_nhds (by simpa using! hf.2))
  have cert : CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) :=
    ⟨z,hz,single,rims,N,N (K.curve b),by simpa only [map_sub] using! mul_neg_of_pos_of_neg nA nE,
      fun y hy => sub_eq_zero.mp (by simpa only [map_sub] using! flatdisk y hy)⟩
  refine ⟨s,hs,f,hf,offE,offF,cert,wall,cfg.symm ▸ isolated,?_⟩
  filter_upwards [(cW.tendsto 0).eventually good,resolve,bound] with h stable resolved last
  intro nonzero
  obtain ⟨_,width,disj,sign⟩ := resolved nonzero
  have apart : Disjoint (seg (W h 2) (W h 3)) (seg (W h 5) (W h 0)) := by
    change Disjoint _ (seg (K.curve (b+h)) (K.curve a)); rw [reverse_seg (K.curve (b+h))]; exact disj.symm
  refine ⟨?_,width,stable apart,sign⟩
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> first | exact hs.1 | exact hs.2 | exact lr | exact hf.1 | exact last

theorem curved_chamber_of_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ (marks : Fin 6 → ℝ), StrictMono marks ∧ marks 5<marks 0+1 ∧
      Function.Injective (polygonMap (K.curve ∘ marks)) ∧
      ∃ (E F B' : Space), Nonempty (Chamber (K.curve a) E (K.curve l) (K.curve r) F B') ∧
        LinearIndependent ℝ ![K.curve a-B',K.curve r-B',F-B'] ∧
        AmbientIsotopic (range (polygonMap (K.curve ∘ marks)))
          (range (polygonMap (![K.curve a,E,K.curve l,K.curve r,F,B'] : Fin 6 → Space))) := by
  obtain ⟨s,hs,f,hf,ne,nf,cert,wall,_,raw⟩ :=
    curved_resolutions_of_piercing pair G ha hr hb curved
  obtain ⟨al,lr,rb,short,⟨v,hv,w,hw,cross⟩,_⟩ := pair
  have e := congrArg G.normal cross
  simp only [edge,map_add,map_smul,smul_eq_mul,ha,hb,hr] at e
  have hl := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (1-v)*(G.normal (K.curve l)-G.level)=0 by linear_combination e)).resolve_left (sub_pos.mpr hv.2).ne')
  let t : Fin 6 → ℝ := ![a,s,l,r,f,b]
  have family : SourceResolutions K t l r := by
    filter_upwards [raw] with u ok; intro un
    have upd : Function.update t 5 (t 5+u)=![a,s,l,r,f,b+u] := by funext i; fin_cases i <;> rfl
    rw [upd]; exact ok un
  let D := K.curve b-K.curve f
  have nd : G.normal D≠0 := by
    dsimp [D]; rw [map_sub,hb]; exact sub_ne_zero.mpr nf.symm
  have near := source_along_ray (t:=t) G ha hb hl hr wall family nd
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  obtain ⟨h,ok,hp⟩ := ((near.filter_mono nhdsWithin_le_nhds).and pos).exists
  obtain ⟨u,src,matchK⟩ := ok hp.ne'
  let B' := K.curve b+h • D
  let W : Fin 6 → Space := ![K.curve a,K.curve s,K.curve l,K.curve r,K.curve f,B']
  have upd : Function.update (K.curve ∘ t) 5 B'=W := by funext i; fin_cases i <;> rfl
  have chamber := chamber_of_curved_piercing hv hw cross G.normal ha hl ne
    (curve_distinct_short K al (by linarith)).symm cert hp
  refine ⟨Function.update t 5 (t 5+u),src.1,src.2.1,src.2.2.1,K.curve s,K.curve f,B',chamber,?_,?_⟩
  · have base := G.noThree b a r (by tauto) hb ha hr (curve_distinct_short K ((al.trans lr).trans rb) short).symm
        (curve_distinct_short K rb (by linarith)).symm (curve_distinct_short K (al.trans lr) (by linarith))
    apply Fintype.linearIndependent_iff.mpr
    intro c eq i
    simp only [Fin.sum_univ_three] at eq
    change c 0 • (K.curve a-B') + c 1 • (K.curve r-B') + c 2 • (K.curve f-B')=0 at eq
    have comb : c 0 • (K.curve a-K.curve b)+c 1 • (K.curve r-K.curve b)+
      (h*c 0+h*c 1+(1+h)*c 2) • (K.curve f-K.curve b)=0 := by
      calc _ = _ := by dsimp [B',D]; module
           _ = 0 := eq
    have test := congrArg G.normal comb
    simp only [map_add,map_smul,map_sub,ha,hr,hb,sub_self,smul_zero,zero_add,map_zero,smul_eq_mul,mul_zero,zero_add] at test
    have cf := (mul_eq_zero.mp test).resolve_right (sub_ne_zero.mpr nf)
    rw [cf,zero_smul,add_zero] at comb
    have bzero := Fintype.linearIndependent_iff.mp base ![c 0,c 1] (by simpa [Fin.sum_univ_two] using! comb)
    have c0 : c 0=0 := bzero 0
    have c1 : c 1=0 := bzero 1
    simp only [c0,c1,mul_zero,zero_add] at cf
    have c2 := (mul_eq_zero.mp cf).resolve_left (show 1+h≠0 by linarith)
    fin_cases i <;> assumption
  · change AmbientIsotopic (resolvedTrace K t u) (range (polygonMap W))
    change AmbientIsotopic _ (range (polygonMap (Function.update (K.curve ∘ t) 5 B'))) at matchK
    rwa [upd] at matchK

/-- A curved original-arc certificate supplies an original inscribed trefoil,
using only the anchored cutting-plane condition. -/
theorem trefoil_of_curvedSix {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : AnchoredGoodCut K a b)
    (hr : G.normal (K.curve r) = G.level)
    (curved : CurvedSix K a l r b) : HasTrefoilHexagon K := by
  obtain ⟨marks, ordered, span, embedded, E, F, B', ⟨chamber⟩, independent, motion⟩ :=
    curved_chamber_of_piercing pair G G.left_hit hr G.right_hit
      (curved_rims_single_piercing curved)
  obtain ⟨_, mirror, trefoil⟩ := Nondevelopable.chamber_trefoil chamber independent
  exact hexagon_of_cyclic_source_order K marks ordered span embedded mirror (motion.trans trefoil)

/-- Uniform original-arc cone extraction under the manuscript's weaker plane
condition. Every final vertex is on the original analytic curve. -/
theorem original_arc_cone_collision_supplies_hexagon
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      ¬Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
        (shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε '' originalArc K r b) →
      HasTrefoilHexagon K := by
  obtain ⟨δ, hd, geometry⟩ := original_arc_collision_curvedSix cut
  exact ⟨δ, hd, fun ε he hit => trefoil_of_curvedSix cut.geometry G cut.hits.2 (geometry ε he hit)⟩

/-- Absence of an original inscribed trefoil clears the original cone at every
sufficiently small positive contraction scale. -/
theorem original_arcs_clear_at_all_small_scales
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      Disjoint (AlignedCut.sweep (K.curve a) (originalArc K a l))
        (shifted ((1/2 : ℝ) • (K.curve b+K.curve r)) ε '' originalArc K r b) := by
  classical
  obtain ⟨δ, hd, extract⟩ := original_arc_cone_collision_supplies_hexagon cut
  refine ⟨δ, hd, fun ε he => ?_⟩
  by_contra hit
  exact noHexagon (extract ε he hit)

/-- The orientation needed when clearing the early original arc from the late
cone. The bound works for every positive point-dependent scale below it. -/
theorem early_arc_clears_late_cone_at_all_small_scales
    {K : AnalyticKnot} {a l r b : ℝ} {G : AnchoredGoodCut K a b}
    (cut : OriginalArcCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo (0 : ℝ) δ,
      Disjoint
        (shifted ((1/2 : ℝ) • (K.curve a+K.curve l)) ε '' originalArc K a l)
        (AlignedCut.sweep (K.curve b) (originalArc K r b)) := by
  have reverseNoHexagon : ¬HasTrefoilHexagon (EndpointBall.reverseSource K) :=
    fun hexagon => noHexagon (trexagon_of_reversed_source hexagon)
  obtain ⟨δ, hd, clear⟩ := original_arcs_clear_at_all_small_scales cut.reverse reverseNoHexagon
  refine ⟨δ, hd, fun ε he => ?_⟩
  have reversed := (clear ε he).symm
  rw [reverse_originalArc, reverse_originalArc] at reversed
  simpa only [EndpointBall.reverseSource, neg_neg] using reversed

end
end Trefoil.FixedReturn
