import TrexagonCompat
import CurvedModelCoordinates
import SideSourceModel

namespace Trefoil.OneHole.Extraction.CurvedModel
open Set Filter
open scoped Topology
noncomputable section

private theorem in_disk {B R F : Space} {y z b : ℝ}
    (yp : 0≤y) (zp : 0≤z) (bp : 0≤b) (sum : y+z+b=1) :
    y • R+z • F+b • B ∈ triangleDisk B R F := by
  by_cases eq : z=1
  · have y0 : y=0 := by linarith
    have b0 : b=0 := by linarith
    exact ⟨(0,1),by simp [edge,eq,y0,b0]⟩
  have pos : 0<1-z := sub_pos.mpr (lt_of_le_of_ne (by linarith) eq)
  let j := y/(1-z)
  have hj : j∈Icc (0:ℝ) 1 := ⟨div_nonneg yp pos.le,(div_le_one pos).mpr (by linarith)⟩
  have coef : (1-z)*j=y := by dsimp [j]; field_simp
  refine ⟨(⟨j,hj⟩,⟨z,zp,by linarith⟩),?_⟩
  change edge (edge B R j) F z = _
  unfold edge
  rw [smul_add,smul_smul,smul_smul,coef,show (1-z)*(1-j)=b by nlinarith [coef,sum]]
  abel

theorem chamber_of_curved_piercing {A E L R F B : Space} {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cross : edge L R v=edge A B w)
    (N : Space →L[ℝ] ℝ) {c : ℝ} (na : N A=c) (nl : N L=c) (ne : N E≠c)
    (al : A≠L)
    (pierce : SingleDiskPiercing (triangleRim A E L) (triangleRim B R F)
      (triangleDisk B R F) A E) {h : ℝ} (hp : 0<h) :
    Nonempty (Chamber A E L R F (B+h • (B-F))) := by
  obtain ⟨z,hz,single,rims,_⟩ := pierce
  let X := edge A E z
  have both : X∈triangleRim A E L ∩ triangleDisk B R F := single ▸ mem_singleton _
  obtain ⟨β,γ,bp,gp,sum,hit⟩ := strict_interior_triangle_weights both.2 (disjoint_left.mp rims both.1)
  let r := (1-z)/z
  let s := β/z
  let t := γ/z
  let d := (1-β-γ)/z
  let l := (1-w)/(1-v)
  let q := v/(1-v)
  let g := w/(1-v)
  have zv := hz.1.ne'
  have vp := sub_pos.mpr hv.2
  have rp : 0<r := div_pos (sub_pos.mpr hz.2) hz.1
  have sp : 0<s := div_pos bp hz.1
  have tp : 0<t := div_pos gp hz.1
  have dp : 0<d := div_pos (by linarith) hz.1
  have lp : 0<l := div_pos (sub_pos.mpr hw.2) vp
  have qp : 0<q := div_pos hv.1 vp
  have gpos : 0<g := div_pos hw.1 vp
  have es : -r+s+t+d=1 := by dsimp [r,s,t,d]; field_simp <;> ring
  have ls : l-q+g=1 := by dsimp [l,q,g]; field_simp <;> ring
  have e : E=(-r) • A+s • R+t • F+d • B := by
    have hvect : z • E=B+β • (R-B)+γ • (F-B)-(1-z) • A := by
      change (1-z) • A+z • E=_ at hit
      rw [←hit]; abel
    calc E = z⁻¹ • (z • E) := by rw [smul_smul,inv_mul_cancel₀ zv,one_smul]
         _ = _ := by rw [hvect]; dsimp only [r,s,t,d]; module
  have el : L=l • A+(-q) • R+g • B := by
    have hvect : (1-v) • L = (1-w) • A+w • B-v • R := by
      change (1-v) • L + v • R = (1-w) • A+w • B at cross
      rw [←cross]; abel
    calc L = (1-v)⁻¹ • ((1-v) • L) := by rw [smul_smul,inv_mul_cancel₀ vp.ne',one_smul]
         _ = _ := by rw [hvect]; dsimp only [l,q,g]; module
  apply chamber_certificate rp sp tp dp lp qp gpos hp _ es ls e el
  apply cross_order_of_clearance rp lp tp dp gpos es ls e el
  intro x hx y j b hy hj hb tot eq
  have on : edge E L x∈triangleRim A E L := Or.inr ⟨⟨x,hx.1.le,hx.2.le⟩,rfl⟩
  have disk : edge E L x∈triangleDisk B R F := eq ▸ in_disk hy hj hb tot
  have same : edge E L x=edge A E z := by
    exact mem_singleton_iff.mp (single ▸ (show _∈triangleRim A E L∩triangleDisk B R F from ⟨on,disk⟩))
  have ht := congrArg N same
  simp only [edge,map_add,map_smul,smul_eq_mul,nl,na] at ht
  have prod : (1-x-z)*(N E-c)=0 := by linear_combination ht
  have xz := (mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr ne)
  have eqv : x • (L-A)=0 := by
    calc _ = edge E L x-edge A E z := by rw [show z=1-x by linarith]; unfold edge; module
         _ = 0 := sub_eq_zero.mpr same
  exact al (sub_eq_zero.mp ((smul_eq_zero.mp eqv).resolve_left hx.1.ne')).symm

theorem curved_chamber_of_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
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
  have near := SideDiagram.source_along_ray (t:=t) G ha hb hl hr wall family nd
  have pos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h := self_mem_nhdsWithin
  obtain ⟨h,ok,hp⟩ := ((near.filter_mono nhdsWithin_le_nhds).and pos).exists
  obtain ⟨u,src,matchK⟩ := ok hp.ne'
  let B' := K.curve b+h • D
  let W : Fin 6 → Space := ![K.curve a,K.curve s,K.curve l,K.curve r,K.curve f,B']
  have upd : Function.update (K.curve ∘ t) 5 B'=W := by funext i; fin_cases i <;> rfl
  have chamber := chamber_of_curved_piercing hv hw cross G.normal ha hl ne
    (curve_distinct_short K al (by linarith)).symm cert hp
  refine ⟨Function.update t 5 (t 5+u),src.1,src.2.1,src.2.2.1,K.curve s,K.curve f,B',chamber,?_,?_⟩
  · have base := G.noThree b a r hb ha hr (curve_distinct_short K ((al.trans lr).trans rb) short).symm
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

theorem curved_source_chamber {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ (marks : Fin 6 → ℝ), StrictMono marks ∧ marks 5<marks 0+1 ∧
      Function.Injective (polygonMap (K.curve ∘ marks)) ∧
      ∃ (E F B' : Space), Nonempty (Chamber (K.curve a) E (K.curve l) (K.curve r) F B') ∧
        LinearIndependent ℝ ![K.curve a-B',K.curve r-B',F-B'] ∧
        AmbientIsotopic (range (polygonMap (K.curve ∘ marks)))
          (range (polygonMap (![K.curve a,E,K.curve l,K.curve r,F,B'] : Fin 6 → Space))) :=
  curved_chamber_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb curved

end
end Trefoil.OneHole.Extraction.CurvedModel
