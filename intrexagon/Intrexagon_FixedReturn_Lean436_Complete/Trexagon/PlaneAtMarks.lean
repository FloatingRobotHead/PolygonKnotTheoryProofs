import TrexagonCompat
import PlaneSelection
import ClosedArcClearance

namespace Trefoil.OneHole.Extraction
open Set Filter MeasureTheory Metric
open scoped Topology
abbrev PlaneMarks := Fin 4 → ℝ

private noncomputable def Brackets (K : AnalyticKnot) (I : Set ℝ) (N : Space →L[ℝ] ℝ) (c : ℝ) : Prop :=
  ∃ x∈I, ∃ y∈I, N (K.curve x)-c<0 ∧ 0<N (K.curve y)-c

private theorem choose_good_at_brackets (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (X Y Z : Space →L[ℝ] ℝ) (sep : ∀ v, X v=0 → Y v=0 → Z v=0 → v=0)
    (I : Fin 4 → Set ℝ) (conn : ∀ i, IsPreconnected (I i))
    (p : PlaneParams) (br : ∀ i, Brackets K (I i) (cutNormal X Y Z p) p.2) :
    ∃ (q : PlaneParams) (G : GoodCut K) (s : PlaneMarks),
      G.normal=cutNormal X Y Z q ∧ G.level=q.2 ∧
      ∀ i, s i∈I i ∧ G.normal (K.curve (s i))=G.level := by
  choose x hx y hy neg pos using br
  have cont (v : Space) : Continuous (fun q : PlaneParams => cutNormal X Y Z q v-q.2) := by
    change Continuous (fun q : PlaneParams => Z v+q.1.1*X v+q.1.2*Y v-q.2); fun_prop
  have nb : ∀ᶠ q in 𝓝 p, ∀ i, cutNormal X Y Z q (K.curve (x i))-q.2<0 ∧
                                0<cutNormal X Y Z q (K.curve (y i))-q.2 :=
    eventually_all.mpr (fun i => (((cont _).tendsto p).eventually_lt_const (neg i)).and
      (((cont _).tendsto p).eventually_const_lt (pos i)))
  have freq := mem_closure_iff_frequently.mp (Measure.dense_of_ae (almost_every_plane_good K np X Y Z sep) p)
  obtain ⟨q,⟨G,norm,level⟩,signs⟩ := (freq.and_eventually nb).exists
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have hits (i : Fin 4) : ∃ t∈I i, G.normal (K.curve t)=G.level := by
    apply (conn i).intermediate_value (hx i) (hy i) (G.normal.continuous.comp ck).continuousOn
    rw [norm,level]; exact ⟨(sub_neg.mp (signs i).1).le,(sub_pos.mp (signs i).2).le⟩
  choose s hs e using hits
  exact ⟨q,G,s,norm,level,fun i => ⟨hs i,e i⟩⟩

private theorem assign_heights {w v : ℝ} (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (j : Fin 4) (g : PlaneMarks) :
    ∃ h : PlaneMarks, (∀ i, i≠j → h i=g i) ∧ (1-w)*h 0+w*h 3=(1-v)*h 1+v*h 2 := by
  let k : PlaneMarks := ![1-w,-(1-v),-v,w]
  have ne (i : Fin 4) : k i≠0 := by fin_cases i <;> dsimp [k] <;> linarith [hw.1,hw.2,hv.1,hv.2]
  let d := ∑ i, k i*g i
  let h (i : Fin 4) := g i-(if i=j then d/k j else 0)
  have total : ∑ i, k i*h i=0 := by
    simp only [h,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change d-k j*(d/k j)=0
    field_simp [ne] <;> ring
  refine ⟨h,fun i hi => by simp [h,hi],?_⟩
  rw [Fin.sum_univ_four] at total
  change (1-w)*h 0+ -(1-v)*h 1+ -v*h 2+w*h 3=0 at total
  linarith

theorem good_plane_near_marks {K : AnalyticKnot} (np : ¬ LiesInPlane K)
    (t : PlaneMarks) (j : Fin 4) {v w : ℝ} (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cross : edge (K.curve (t 1)) (K.curve (t 2)) v=edge (K.curve (t 0)) (K.curve (t 3)) w)
    (ind : LinearIndependent ℝ ![deriv K.curve (t j),K.curve (t 2)-K.curve (t 1),
      K.curve (t 3)-K.curve (t 0)]) {δ : ℝ} (hd : 0<δ) :
    ∃ (G : GoodCut K) (s : PlaneMarks), G.normal (deriv K.curve (t j))=1 ∧ ∀ i, |s i-t i|<δ ∧ G.normal (K.curve (s i))=G.level := by
  classical
  let pts (i : Fin 4) := K.curve (t i)
  let V := deriv K.curve (t j)
  let U := pts 2-pts 1
  let W := pts 3-pts 0
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let axes : Fin 3 → Space := ![V,U,W]
  have bv : (basis : Fin 3 → Space)=axes := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (basis.coord i)
  have co (i j : Fin 3) : N i (axes j)=if j=i then 1 else 0 := by
    rw [←bv]; simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have sep (x : Space) (a : N 1 x=0) (b : N 2 x=0) (c : N 0 x=0) : x=0 := by
    have rep := basis.sum_repr x
    rw [Fin.sum_univ_three] at rep
    change N 0 x • basis 0+N 1 x • basis 1+N 2 x • basis 2=x at rep
    simpa [a,b,c] using! rep.symm
  let P := edge (pts 0) (pts 3) w
  let ξ : PlaneMarks := ![0,-v,1-v,0]
  let η : PlaneMarks := ![-w,0,0,1-w]
  have repr (i : Fin 4) : pts i-P=ξ i • U+η i • W := by
    have e : P=edge (pts 1) (pts 2) v := cross.symm
    fin_cases i
    · dsimp [P,edge,ξ,η,U,W]; module
    · rw [e]; dsimp [edge,ξ,η,U,W]; module
    · rw [e]; dsimp [edge,ξ,η,U,W]; module
    · dsimp [P,edge,ξ,η,U,W]; module
  have coords (i : Fin 4) (k : Fin 3) : N k (pts i-P)=ξ i*(if (1:Fin 3)=k then 1 else 0)+
      η i*(if (2:Fin 3)=k then 1 else 0) := by
    rw [repr,map_add,map_smul,map_smul]
    exact congrArg₂ (·+·) (congrArg (ξ i * ·) (co k 1)) (congrArg (η i * ·) (co k 2))
  let f (x : ℝ) := N 0 (K.curve x-P)
  have base (i : Fin 4) : f (t i)=0 := by
    simpa [f,pts,show (2:Fin 3)≠0 by decide] using! coords i 0
  have nv : N 0 V=1 := by simpa [axes] using! co 0 0
  have nn : N 0≠0 := fun e => by simp [e] at nv
  let I (i : Fin 4) := Ioo (t i-δ) (t i+δ)
  have inI (i : Fin 4) : t i∈I i := ⟨by linarith,by linarith⟩
  have free (i : Fin 4) : ∃ u∈I i, f u≠0 := by
    have fin := finite_plane_hits K np (N 0) nn (N 0 P) (t i-δ) (t i+δ)
    obtain ⟨u,hu,no⟩ := ((Ioo_infinite (show t i-δ<t i+δ by linarith)).diff fin).nonempty
    exact ⟨u,hu,fun e => no ⟨Ioo_subset_Icc_self hu,by simpa [f,map_sub,sub_eq_zero] using! e⟩⟩
  choose u hu nz using free
  obtain ⟨h,unchanged,rel⟩ := assign_heights hw hv j (fun i => -f (u i))
  let m := h 2-h 1
  let n := h 3-h 0
  let c := (1-w)*h 0+w*h 3
  let tilt (x : ℝ) := m*N 1 (K.curve x-P)+n*N 2 (K.curve x-P)+c
  have marked (i : Fin 4) : tilt (t i)=h i := by
    change m*N 1 (pts i-P)+n*N 2 (pts i-P)+c=h i
    rw [coords,coords]
    simp only [ite_true,ite_false,show (2:Fin 3)≠1 by decide,show (1:Fin 3)≠2 by decide,mul_one,mul_zero,add_zero,zero_add]
    fin_cases i <;> dsimp [ξ,η,m,n,c] <;> linarith only [rel]
  let par (e : ℝ) : PlaneParams :=
    ((e*m,e*n),N 0 P+(e*m)*N 1 P+(e*n)*N 2 P-e*c)
  let H (e x : ℝ) := cutNormal (N 1) (N 2) (N 0) (par e) (K.curve x)-(par e).2
  have eval (e x : ℝ) : H e x=f x+e*tilt x := by dsimp [H,cutNormal,par,f,tilt]; simp [map_sub]; ring
  have persists (x y : ℝ) (hx : f x<0) (hy : 0<f y) :
      ∀ᶠ e in 𝓝[>] (0:ℝ), H e x<0 ∧ 0<H e y := by
    have lim (s : ℝ) : Tendsto (fun e => H e s) (𝓝[>] (0:ℝ)) (𝓝 (f s)) := by
      simp_rw [eval]; exact (by simpa using! ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
    exact ((lim x).eventually_lt_const hx).and ((lim y).eventually_const_lt hy)
  have atJ : ∃ x∈I j, ∃ y∈I j, f x<0 ∧ 0<f y := by
    let D := ((K.analytic (t j) trivial).contDiffAt (n:=1)).hasStrictDerivAt_deriv (by norm_num)
    have der : HasStrictDerivAt f 1 (t j) := by
      simpa only [f,Function.comp_def,nv,V] using! (N 0).hasStrictFDerivAt.comp_hasStrictDerivAt _ (D.sub_const P)
    let eqv := der.hasStrictFDerivAt_equiv (by norm_num : (1:ℝ)≠0)
    let inv := eqv.localInverse f _ (t j)
    have lim : Tendsto inv (𝓝 0) (𝓝 (t j)) := base j ▸ eqv.localInverse_tendsto
    have ok : ∀ᶠ z in 𝓝 (0:ℝ), f (inv z)=z := base j ▸ eqv.eventually_right_inverse
    obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp ((lim.eventually (isOpen_Ioo.mem_nhds (inI j))).and ok)
    have lo := ball (show -(r/2)∈Metric.ball (0:ℝ) r by simp [Real.dist_eq,abs_of_pos hr]; linarith)
    have hi := ball (show r/2∈Metric.ball (0:ℝ) r by simp [Real.dist_eq,abs_of_pos hr]; linarith)
    exact ⟨_,lo.1,_,hi.1,by rw [lo.2]; linarith,by rw [hi.2]; linarith⟩
  have all (i : Fin 4) : ∀ᶠ e in 𝓝[>] (0:ℝ), Brackets K (I i) (cutNormal (N 1) (N 2) (N 0) (par e)) (par e).2 := by
    by_cases same : i=j
    · subst i; obtain ⟨x,hx,y,hy,l,r⟩ := atJ
      exact (persists x y l r).mono (fun e h => ⟨x,hx,y,hy,h⟩)
    have atMark (e : ℝ) : H e (t i)=e* -(f (u i)) := by rw [eval,base,marked,unchanged _ same,zero_add]
    have lim : Tendsto (fun e => H e (u i)) (𝓝[>] (0:ℝ)) (𝓝 (f (u i))) := by
      simp_rw [eval]; exact (by simpa using! ((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
    have right : ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e := self_mem_nhdsWithin
    rcases lt_or_gt_of_ne (nz i) with neg|pos
    · filter_upwards [right,lim.eventually_lt_const neg] with e ep en
      exact ⟨u i,hu i,t i,inI i,en,show 0<H e (t i) by rw [atMark]; exact mul_pos ep (neg_pos.mpr neg)⟩
    · filter_upwards [right,lim.eventually_const_lt pos] with e ep en
      exact ⟨t i,inI i,u i,hu i,show H e (t i)<0 by rw [atMark]; exact mul_neg_of_pos_of_neg ep (neg_neg_of_pos pos),en⟩
  obtain ⟨e,he⟩ := (eventually_all.mpr all).exists
  obtain ⟨q,G,s,norm,_,hit⟩ := choose_good_at_brackets K np _ _ _ sep I (fun _ => isPreconnected_Ioo) (par e) he
  have xV : N 1 V=0 := by simpa [axes] using! co 1 0
  have yV : N 2 V=0 := by simpa [axes,show (0:Fin 3)≠2 by decide] using! co 2 0
  exact ⟨G,s,by rw [norm]; change N 0 V+q.1.1*N 1 V+q.1.2*N 2 V=1; simp [nv,xV,yV],fun i => ⟨abs_lt.mpr ⟨by linarith [(hit i).1.1],by linarith [(hit i).1.2]⟩,(hit i).2⟩⟩

end Trefoil.OneHole.Extraction
