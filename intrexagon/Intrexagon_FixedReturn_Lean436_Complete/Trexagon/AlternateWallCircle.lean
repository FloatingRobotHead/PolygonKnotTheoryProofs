import TrexagonCompat
import AlternateWallComponents
import Mathlib.Topology.Instances.AddCircle.Real

namespace Trefoil.Tangle
open Set Topology
noncomputable section

local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

noncomputable def triangleCircle (A B C : Time → Space) : AddCircle (3:ℝ) → Space :=
  let clip := projIcc (0:ℝ) 1 zero_le_one
  AddCircle.liftIco 3 0 fun t => if 2≤t then C (clip (t-2)) else
    if 1≤t then B (clip (t-1)) else A (clip t)

theorem triangle_circle (A B C : Time → Space) (ac : Continuous A) (bc : Continuous B)
    (cc : Continuous C) (ai : Function.Injective A) (bi : Function.Injective B) (ci : Function.Injective C)
    (ab : ∀ u v, A u=B v ↔ u=1 ∧ v=0) (bcross : ∀ u v, B u=C v ↔ u=1 ∧ v=0)
    (ca : ∀ u v, C u=A v ↔ u=1 ∧ v=0) :
    IsEmbedding (triangleCircle A B C) ∧ range (triangleCircle A B C) = (range A ∪ range B) ∪ range C := by
  let clip : ℝ → Time := projIcc 0 1 zero_le_one
  have ct : Continuous clip := continuous_projIcc
  have clipped (u : Time) : clip u = u := projIcc_of_mem _ u.property
  have c0 : clip 0 = 0 := clipped 0
  have c1 : clip 1 = 1 := clipped 1
  let suffix (t : ℝ) := if (1:ℝ)≤t then B (clip (t-1)) else A (clip t)
  let F (t : ℝ) := if (2:ℝ)≤t then C (clip (t-2)) else suffix t
  have cs : Continuous suffix :=
    (bc.comp (ct.comp (continuous_id.sub continuous_const))).if_le (ac.comp ct) continuous_const continuous_id (by
      intro t h; change (1:ℝ)=t at h; subst t
      simpa [c0,c1] using! ((ab 1 0).2 ⟨rfl,rfl⟩).symm)
  have cf : Continuous F :=
    (cc.comp (ct.comp (continuous_id.sub continuous_const))).if_le cs continuous_const continuous_id (by
      intro t h; change (2:ℝ)=t at h; subst t
      norm_num [suffix,c0,c1]; exact ((bcross 1 0).2 ⟨rfl,rfl⟩).symm)
  have closed : F 0 = F 3 := by norm_num [F,suffix,c0,c1]; exact ((ca 1 0).2 ⟨rfl,rfl⟩).symm
  let f := AddCircle.liftIco (3:ℝ) 0 F
  have eval {t : ℝ} (h : t∈Ico (0:ℝ) 3) : f (t:AddCircle (3:ℝ))=F t := AddCircle.liftIco_zero_coe_apply h
  have first (u : Time) (h : (u:ℝ)<1) : F u=A u := by
    simp [F,suffix,not_le_of_gt h,clipped,show ¬(2:ℝ)≤u by linarith]
  have second (u : Time) (h : (u:ℝ)<1) : F (1+(u:ℝ))=B u := by
    have l : 1≤1+(u:ℝ) := by linarith [u.property.1]
    have r : ¬2≤1+(u:ℝ) := by linarith
    simp [F,suffix,l,r,clipped]
  have third (u : Time) : F (2+(u:ℝ))=C u := by
    simp [F,show 2≤2+(u:ℝ) by linarith [u.property.1],clipped]
  have cover {t : ℝ} (ht : t∈Ico (0:ℝ) 3) :
      (∃ u : Time, (u:ℝ)<1 ∧ t=u ∧ F t=A u) ∨
      (∃ u : Time, (u:ℝ)<1 ∧ t=1+(u:ℝ) ∧ F t=B u) ∨
      (∃ u : Time, (u:ℝ)<1 ∧ t=2+(u:ℝ) ∧ F t=C u) := by
    by_cases h : t<1
    · let u : Time := ⟨t,ht.1,h.le⟩; exact Or.inl ⟨u,h,rfl,first u h⟩
    by_cases k : t<2
    · let u : Time := ⟨t-1,by constructor <;> linarith⟩
      have small : (u:ℝ)<1 := by change t-1<1; linarith
      have eq : t=1+(u:ℝ) := by dsimp [u]; ring
      exact Or.inr (Or.inl ⟨u,small,eq,eq ▸ second u small⟩)
    · let u : Time := ⟨t-2,by constructor <;> linarith [ht.2]⟩
      have eq : t=2+(u:ℝ) := by dsimp [u]; ring
      exact Or.inr (Or.inr ⟨u,by change t-2<1; linarith [ht.2],eq,eq ▸ third u⟩)
  have fi : InjOn F (Ico (0:ℝ) 3) := by
    intro x hx y hy eq
    rcases cover hx with ⟨u,us,ux,fu⟩|⟨u,us,ux,fu⟩|⟨u,us,ux,fu⟩ <;>
      rcases cover hy with ⟨v,vs,vy,fv⟩|⟨v,vs,vy,fv⟩|⟨v,vs,vy,fv⟩ <;> rw [fu,fv] at eq
    · rw [ux,vy,ai eq]
    · exact (us.ne (congrArg Subtype.val ((ab u v).1 eq).1)).elim
    · exact (vs.ne (congrArg Subtype.val ((ca v u).1 eq.symm).1)).elim
    · exact (vs.ne (congrArg Subtype.val ((ab v u).1 eq.symm).1)).elim
    · rw [ux,vy,bi eq]
    · exact (us.ne (congrArg Subtype.val ((bcross u v).1 eq).1)).elim
    · exact (us.ne (congrArg Subtype.val ((ca u v).1 eq).1)).elim
    · exact (vs.ne (congrArg Subtype.val ((bcross v u).1 eq.symm).1)).elim
    · rw [ux,vy,ci eq]
  let e := AddCircle.equivIco (3:ℝ) 0
  have repr (x : AddCircle (3:ℝ)) : (((e x).val):AddCircle (3:ℝ))=x := e.symm_apply_apply x
  have repmem (x : AddCircle (3:ℝ)) : ((e x).val)∈Ico (0:ℝ) 3 := by simpa using! (e x).property
  have fe (x : AddCircle (3:ℝ)) : f x=F (e x).val := by simpa only [repr] using! (eval (repmem x))
  change IsEmbedding f ∧ range f = _
  refine ⟨((AddCircle.liftIco_zero_continuous closed cf.continuousOn).isClosedEmbedding ?_).isEmbedding,?_⟩
  · intro x y eq
    apply e.injective; apply Subtype.ext; apply fi (repmem x) (repmem y)
    exact (fe x).symm.trans (eq.trans (fe y))
  · ext p
    constructor
    · rintro ⟨x,rfl⟩
      rw [fe]
      rcases cover (repmem x) with ⟨u,_,_,hu⟩|⟨u,_,_,hu⟩|⟨u,_,_,hu⟩
      · exact Or.inl (Or.inl ⟨u,hu.symm⟩)
      · exact Or.inl (Or.inr ⟨u,hu.symm⟩)
      · exact Or.inr ⟨u,hu.symm⟩
    · have ra (u : Time) (h : (u:ℝ)<1) : A u∈range f :=
        ⟨((u:ℝ):AddCircle (3:ℝ)),(eval ⟨u.property.1,by linarith⟩).trans (first u h)⟩
      have rb (u : Time) (h : (u:ℝ)<1) : B u∈range f :=
        ⟨((1+(u:ℝ):ℝ):AddCircle (3:ℝ)),(eval ⟨by linarith [u.property.1],by linarith⟩).trans (second u h)⟩
      have rr (u : Time) (h : (u:ℝ)<1) : C u∈range f :=
        ⟨((2+(u:ℝ):ℝ):AddCircle (3:ℝ)),(eval ⟨by linarith [u.property.1],by linarith⟩).trans (third u)⟩
      rintro ((⟨u,rfl⟩|⟨u,rfl⟩)|⟨u,rfl⟩)
      · rcases u.property.2.eq_or_lt with h|h
        · obtain rfl : u=1 := Subtype.ext h; rw [(ab 1 0).2 ⟨rfl,rfl⟩]; exact rb 0 zero_lt_one
        · exact ra u h
      · rcases u.property.2.eq_or_lt with h|h
        · obtain rfl : u=1 := Subtype.ext h; rw [(bcross 1 0).2 ⟨rfl,rfl⟩]; exact rr 0 zero_lt_one
        · exact rb u h
      · rcases u.property.2.eq_or_lt with h|h
        · obtain rfl : u=1 := Subtype.ext h; rw [(ca 1 0).2 ⟨rfl,rfl⟩]; exact ra 0 zero_lt_one
        · exact rr u h

namespace MarkedBandLoop
open private source_on_band return_on_band from AlternateWallComponents

private theorem line_range (a b : ℝ) :
    range (fun t : Time => AffineMap.lineMap a b (t:ℝ))=uIcc a b := by
  rw [←segment_eq_uIcc,segment_eq_image_lineMap]
  ext x; constructor
  · rintro ⟨t,rfl⟩; exact ⟨t,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩; exact ⟨⟨t,ht⟩,rfl⟩

private theorem line_interior {l r a b t : ℝ} (ha : a∈Icc l r) (hb : b∈Ioo l r)
    (ht : t∈Ioc (0:ℝ) 1) : AffineMap.lineMap a b t∈Ioo l r := by
  rw [AffineMap.lineMap_apply_ring]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.1),mul_pos ht.1 (sub_pos.mpr hb.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2),mul_pos ht.1 (sub_pos.mpr hb.2)]

private theorem circle_at (D : MarkedBandLoop) (z : Time) {a b : ℝ}
    (hA : a∈Icc D.a D.s) (hB : b∈Icc (0:ℝ) 1) (aneq : a≠D.f z) (bneq : D.g z≠b)
    (joint : D.source a=D.returning b) :
    ∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧
      range f=(D.source '' uIcc a (D.f z) ∪ D.returning '' uIcc (D.g z) b) ∪
        range (fun t : Time => D.band (z,t)) := by
  classical
  let x (t : Time) := AffineMap.lineMap a (D.f z) (t:ℝ)
  let y (t : Time) := AffineMap.lineMap (D.g z) b (t:ℝ)
  let A := D.source ∘ x
  let B (t : Time) := D.band (z,t)
  let C := D.returning ∘ y
  have xc : Continuous x := by simp only [x,AffineMap.lineMap_apply_ring]; fun_prop
  have yc : Continuous y := by simp only [y,AffineMap.lineMap_apply_ring]; fun_prop
  have xi : Function.Injective x := fun _ _ eq => Subtype.ext (AffineMap.lineMap_injective ℝ aneq eq)
  have yi : Function.Injective y := fun _ _ eq => Subtype.ext (AffineMap.lineMap_injective ℝ bneq eq)
  have xm (t : Time) : x t∈Icc D.a D.s := (convex_Icc ..).lineMap_mem hA (Ioo_subset_Icc_self (D.fx z)) t.property
  have ym (t : Time) : y t∈Icc (0:ℝ) 1 := (convex_Icc ..).lineMap_mem (Ioo_subset_Icc_self (D.gx z)) hB t.property
  have X0 : x 0=a := by simp [x]
  have X1 : x 1=D.f z := by simp [x]
  have Y0 : y 0=D.g z := by simp [y]
  have Y1 : y 1=b := by simp [y]
  have ab (u v : Time) : A u=B v ↔ u=1 ∧ v=0 := by
    change D.source (x u)=D.band (z,v) ↔ _
    rw [source_on_band D (xm u)]
    exact and_congr_left fun _ => ⟨fun eq => xi (eq.trans X1.symm),fun eq => eq ▸ X1⟩
  have bc (u v : Time) : B u=C v ↔ u=1 ∧ v=0 := by
    change D.band (z,u)=D.returning (y v) ↔ _
    rw [eq_comm,return_on_band D (ym v),and_comm]
    exact and_congr_right fun _ => ⟨fun eq => yi (eq.trans Y0.symm),fun eq => eq ▸ Y0⟩
  have ca (u v : Time) : C u=A v ↔ u=1 ∧ v=0 := by
    change D.returning (y u)=D.source (x v) ↔ _
    constructor
    · intro eq
      have meet := (D.meet _ (xm v) _ (ym u)).1 eq.symm
      constructor
      · by_contra ne
        have uv : (u:ℝ)<1 := lt_of_le_of_ne u.property.2 (fun h => ne (Subtype.ext h))
        have inside : y u∈Ioo (0:ℝ) 1 := by
          change AffineMap.lineMap (D.g z) b (u:ℝ) ∈ _
          rw [←AffineMap.lineMap_apply_one_sub]
          exact line_interior hB (D.gx z) ⟨by linarith,by linarith [u.property.1]⟩
        exact meet.elim (fun h => inside.2.ne h.2) (fun h => inside.1.ne' h.2)
      · by_contra ne
        have uv : 0<(v:ℝ) := lt_of_le_of_ne v.property.1 (fun h => ne (Subtype.ext h.symm))
        have inside := line_interior hA (D.fx z) ⟨uv,v.property.2⟩
        exact meet.elim (fun h => inside.1.ne' h.1) (fun h => inside.2.ne h.1)
    · rintro ⟨rfl,rfl⟩; rw [X0,Y1]; exact joint.symm
  have result := triangle_circle A B C (D.fs.comp xc)
    (D.bs.continuous.comp (continuous_const.prodMk continuous_id)) (D.gs.comp yc)
    (fun u v eq => xi (D.fi (xm u) (xm v) eq))
    (fun u v eq => congrArg Prod.snd (D.bs.injective eq))
    (fun u v eq => yi (D.gi (ym u) (ym v) eq)) ab bc ca
  refine ⟨_,result.1,?_⟩
  rw [result.2,Set.range_comp D.source x,Set.range_comp D.returning y,line_range a (D.f z),line_range (D.g z) b]
  exact union_right_comm _ _ _

theorem component_circles (D : MarkedBandLoop) :
    (∃ f : AddCircle (3:ℝ) → Space, IsEmbedding f ∧ range f=D.early) ∧
    (∃ g : AddCircle (3:ℝ) → Space, IsEmbedding g ∧ range g=D.late) := by
  have ab := ((D.fx 0).1.trans (D.fx 0).2).le
  have left := D.circle_at 1 (left_mem_Icc.mpr ab) (right_mem_Icc.mpr zero_le_one)
    (D.fx 1).1.ne (D.gx 1).2.ne ((D.meet _ (left_mem_Icc.mpr ab) _ (by simp)).2 (Or.inl ⟨rfl,rfl⟩))
  have right := D.circle_at 0 (right_mem_Icc.mpr ab) (left_mem_Icc.mpr zero_le_one)
    (D.fx 0).2.ne' (D.gx 0).1.ne' ((D.meet _ (right_mem_Icc.mpr ab) _ (by simp)).2 (Or.inr ⟨rfl,rfl⟩))
  exact ⟨by simpa only [early,uIcc_of_le (D.fx 1).1.le,uIcc_of_le (D.gx 1).2.le] using! left,
    by simpa only [late,uIcc_of_ge (D.fx 0).2.le,uIcc_of_ge (D.gx 0).1.le] using! right⟩

end MarkedBandLoop

theorem physical_band_sums_of_circles {K : AnalyticKnot} (E : OneHole.Event K) :
    ∃ x∈Ioo E.p E.b, ∃ y∈Ioo E.b E.q, IsUnknot (E.D.family x) ∧ ¬IsUnknot (E.D.family y) ∧
    ∀ s∈({x,y}:Set ℝ), ∃ (M : MarkedBandLoop) (f g : AddCircle (3:ℝ) → Space),
      IsEmbedding f ∧ IsEmbedding g ∧ range f=M.early ∧ range g=M.late ∧
      Disjoint (range f) (range g) ∧ bandSmoothing M.band (E.D.family s)=range f∪range g ∧
      (∀ u : Time, M.band (1,u)∈range f ∧ M.band (0,u)∈range g) ∧
      (∀ p, M.band p∈range f ∪ range g ↔ p.1=0 ∨ p.1=1) ∧
      bandSmoothing (M.band ∘ Prod.swap) (range f∪range g)=E.D.family s := by
  obtain ⟨_,_,_,x,y,_,_,hx,hy,ux,ny,each,_⟩ := physical_smoothing_components_at_loss E
  refine ⟨x,hx,y,hy,ux,ny,?_⟩
  intro s hs
  obtain ⟨M,_,_,_,knot,smoothing,apart,_,_,surgery⟩ := each s hs
  obtain ⟨⟨f,ef,rf⟩,⟨g,eg,rg⟩⟩ := M.component_circles
  refine ⟨M,f,g,ef,eg,rf,rg,rf ▸ rg ▸ apart,?_,?_,?_,?_⟩
  · rwa [rf,rg]
  · intro u; rw [rf,rg]; exact ⟨Or.inr ⟨u,rfl⟩,Or.inr ⟨u,rfl⟩⟩
  · intro p; rw [rf,rg,←smoothing,←knot]; exact (band_surgery_inverse M.bs.injective M.trace).1 p
  · rwa [rf,rg]

end
end Trefoil.Tangle
