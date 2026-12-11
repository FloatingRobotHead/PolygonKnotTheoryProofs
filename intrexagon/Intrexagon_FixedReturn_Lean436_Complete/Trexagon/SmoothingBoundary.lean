import TrexagonCompat
import FlattenSmoothedDisk

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section

noncomputable def inCutPlane (P B R : Space) (p : ℝ × ℝ) : Space :=
  P + p.1 • (B-P) + p.2 • (R-P)

noncomputable def lowerRim (h : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ h ≤ p.1+p.2 ∧ p.1+p.2 ≤ 1 ∧
    (p.1=0 ∨ p.2=0 ∨ p.1+p.2=h)}

theorem connector_is_lower_rim (P B R : Space) {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 = inCutPlane P B R '' lowerRim h := by
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩
    let m := max |x| h
    have mx : |x|≤m := le_max_left ..
    have mh : h≤m := le_max_right ..
    have top : m≤1 := max_le (abs_le.mpr hx) hh.2
    refine ⟨((m-x)/2,(m+x)/2),?_,rfl⟩
    change 0≤(m-x)/2 ∧ 0≤(m+x)/2 ∧ h≤(m-x)/2+(m+x)/2 ∧
      (m-x)/2+(m+x)/2≤1 ∧ _
    refine ⟨by linarith [le_abs_self x],by linarith [neg_le_abs x],by linarith,by linarith,?_⟩
    by_cases e : |x|≤h
    · right; right; dsimp [m]; rw [max_eq_right e]; ring
    · have hm : m=|x| := max_eq_left (le_of_not_ge e)
      rcases le_total 0 x with pos|neg
      · left; dsimp only; rw [hm,abs_of_nonneg pos]; ring
      · right; left; dsimp only; rw [hm,abs_of_nonpos neg]; ring
  · rintro ⟨⟨u,v⟩,⟨up,vp,lo,hi,edgecase⟩,rfl⟩
    change 0≤u at up; change 0≤v at vp; change h≤u+v at lo; change u+v≤1 at hi
    have mx : max |v-u| h=u+v := by
      rcases edgecase with left|right|base
      · change u=0 at left; subst u; simp [abs_of_nonneg vp,max_eq_left (by linarith : h≤v)]
      · change v=0 at right; subst v; simp [abs_of_nonneg up,max_eq_left (by linarith : h≤u)]
      · change u+v=h at base; rw [←base,max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    refine ⟨v-u,⟨by linarith,by linarith⟩,?_⟩
    unfold Tangle.cornerArc inCutPlane; rw [mx]
    have a : (u+v-(v-u))/2=u := by ring
    have b : (u+v+(v-u))/2=v := by ring
    simp [a,b]

noncomputable def clippedTriangleCoords (h : ℝ) : Set (ℝ × ℝ) :=
  {p | 0≤p.1 ∧ 0≤p.2 ∧ h≤p.1+p.2 ∧ p.1+p.2≤1}

private theorem strict_interior {h : ℝ} {p : ℝ × ℝ} :
    p∈interior (clippedTriangleCoords h) ↔
      0<p.1 ∧ 0<p.2 ∧ h<p.1+p.2 ∧ p.1+p.2<1 := by
  constructor
  · intro hp
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have dp : |ε/2|<ε := by rw [abs_of_nonneg (by positivity)]; linarith
    have shift (a b : ℝ) (ha : |a|<ε) (hb : |b|<ε) :
        (p.1+a,p.2+b)∈clippedTriangleCoords h := by
      apply sub; change max (dist (p.1+a) p.1) (dist (p.2+b) p.2)<ε
      simpa [Real.dist_eq] using! max_lt ha hb
    have zero : |(0:ℝ)|<ε := by simpa using! hε
    have neg : |-(ε/2)|<ε := by simpa using! dp
    obtain ⟨a,_,c,_⟩ := shift (-(ε/2)) 0 neg zero
    obtain ⟨_,b,_,_⟩ := shift 0 (-(ε/2)) zero neg
    obtain ⟨_,_,_,d⟩ := shift (ε/2) 0 dp zero
    dsimp at a b c d
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨a,b,c,d⟩
    let U : Set (ℝ × ℝ) := {q | 0<q.1 ∧ 0<q.2 ∧ h<q.1+q.2 ∧ q.1+q.2<1}
    have op : IsOpen U := by
      change IsOpen ({q : ℝ × ℝ | (0:ℝ)<q.1} ∩ ({q | (0:ℝ)<q.2} ∩
        ({q | h<q.1+q.2} ∩ {q | q.1+q.2<(1:ℝ)})))
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
            (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)))
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (op.mem_nhds ⟨a,b,c,d⟩)
      (fun q k => ⟨k.1.le,k.2.1.le,k.2.2.1.le,k.2.2.2.le⟩))

theorem side_rim_is_frontier (P B R : Space) {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 =
      inCutPlane P B R '' frontier (clippedTriangleCoords h) := by
  have closed : IsClosed (clippedTriangleCoords h) := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
  have boundary : frontier (clippedTriangleCoords h)=
      {p : ℝ × ℝ | 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2=1} ∪ lowerRim h := by
    ext p
    simp only [frontier,closed.closure_eq,mem_diff,strict_interior,mem_union,mem_setOf_eq]
    change (0≤p.1 ∧ 0≤p.2 ∧ h≤p.1+p.2 ∧ p.1+p.2≤1) ∧
        ¬(0<p.1 ∧ 0<p.2 ∧ h<p.1+p.2 ∧ p.1+p.2<1) ↔
      (0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2=1) ∨
      (0≤p.1 ∧ 0≤p.2 ∧ h≤p.1+p.2 ∧ p.1+p.2≤1 ∧ (p.1=0 ∨ p.2=0 ∨ p.1+p.2=h))
    have := hh.2
    constructor
    · rintro ⟨⟨a,b,c,d⟩,notStrict⟩
      by_cases top : p.1+p.2=1
      · exact Or.inl ⟨a,b,top⟩
      · refine Or.inr ⟨a,b,c,d,?_⟩
        by_contra! n
        exact notStrict ⟨lt_of_le_of_ne a n.1.symm,lt_of_le_of_ne b n.2.1.symm,
          lt_of_le_of_ne c n.2.2.symm,lt_of_le_of_ne d top⟩
    · rintro (⟨a,b,k⟩|⟨a,b,c,d,k⟩)
      · exact ⟨⟨a,b,k ▸ hh.2,k.le⟩,fun t => t.2.2.2.ne k⟩
      · refine ⟨⟨a,b,c,d⟩,fun t => ?_⟩
        rcases k with eq|eq|eq
        · exact t.1.ne' eq
        · exact t.2.1.ne' eq
        · exact t.2.2.1.ne' eq
  rw [boundary,image_union,connector_is_lower_rim P B R hh]
  congr 1
  ext x; constructor
  · rintro ⟨u,rfl⟩
    refine ⟨(1-(u:ℝ),(u:ℝ)),⟨sub_nonneg.mpr u.property.2,u.property.1,by dsimp; ring⟩,?_⟩
    dsimp [inCutPlane,edge]; module
  · rintro ⟨⟨u,v⟩,⟨up,vp,total⟩,rfl⟩
    change 0≤u at up; change 0≤v at vp; change u+v=1 at total
    refine ⟨⟨v,vp,by linarith⟩,?_⟩
    dsimp [inCutPlane,edge]; rw [show u=1-v by linarith]; module

noncomputable def clippedSquareCoords (h : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1∈Icc 0 1 ∧ p.2∈Icc 0 1 ∧ h≤p.1+p.2}

private theorem aboveInterior (h : ℝ) :
    interior {p : ℝ × ℝ | h≤p.1+p.2}={p | h<p.1+p.2} := by
  ext p; constructor
  · intro hp
    obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have shift : (p.1-ε/2,p.2) ∈ Metric.ball p ε := by
      change max (dist (p.1-ε/2) p.1) (dist p.2 p.2)<ε
      rw [max_lt_iff,Real.dist_eq,dist_self]; constructor
      · rw [show p.1-ε/2-p.1= -(ε/2) by ring,abs_neg,abs_of_nonneg (by positivity)]; linarith
      · exact hε
    have lo : h≤p.1-ε/2+p.2 := sub shift
    change h<p.1+p.2; linarith
  · intro hp
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset ((isOpen_lt continuous_const
      (continuous_fst.add continuous_snd)).mem_nhds hp) (fun (q : ℝ × ℝ) (k : h<q.1+q.2) => k.le)

private theorem square_frontier {h : ℝ} (hh : h≤1) :
    frontier (clippedSquareCoords h)=
      {p : ℝ × ℝ | (p.1=1 ∧ p.2∈Icc 0 1) ∨ (p.2=1 ∧ p.1∈Icc 0 1)} ∪ lowerRim h := by
  have desc : clippedSquareCoords h=(Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {p | h≤p.1+p.2} := by
    ext p; exact and_assoc.symm
  have closed : IsClosed (clippedSquareCoords h) := desc ▸
    ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  rw [frontier,closed.closure_eq]
  have ins : interior (clippedSquareCoords h)=
      (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) ∩ {p | h<p.1+p.2} := by
    rw [desc,interior_inter,interior_prod_eq,interior_Icc,aboveInterior]
  ext p
  rw [ins]
  change (p.1∈Icc 0 1 ∧ p.2∈Icc 0 1 ∧ h≤p.1+p.2) ∧
      ¬((p.1∈Ioo 0 1 ∧ p.2∈Ioo 0 1) ∧ h<p.1+p.2) ↔
      ((p.1=1 ∧ p.2∈Icc 0 1) ∨ (p.2=1 ∧ p.1∈Icc 0 1)) ∨
       (0≤p.1 ∧ 0≤p.2 ∧ h≤p.1+p.2 ∧ p.1+p.2≤1 ∧ (p.1=0 ∨ p.2=0 ∨ p.1+p.2=h))
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩,e⟩,out⟩
    by_cases U : p.1=1
    · exact Or.inl (.inl ⟨U,c,d⟩)
    by_cases V : p.2=1
    · exact Or.inl (.inr ⟨V,a,b⟩)
    by_cases x : p.1=0
    · exact Or.inr ⟨a,c,e,by linarith,Or.inl x⟩
    by_cases y : p.2=0
    · exact Or.inr ⟨a,c,e,by linarith,Or.inr (.inl y)⟩
    have last : p.1+p.2=h := by
      by_contra z
      exact out ⟨⟨⟨lt_of_le_of_ne a (Ne.symm x),lt_of_le_of_ne b U⟩,
        ⟨lt_of_le_of_ne c (Ne.symm y),lt_of_le_of_ne d V⟩⟩,lt_of_le_of_ne e (Ne.symm z)⟩
    exact Or.inr ⟨a,c,e,last ▸ hh,Or.inr (.inr last)⟩
  · rintro ((⟨U,c,d⟩|⟨V,a,b⟩)|⟨a,c,e,total,x|y|eq⟩)
    · exact ⟨⟨(by rw [U]; exact ⟨zero_le_one,le_rfl⟩),⟨c,d⟩,by linarith⟩,fun k => k.1.1.2.ne U⟩
    · exact ⟨⟨⟨a,b⟩,(by rw [V]; exact ⟨zero_le_one,le_rfl⟩),by linarith⟩,fun k => k.1.2.2.ne V⟩
    · exact ⟨⟨⟨a,by linarith⟩,⟨c,by linarith⟩,e⟩,fun k => k.1.1.1.ne' x⟩
    · exact ⟨⟨⟨a,by linarith⟩,⟨c,by linarith⟩,e⟩,fun k => k.1.2.1.ne' y⟩
    · exact ⟨⟨⟨a,by linarith⟩,⟨c,by linarith⟩,e⟩,fun k => k.2.ne' eq⟩

theorem flat_curved_rim_is_frontier (P B R : Space) {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    (seg B (B+R-P) ∪ seg R (B+R-P)) ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 =
      inCutPlane P B R '' frontier (clippedSquareCoords h) := by
  rw [square_frontier hh.2,image_union,connector_is_lower_rim P B R hh]
  congr 1
  ext x; constructor
  · rintro (⟨u,rfl⟩|⟨u,rfl⟩)
    · refine ⟨(1,(u:ℝ)),Or.inl ⟨rfl,u.property⟩,?_⟩
      dsimp [inCutPlane,edge]; module
    · refine ⟨((u:ℝ),1),Or.inr ⟨rfl,u.property⟩,?_⟩
      dsimp [inCutPlane,edge]; module
  · rintro ⟨⟨u,v⟩,(⟨U,V⟩|⟨V,U⟩),rfl⟩
    · change u=1 at U; subst u
      left; refine ⟨⟨v,V⟩,?_⟩; dsimp [inCutPlane,edge]; module
    · change v=1 at V; subst v
      right; refine ⟨⟨u,U⟩,?_⟩; dsimp [inCutPlane,edge]; module

theorem flatten_boundary_with_formula (A L R B F P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gB : G B=G P) (gR : G R=G P) (off : G F≠G P)
    {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      H 1 '' (triangleDisk B R F ∪ trimmedDisk P B R h)=clippedSquare P B R h ∧
      H 1 '' ((seg B F ∪ seg R F) ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1)=
        inCutPlane P B R '' frontier (clippedSquareCoords h) ∧
      ∃ D : Space →L[ℝ] ℝ, D (R-B)=0 ∧ D (F-B)=1 ∧
        ∀ x, H 1 x=x+max 0 (D (x-B)) • (B+R-P-F) := by
  obtain ⟨H,cf,ci,start,fixed,disk,face,hinge⟩ :=
    flatten_faces_with_formula A L R B F P n ind hv hw cut ret G gB gR off h hh.2
  refine ⟨H,cf,ci,start,disk,?_,hinge⟩
  have side (U : Space) (s : Time) (eq : edge B R s=U) :
      H 1 '' seg U F=seg U (B+R-P) := by
    have line (t : Time) : H 1 (edge U F t)=edge U (B+R-P) t := eq ▸ face s t
    unfold seg; rw [←range_comp]; apply congrArg range; funext t; exact line t
  have arc := connector_is_lower_rim P B R hh
  have fixArc : H 1 '' (Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) =
      Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨⟨u,v⟩,⟨up,vp,lo,hi,_⟩,eq⟩ := arc ▸ hx
      rw [fixed 1 x ⟨u,v,up,vp,lo,hi,eq.symm⟩]; exact hx
    · intro x hx
      obtain ⟨⟨u,v⟩,⟨up,vp,lo,hi,_⟩,eq⟩ := arc ▸ hx
      exact ⟨x,hx,fixed 1 x ⟨u,v,up,vp,lo,hi,eq.symm⟩⟩
  rw [image_union,image_union,fixArc,side B 0 (by simp [edge]),side R 1 (by simp [edge])]
  exact flat_curved_rim_is_frontier P B R hh

theorem flatten_disk_and_boundary (A L R B F P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gB : G B=G P) (gR : G R=G P) (off : G F≠G P)
    {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      H 1 '' (triangleDisk B R F ∪ trimmedDisk P B R h)=clippedSquare P B R h ∧
      H 1 '' ((seg B F ∪ seg R F) ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1)=
        inCutPlane P B R '' frontier (clippedSquareCoords h) := by
  obtain ⟨H,cf,ci,initial,disk,rim,_⟩ := flatten_boundary_with_formula A L R B F P n ind hv hw cut ret G gB gR off hh
  exact ⟨H,cf,ci,initial,disk,rim⟩

end
end Trefoil.OneHole.Extraction
