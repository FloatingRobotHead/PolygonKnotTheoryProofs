import TrexagonCompat
import RegularGeneralBump
import RegularGeneralHeight
import RegularRepairBounds
import RegularPulledMovie
import RegularOrdinarySourceFan
import RegularFixedExterior
import RegularFiniteIsolation
import RegularScaledIsolation

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 2000000

private theorem finite_positive_lower {ι : Type*} [Fintype ι]
    (e : ι → ℝ) (positive : ∀ j, 0<e j) : ∃ d>0, ∀ j, d<e j := by
  classical
  let E : Finset ℝ := insert 1 (Finset.univ.image e)
  have ne : E.Nonempty := ⟨1,Finset.mem_insert_self ..⟩
  have all (v : ℝ) (hv : v∈E) : 0<v := by
    rcases Finset.mem_insert.mp hv with rfl|hv
    · norm_num
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact positive j
  have p := all _ (E.min'_mem ne)
  refine ⟨E.min' ne/2,half_pos p,?_⟩
  intro j
  exact (half_lt_self p).trans_le (E.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)))

private theorem lateral_axis {K : AnalyticKnot} {s x p : ℝ} (G : LateralHit K s x p) :
    K.curve s=toSpace (x,0,0) := by
  have at0 := G.germ.self_of_nhds
  have y0 : K.curve s 1=0 := by simpa using! at0.1
  have z0 : K.curve s 2=0 := by simpa using! at0.2
  ext j
  fin_cases j <;> simp [toSpace,G.level,y0,z0]

theorem regular_general_shortcuts_ambient_finite
    {K : AnalyticKnot} {a t pD : ℝ} {n : ℕ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1))
    (anchor : K.curve a=0) (exposed : Exposed K a)
    (terminal : LateralHit K t 1 pD)
    (c x sheetP : Fin n → ℝ) (distinct : Function.Injective c)
    (sites : ∀ j, c j∈OneHole.Extraction.physicalSites K a t)
    (cover : ∀ s∈OneHole.Extraction.physicalSites K a t, ∃ j, c j=s)
    (G : ∀ j, LateralHit K (c j) (x j) (sheetP j))
    (hx : ∀ j, x j∈Ioo (0:ℝ) 1)
    (coefficient : ∀ j, 1/(pD-1)-x j*(1/(sheetP j-x j))≠0) :
    ∃ δ>0, ∀ l∈Ioo (t-δ) t, ∀ r∈Ioo t (t+δ),
      AmbientIsotopic (shortcut K a l) (shortcut K a r) := by
  classical
  obtain ⟨F,ordinary,_⟩ := ordinary_source_fan ha ht anchor exposed terminal
  obtain ⟨radius,radiuspos,exterior⟩ :=
    F.curved_cuts_marked_movie_preselected ordinary.ne' ha x (fun j => (hx j).1.ne')
  have center (j : Fin n) : F.O+x j • F.V (F.h t)=K.curve (c j) := by
    have term := F.point t (show t∈Icc F.l F.r from ⟨F.lb.le,F.br.le⟩)
    rw [F.origin,anchor] at term
    have term' : F.V (F.h t)=K.curve t := by simpa only [sub_zero] using! term
    rw [F.origin,anchor,zero_add,term',lateral_axis terminal,lateral_axis (G j)]
    ext d
    fin_cases d <;> simp [toSpace,PiLp.smul_apply]
  have beforeFan (j : Fin n) : c j<F.l := F.physicalSite_before_left (sites j)
  have sideWindow (j : Fin n) := regular_general_graph_side_window anchor (hx j) terminal (G j) (coefficient j)
  choose timeWindow timeWindowPos sides using sideWindow
  obtain ⟨sourceRadius,sourceRadiusPos,sourceRadiusSmall⟩ := finite_positive_lower
    (fun j => min (timeWindow j) (min ((c j-a)/2) ((F.l-c j)/2)))
    (fun j => lt_min (timeWindowPos j) (lt_min (half_pos (sub_pos.mpr (sites j).1.1))
      (half_pos (sub_pos.mpr (beforeFan j)))))
  obtain ⟨spaceRadius,spaceRadiusPos,spaceRadiusSmall⟩ :=
    finite_positive_lower (fun j => radius j/8) (fun j => div_pos (radiuspos j) (by norm_num))
  let b := (t+(a+1))/2
  have tb : t<b := by dsimp [b]; linarith [ht.2]
  have ba : b<a+1 := by dsimp [b]; linarith [ht.2]
  obtain ⟨B,ρ,ρpos,sourceSmall,cylinders,disjoint,sourceNormal,sourceClear⟩ :=
    finite_isolated_graph_boxes_at_levels sheetP c x distinct G hx
      (fun j => ⟨(sites j).1.1,(sites j).1.2.trans tb⟩) ba sourceRadiusPos spaceRadiusPos
  have low (j : Fin n) : a<(B j).l := by
    have h := (sourceRadiusSmall j).trans_le ((min_le_right ..).trans (min_le_left ..))
    linarith [(sourceSmall j).1,(sites j).1.1]
  have high (j : Fin n) : (B j).r<F.l := by
    have h := (sourceRadiusSmall j).trans_le ((min_le_right ..).trans (min_le_right ..))
    linarith [(sourceSmall j).2,beforeFan j]
  have actualSide (j : Fin n) := sides j (B j)
    (show c j-timeWindow j<(B j).l by
      linarith [(sourceSmall j).1,(sourceRadiusSmall j).trans_le (min_le_left ..)])
    (show (B j).r<c j+timeWindow j by
      linarith [(sourceSmall j).2,(sourceRadiusSmall j).trans_le (min_le_left ..)])
  have repairs (j : Fin n) := (B j).explicit_contact_repair_general anchor (coefficient j) (hx j)
    terminal (G j) (actualSide j)
  choose ζ ζpos ζsmall ζleft ζright repairWindow repairWindowPos repair using repairs
  let hζ (j : Fin n) : ζ j∈Ioo (0:ℝ) (1/2) := ⟨ζpos j,ζsmall j⟩
  let α (j : Fin n) := LateralGraphBox.innerLeft (ζ j) (hζ j)
  let β (j : Fin n) := LateralGraphBox.innerRight (ζ j) (hζ j)
  let cuts (j : Fin n) : ℝ × ℝ := ((B j).source (α j),(B j).source (β j))
  let L (j : Fin n) := (B j).L+((B j).R-(B j).L)*(ζ j/2)
  let R (j : Fin n) := (B j).L+((B j).R-(B j).L)*(1-ζ j/2)
  have labels (j : Fin n) : α j<β j := by
    change ζ j/2<1-ζ j/2
    linarith [ζsmall j]
  have cutOrder (j : Fin n) : (cuts j).1<c j ∧ c j<(cuts j).2 := by
    have left : α j<(B j).center := by change ζ j/2<(B j).center.val; linarith [ζleft j,ζpos j]
    have right : (B j).center<β j := by change (B j).center.val<1-ζ j/2; linarith [ζright j,ζpos j]
    have l := (B j).source_parameter_strictMono left
    have r := (B j).source_parameter_strictMono right
    dsimp only at l r
    rw [(B j).source_center] at l r
    exact ⟨l,r⟩
  have cutInside (j : Fin n) : Icc (cuts j).1 (cuts j).2⊆Icc (B j).l (B j).r :=
    Icc_subset_Icc ((B j).source (α j)).property.1 ((B j).source (β j)).property.2
  have cutUpper (j : Fin n) : (cuts j).2≤F.l :=
    ((B j).source (β j)).property.2.trans (high j).le
  have cutCover (s : ℝ) (hs : s∈OneHole.Extraction.physicalSites K a t) :
      ∃ j, s∈Ioo (cuts j).1 (cuts j).2 := by
    obtain ⟨j,rfl⟩ := cover s hs
    exact ⟨j,cutOrder j⟩
  have graphConditions (j : Fin n) :=
    (B j).inverse_small_graph_conditions (ρpos j) (ζpos j) (sourceNormal j)
  choose estimateTol estimateTolPos estimates using graphConditions
  have normWindows (j : Fin n) := (B j).repair_small_window anchor terminal (ρpos j)
  choose normWindow normWindowPos normBounds using normWindows
  obtain ⟨tol,tolPos,tolSmall⟩ := finite_positive_lower estimateTol estimateTolPos
  obtain ⟨movieWindow,movieWindowPos,movie⟩ := exterior n cuts cutUpper cutCover ∅ isCompact_empty
    (by simp) tol tolPos
  obtain ⟨δ₀,δ₀pos,δ₀small⟩ := finite_positive_lower
    (fun j => min (repairWindow j) (normWindow j))
    (fun j => lt_min (repairWindowPos j) (normWindowPos j))
  let δ := min δ₀ (min movieWindow (min ((t-F.l)/2) ((b-t)/2)))
  have δpos : 0<δ := lt_min δ₀pos (lt_min movieWindowPos
    (lt_min (half_pos (sub_pos.mpr F.lb)) (half_pos (sub_pos.mpr tb))))
  have δ₀bound : δ≤δ₀ := min_le_left ..
  have movieBound : δ≤movieWindow := (min_le_right ..).trans (min_le_left ..)
  have timeLower : δ≤(t-F.l)/2 :=
    ((min_le_right ..).trans (min_le_right ..)).trans (min_le_left ..)
  have timeUpper : δ≤(b-t)/2 :=
    ((min_le_right ..).trans (min_le_right ..)).trans (min_le_right ..)
  refine ⟨δ,δpos,?_⟩
  intro l hl r hr
  have lFan : F.l<l := by linarith [hl.1,F.lb]
  have rb : r<b := by linarith [hr.2,tb]
  let path : C(Time,ℝ) := ⟨fun u => (1-u.val)*l+u.val*r,by fun_prop⟩
  have pathNear (u : Time) : dist (path u) t<movieWindow := by
    have bounds : l≤path u ∧ path u≤r := by
      change l≤(1-u.val)*l+u.val*r ∧ (1-u.val)*l+u.val*r≤r
      constructor <;> nlinarith [u.property.1,u.property.2,hl.2,hr.1]
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [bounds.1,bounds.2,hl.1,hr.2]
  obtain ⟨H,forward,inverse,initial,fixed,source,chord,small⟩ := movie path pathNear
  have path0 : path 0=l := by simp [path]
  have path1 : path 1=r := by simp [path]
  have sourceCylinder (j : Fin n) (s : ℝ) (hs : s∈Icc (B j).l (B j).r) :
      K.curve s∈(B j).closedCylinder (ρ j) := by
    obtain ⟨z,hz⟩ := (B j).source.surjective ⟨s,hs⟩
    have eq : s=((B j).source z).val := by rw [hz]
    rw [eq]
    change ((B j).chart (K.curve ((B j).source z))).1∈Icc (0:ℝ) 1 ∧
      ‖((B j).chart (K.curve ((B j).source z))).2‖≤ρ j
    rw [(B j).source_exact]
    exact ⟨z.property,(sourceNormal j z).le⟩
  have fixedCut (j : Fin n) (s : ℝ)
      (atEnd : s=(cuts j).1 ∨ s=(cuts j).2) (u : Time) : H u (K.curve s)=K.curve s := by
    have hs : s∈Icc (B j).l (B j).r := by
      rcases atEnd with rfl|rfl
      · exact ((B j).source (α j)).property
      · exact ((B j).source (β j)).property
    apply fixed u _ (Or.inl ?_)
    refine ⟨s,⟨⟨(low j).le.trans hs.1,hs.2.trans (high j).le⟩,?_⟩,rfl⟩
    intro k hit
    by_cases same : k=j
    · subst k
      rcases atEnd with rfl|rfl
      · exact lt_irrefl _ hit.1
      · exact lt_irrefl _ hit.2
    · exact Set.disjoint_left.mp (disjoint j k (Ne.symm same)) (sourceCylinder j s hs)
        (sourceCylinder k s (cutInside k (Ioo_subset_Icc_self hit)))
  let kval (j : Fin n) := 1/(pD-1)-x j*(1/(sheetP j-x j))
  let bump (j : Fin n) := min 1 (ρ j)/(2*(|kval j|+1))
  have bumpPos (j : Fin n) : 0<bump j :=
    div_pos (lt_min zero_lt_one (ρpos j)) (by positivity)
  have amplitude (j : Fin n) : |kval j*bump j|<min 1 (ρ j) := by
    rw [abs_mul,abs_of_pos (bumpPos j)]
    have pos : 0<2*(|kval j|+1) := by positivity
    dsimp [bump]
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ pos).mpr
    have minPos := lt_min zero_lt_one (ρpos j)
    nlinarith [abs_nonneg (kval j)]
  have repaired (j : Fin n) := repair j l
    (show l∈Ioo (t-repairWindow j) t from ⟨by
      linarith [hl.1,(δ₀small j).trans_le (min_le_left ..)],hl.2⟩)
    r (show r∈Ioo t (t+repairWindow j) from ⟨hr.1,by
      linarith [hr.2,(δ₀small j).trans_le (min_le_left ..)]⟩)
    (bump j) (bumpPos j) ((amplitude j).trans_le (min_le_left ..))
  have bounds (j : Fin n) := normBounds j l
    (show l∈Ioo (t-normWindow j) t from ⟨by
      linarith [hl.1,(δ₀small j).trans_le (min_le_right ..)],hl.2⟩)
    r (show r∈Ioo t (t+normWindow j) from ⟨hr.1,by
      linarith [hr.2,(δ₀small j).trans_le (min_le_right ..)]⟩)
  let W (j : Fin n) := ball (K.curve (c j)) (radius j/8)
  have cylinderW (j : Fin n) : (B j).closedCylinder (ρ j)⊆W j :=
    (cylinders j).trans (ball_subset_ball (spaceRadiusSmall j).le)
  have repairCylinder (j : Fin n) (v : Time × Time) :
      (B j).repairPoint l r (kval j) (bump j) (ζ j) v∈(B j).closedCylinder (ρ j) := by
    change ((B j).chart ((B j).chart.symm _)).1∈Icc (0:ℝ) 1 ∧
      ‖((B j).chart ((B j).chart.symm _)).2‖≤ρ j
    rw [Homeomorph.apply_symm_apply]
    refine ⟨v.2.property,?_⟩
    exact ((bounds j).2.2.2 (kval j) (bump j) (ζ j) (ζpos j).le
      ((amplitude j).trans_le (min_le_right ..)) v).le.trans (half_le_self (ρpos j).le)
  have conditions (j : Fin n) :
      (∀ u, StrictMonoOn (fun s => (B j).observation ((H u).symm (K.curve s))) (Icc (B j).l (B j).r)) ∧
      (∀ u, StrictMonoOn (fun z => (B j).observation ((H u).symm
        ((B j).repairedSpatial l r (kval j) (bump j) (ζ j) u z))) (Icc (0:ℝ) 1)) ∧
      (∀ v : Time × Time, |(B j).observation ((H v.1).symm ((B j).repairPoint l r (kval j) (bump j) (ζ j) v))-
        (B j).observation ((B j).repairPoint l r (kval j) (bump j) (ζ j) v)|<((B j).R-(B j).L)*ζ j/4) ∧
      (∀ u s, s∈Icc (B j).l (B j).r → ‖normalProjection ((H u).symm (K.curve s))‖<ρ j) ∧
      (∀ v : Time × Time, ‖normalProjection ((H v.1).symm ((B j).repairPoint l r (kval j) (bump j) (ζ j) v))‖<ρ j) := by
    obtain ⟨d,dSmall,estimate⟩ := small j
    simp only [center] at estimate
    apply estimates j l r (kval j) (bump j) H (W j) d (dSmall.trans (tolSmall j))
      (fun u => (estimate u).2.1) (fun u y hy => ((estimate u).2.2 y hy).trans (tolSmall j))
      (fun y hy => by obtain ⟨s,hs,rfl⟩ := hy; exact cylinderW j (sourceCylinder j s hs))
      (fun v => cylinderW j (repairCylinder j v)) (bounds j).2.2.1
      ((amplitude j).trans_le (min_le_left ..)).le
    intro v
    exact ((bounds j).2.2.2 (kval j) (bump j) (ζ j) (ζpos j).le
      ((amplitude j).trans_le (min_le_right ..)) v).le
  have constructed (j : Fin n) := (B j).actual_pulled_graph_movie a l r (kval j) (bump j)
    (ζ j) (ρ j) (hζ j) (ρpos j) anchor (bounds j).1 H inverse
    (fun u => ⟨fixedCut j _ (Or.inl rfl) u,fixedCut j _ (Or.inr rfl) u⟩)
    (repaired j).1 (by intro u f hf; simpa only [path0] using! chord u f hf)
    (fun v => ((repaired j).2.2.2 v).1) (conditions j).1 (conditions j).2.1
    (conditions j).2.2.1 (conditions j).2.2.2.1 (conditions j).2.2.2.2
  choose M boxeq imageSource qEnds qPoint using constructed
  have gap (j : Fin n) : L j<R j := by dsimp [L,R]; nlinarith [(B j).gap,ζsmall j]
  have Llower (j : Fin n) : (B j).L≤L j := by dsimp [L]; nlinarith [(B j).gap,ζpos j]
  have Rupper (j : Fin n) : R j≤(B j).R := by dsimp [R]; nlinarith [(B j).gap,ζpos j]
  let fractions (j : Fin n) := (L j/(B j).front l,R j/(B j).front l)
  apply RegularResolution.actual_shortcuts_of_graph_movies K a l r cuts fractions
    (fun j => ⟨(low j).le.trans ((B j).source (α j)).property.1,
      (cutUpper j).trans (le_min lFan.le (F.lb.trans hr.1).le)⟩)
    (fun j => ⟨(div_pos ((B j).lower.trans_le (Llower j)) (bounds j).1).le,
      div_lt_div_of_pos_right (gap j) (bounds j).1,
      (div_le_one (bounds j).1).mpr ((Rupper j).trans (bounds j).2.1.le)⟩)
    H forward inverse initial (by simpa only [path0,path1] using! source 1)
    (by intro f hf; simpa only [path0,path1] using! chord 1 f hf) M
  · intro j
    rw [imageSource]
    have inv0 (y : Space) : (H 0).symm y=y := by
      apply (H 0).injective
      rw [Homeomorph.apply_symm_apply,initial]
    simp only [inv0,image_id']
    rfl
  · intro j
    exact imageSource j 1
  · intro j u hu z
    rw [qPoint j u z hu]
    simp only [edge,anchor,smul_zero,zero_add]
    congr 1
    dsimp [fractions,L,R]
    ring
  · intro j
    rintro y ⟨s,hs,rfl⟩
    rw [boxeq]
    have original := (B j).inner_scaled_source_clearance (ρpos j)
      ((B j).source (α j)).property ((B j).source (β j)).property
      ((cutOrder j).1.trans (cutOrder j).2) (sourceClear j) s
      ⟨hs.1.1,hs.1.2.trans (hl.2.trans tb).le⟩ (hs.2 j)
    have cl : (B j).front (cuts j).1=L j := (B j).longitudinal (α j)
    have cr : (B j).front (cuts j).2=R j := (B j).longitudinal (β j)
    change (B j).front ((B j).source (α j))=L j at cl
    change (B j).front ((B j).source (β j))=R j at cr
    simpa only [cl,cr,LateralGraphBox.innerScaledChart] using! original
  · intro j
    rintro y ⟨f,hf,rfl⟩
    rw [boxeq]
    exact (B j).inner_scaled_return_clearance anchor (bounds j).1 (gap j) (ρpos j) (hf.2 j)
  · intro j k ne
    apply (disjoint j k ne).mono
    · rw [boxeq]
      exact (B j).inner_scaled_closed_subset (gap j) (ρpos j) (Llower j) (Rupper j)
    · rw [boxeq]
      exact (B k).inner_scaled_closed_subset (gap k) (ρpos k) (Llower k) (Rupper k)

end
end Trefoil.Cone
