import TrexagonCompat
import SmoothingBoundary
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Trefoil.OneHole.Extraction
open Set Metric
noncomputable section

private noncomputable def margin (D : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  infDist p Dᶜ - infDist p D

private theorem margin_sign {D : Set (ℝ × ℝ)} (cl : IsClosed D)
    (ne : D.Nonempty) (ext : Dᶜ.Nonempty) (p : ℝ × ℝ) :
    (0≤margin D p ↔ p∈D) ∧ (margin D p=0 ↔ p∈frontier D) := by
  by_cases inside : p∈D
  · have z := infDist_zero_of_mem inside
    simp only [margin,z,sub_zero,frontier,cl.closure_eq,mem_diff,inside,true_and]
    refine ⟨iff_true_intro infDist_nonneg,?_⟩
    rw [←mem_closure_iff_infDist_zero ext,closure_compl]
    rfl
  · have pos := (cl.notMem_iff_infDist_pos ne).mp inside
    have z := infDist_zero_of_mem (show p∈Dᶜ from inside)
    simp only [margin,z,zero_sub,frontier,cl.closure_eq,mem_diff,inside,false_and]
    exact ⟨iff_false_intro (by linarith),iff_false_intro (by linarith)⟩

noncomputable def closedRay : Set ℂ := {z | z.im=0 ∧ 0≤z.re}

theorem disk_meridian_coordinates (P B R n : Space) (ind : LinearIndependent ℝ ![n,B-P,R-P])
    (D : Set (ℝ × ℝ)) (cl : IsClosed D) (ne : D.Nonempty) (ext : Dᶜ.Nonempty) :
    ∃ (F : C(Space,ℂ)) (M : Space →L[ℝ] ℝ),
      (∀ x, (F x).im=M (x-P)) ∧
      (∀ x, M (x-P)=0 ↔ x∈inCutPlane P B R '' (univ : Set (ℝ × ℝ))) ∧
      F ⁻¹' {0}=inCutPlane P B R '' frontier D ∧
      F ⁻¹' closedRay=inCutPlane P B R '' D := by
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=![n,B-P,R-P] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N (i : Fin 3) := LinearMap.toContinuousLinearMap (basis.coord i)
  let q (x : Space) := (N 1 (x-P),N 2 (x-P))
  have repr (x : Space) : N 0 (x-P)=0 → inCutPlane P B R (q x)=x := by
    intro h
    have e := basis.sum_repr (x-P)
    rw [Fin.sum_univ_three] at e
    change N 0 (x-P) • basis 0+N 1 (x-P) • basis 1+N 2 (x-P) • basis 2=x-P at e
    rw [h,zero_smul,zero_add,congrFun bv 1,congrFun bv 2] at e
    change N 1 (x-P) • (B-P)+N 2 (x-P) • (R-P)=x-P at e
    change P+_+_=x
    rw [add_assoc,e]; abel
  have coords (u : ℝ × ℝ) (i : Fin 3) : N i (inCutPlane P B R u-P)=
      u.1*(if (1:Fin 3)=i then 1 else 0)+u.2*(if (2:Fin 3)=i then 1 else 0) := by
    have b : B-P=basis 1 := (congrFun bv 1).symm
    have r : R-P=basis 2 := (congrFun bv 2).symm
    rw [show inCutPlane P B R u-P=u.1 • (B-P)+u.2 • (R-P) by unfold inCutPlane; abel,b,r]
    simp [N,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have qcut (u) : q (inCutPlane P B R u)=u := by
    apply Prod.ext
    · change N 1 _=u.1; rw [coords]; simp
    · change N 2 _=u.2; rw [coords]; simp
  have zcut (u) : N 0 (inCutPlane P B R u-P)=0 := by rw [coords]; simp
  have criterion (S : Set (ℝ × ℝ)) (x : Space) :
      x∈inCutPlane P B R '' S ↔ N 0 (x-P)=0 ∧ q x∈S := by
    constructor
    · rintro ⟨u,hu,rfl⟩; exact ⟨zcut u,by rwa [qcut]⟩
    · rintro ⟨z,h⟩; exact ⟨q x,h,repr x z⟩
  have cq : Continuous q := ((N 1).continuous.comp (continuous_id.sub continuous_const)).prodMk
    ((N 2).continuous.comp (continuous_id.sub continuous_const))
  let F : C(Space,ℂ) := ⟨fun x => ⟨margin D (q x),N 0 (x-P)⟩,
    Complex.equivRealProdCLM.symm.continuous.comp
      ((((continuous_infDist_pt Dᶜ).sub (continuous_infDist_pt D)).comp cq).prodMk
        ((N 0).continuous.comp (continuous_id.sub continuous_const)))⟩
  refine ⟨F,N 0,fun _ => rfl,fun x => ?_,?_,?_⟩
  · rw [criterion]; simp
  · ext x; rw [criterion]
    change (⟨margin D (q x),N 0 (x-P)⟩ : ℂ)=0 ↔ _
    rw [Complex.ext_iff]; change (margin D (q x)=0 ∧ N 0 (x-P)=0) ↔ _
    rw [(margin_sign cl ne ext _).2,and_comm]
  · ext x; rw [criterion]
    change (N 0 (x-P)=0 ∧ 0≤margin D (q x)) ↔ _
    rw [(margin_sign cl ne ext _).1]

theorem disk_meridian (P B R n : Space) (ind : LinearIndependent ℝ ![n,B-P,R-P])
    (D : Set (ℝ × ℝ)) (cl : IsClosed D) (ne : D.Nonempty) (ext : Dᶜ.Nonempty) :
    ∃ F : C(Space,ℂ), F ⁻¹' {0}=inCutPlane P B R '' frontier D ∧
      F ⁻¹' closedRay=inCutPlane P B R '' D := by
  obtain ⟨F,_,_,_,zero,ray⟩ := disk_meridian_coordinates P B R n ind D cl ne ext
  exact ⟨F,zero,ray⟩

theorem trimmed_meridian (P B R n : Space) (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    ∃ (F : C(Space,ℂ)) (M : Space →L[ℝ] ℝ), (∀ x, (F x).im=M (x-P)) ∧
      (∀ x, M (x-P)=0 ↔ x∈inCutPlane P B R '' (univ : Set (ℝ × ℝ))) ∧
      F ⁻¹' {0}=seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 ∧
      F ⁻¹' closedRay=trimmedDisk P B R h := by
  have closed : IsClosed (clippedTriangleCoords h) := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
  have ne : (clippedTriangleCoords h).Nonempty := ⟨(1,0),zero_le_one,le_rfl,by simpa using! hh.2,by norm_num⟩
  have outside : (clippedTriangleCoords h)ᶜ.Nonempty := by
    refine ⟨(-1,0),?_⟩; intro inside; exact (by norm_num : ¬(0:ℝ)≤ -1) inside.1
  obtain ⟨F,M,height,plane,zero,ray⟩ := disk_meridian_coordinates P B R n ind _ closed ne outside
  have disk : inCutPlane P B R '' clippedTriangleCoords h=trimmedDisk P B R h := by
    ext x; constructor
    · rintro ⟨⟨u,v⟩,⟨a,b,c,d⟩,rfl⟩; exact ⟨u,v,a,b,c,d,rfl⟩
    · rintro ⟨u,v,a,b,c,d,rfl⟩; exact ⟨(u,v),⟨a,b,c,d⟩,rfl⟩
  exact ⟨F,M,height,plane,zero.trans (side_rim_is_frontier P B R hh).symm,ray.trans disk⟩

theorem side_meridian_single_hit (P B R n X Y : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P]) {h : ℝ} (hh : h∈Icc (0:ℝ) 1)
    (loop : Set Space)
    (pierce : SingleDiskPiercing loop (seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1)
      (trimmedDisk P B R h) X Y) :
    ∃ (F : C(Space,ℂ)) (k : ℝ), k∈Ioo (0:ℝ) 1 ∧
      F ⁻¹' {0}=seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 ∧
      (∀ x∈loop, F x≠0) ∧ loop ∩ (F ⁻¹' closedRay)={edge X Y k} := by
  obtain ⟨F,M,height,plane,zero,ray⟩ := trimmed_meridian P B R n ind hh
  obtain ⟨k,hk,single,apart,_⟩ := pierce
  refine ⟨F,k,hk,zero,?_,by rwa [ray]⟩
  intro x hx z
  apply Set.disjoint_left.mp apart hx
  rw [←zero]
  exact z

theorem square_meridian (P B R n : Space) (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {h : ℝ} (hh : h∈Icc (0:ℝ) 1) :
    ∃ (f : C(Space,ℂ)) (M : Space →L[ℝ] ℝ), (∀ x, (f x).im=M (x-P)) ∧
      f ⁻¹' {0}=inCutPlane P B R '' frontier (clippedSquareCoords h) ∧
      f ⁻¹' closedRay=clippedSquare P B R h := by
  have closed : IsClosed (clippedSquareCoords h) := by
    change IsClosed {p : ℝ × ℝ | p.1∈Icc 0 1 ∧ p.2∈Icc 0 1 ∧ h≤p.1+p.2}
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_Icc.preimage continuous_snd).inter (isClosed_le continuous_const (continuous_fst.add continuous_snd)))
  have ne : (clippedSquareCoords h).Nonempty := ⟨(1,0),⟨zero_le_one,le_rfl⟩,⟨le_rfl,zero_le_one⟩,by simpa using! hh.2⟩
  have outside : (clippedSquareCoords h)ᶜ.Nonempty := by
    refine ⟨(-1,0),?_⟩; intro inside; exact (by norm_num : ¬(0:ℝ)≤ -1) inside.1.1
  obtain ⟨f,M,height,plane,zero,ray⟩ := disk_meridian_coordinates P B R n ind _ closed ne outside
  have sq : inCutPlane P B R '' clippedSquareCoords h=clippedSquare P B R h := by
    ext x; constructor
    · rintro ⟨⟨u,v⟩,⟨a,b,c⟩,rfl⟩; exact ⟨u,a,v,b,c,rfl⟩
    · rintro ⟨u,a,v,b,c,rfl⟩; exact ⟨(u,v),⟨a,b,c⟩,rfl⟩
  exact ⟨f,M,height,zero,ray.trans sq⟩

theorem curved_meridian_single_hit (P B R n X Y : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P]) {h : ℝ} (hh : h∈Icc (0:ℝ) 1)
    (loop boundary tent cap : Set Space) (away : Disjoint loop cap)
    (pierce : SingleDiskPiercing loop boundary tent X Y)
    (H : Space ≃ₜ Space) (disk : H '' (tent ∪ cap)=clippedSquare P B R h)
    (rim : H '' boundary=inCutPlane P B R '' frontier (clippedSquareCoords h)) :
    ∃ (F : C(Space,ℂ)) (k : ℝ), k∈Ioo (0:ℝ) 1 ∧
      F ⁻¹' {0}=boundary ∧ (∀ x∈loop, F x≠0) ∧ loop ∩ (F ⁻¹' closedRay)={edge X Y k} := by
  obtain ⟨f,M,height,zero,ray⟩ := square_meridian P B R n ind hh
  let F := f.comp (⟨H, H.continuous⟩ : C(Space,Space))
  obtain ⟨k,hk,single,apart,_⟩ := pierce
  refine ⟨F,k,hk,?_,?_,?_⟩
  · change H ⁻¹' (f ⁻¹' {0})=_
    rw [zero,←rim,Set.preimage_image_eq _ H.injective]
  · intro x hx z
    have hz : H x∈f ⁻¹' {0} := z
    rw [zero,←rim] at hz
    exact Set.disjoint_left.mp apart hx (by obtain ⟨y,hy,eq⟩ := hz; exact H.injective eq ▸ hy)
  · have pre : F ⁻¹' closedRay=tent ∪ cap := by
      change H ⁻¹' (f ⁻¹' closedRay)=_
      rw [ray,←disk,Set.preimage_image_eq _ H.injective]
    rw [pre,inter_union_distrib_left,single,Set.disjoint_iff_inter_eq_empty.mp away,union_empty]

end
end Trefoil.OneHole.Extraction
