import TrexagonCompat
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CategoryWitnesses
import PolygonalBandModel
import AffinePolyhedra

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Filter Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
noncomputable section

abbrev Coordinates := Fin 3 → ℝ
abbrev coordinateMap := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

noncomputable def LocallyPL (f : Space → Coordinates) : Prop :=
  ∀ x, ∃ (U : Set Space) (n : ℕ) (C : Fin n → Set Space) (L : Fin n → Space →ᵃ[ℝ] Coordinates),
    IsOpen U ∧ x ∈ U ∧ U ⊆ ⋃ i, C i ∧ (∀ i, Polyhedral (C i)) ∧
    ∀ i, EqOn f (L i) (U ∩ C i)

noncomputable def MoiseApproximation : Prop :=
  ∀ (T : Space ≃ₜ Coordinates) (ε : ℝ), 0 < ε →
    ∃ V : Space ≃ₜ Coordinates, LocallyPL V ∧
      ∀ x, dist (coordinateMap.symm (V x)) (coordinateMap.symm (T x)) ≤ ε

private theorem sup_boundary {r : ℝ} (hr : 0 < r) : Polyhedral (sphere (0 : Coordinates) r) := by
  let F (i : Fin 3) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  let faces (i : Fin 3) : Set Coordinates := {v | v i ≤ -r} ∪ {v | r ≤ v i}
  have side (i) : Polyhedral (faces i) := (Polyhedral.le (F i) (-r)).union (Polyhedral.ge (F i) r)
  have allFaces : Polyhedral (⋃ i, faces i) := by
    simpa using! Polyhedral.finite_union Finset.univ faces (fun i _ => side i)
  convert! (sup_cube_poly (0 : Coordinates) hr.le).inter allFaces using 1
  ext x
  change dist x 0 = r ↔ dist x 0 ≤ r ∧ x ∈ ⋃ i, faces i
  rw [eq_iff_le_not_lt,dist_pi_lt_iff hr]
  simp only [not_forall,not_lt,Pi.zero_apply,dist_zero_right,Real.norm_eq_abs,
    le_abs,mem_iUnion,faces,mem_union,mem_setOf_eq]
  constructor
  · rintro ⟨le,i,h|h⟩
    · exact ⟨le,i,.inr h⟩
    · exact ⟨le,i,.inl (by linarith)⟩
  · rintro ⟨le,i,h|h⟩
    · exact ⟨le,i,.inr (by linarith)⟩
    · exact ⟨le,i,.inl h⟩

theorem polyhedral_compact_preimage {V : Space ≃ₜ Coordinates} (linear : LocallyPL V)
    {K : Set Coordinates} (compact : IsCompact K) (pk : Polyhedral K) :
    Polyhedral (V ⁻¹' K) := by
  apply polyhedral_of_compact_germs (V.isClosedEmbedding.isCompact_preimage compact)
  intro x _
  obtain ⟨U,n,C,L,op,here,cover,pc,agree⟩ := linear x
  let P i := C i ∩ L i ⁻¹' K
  have pieces (i) : Polyhedral (P i) := (pc i).inter (pk.affine_preimage (L i))
  refine ⟨⋃ i,P i,by simpa using! Polyhedral.finite_union Finset.univ P (fun i _ => pieces i),?_⟩
  filter_upwards [op.mem_nhds here] with y hy
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hy)
    exact mem_iUnion.mpr ⟨i,hi,by change L i y ∈ K; rw [←agree i ⟨hy,hi⟩]; exact h⟩
  · intro h
    obtain ⟨i,hi,hit⟩ := mem_iUnion.mp h
    change V y ∈ K
    rw [agree i ⟨hy,hi⟩]
    exact hit

abbrev CompactifiedSpace := OnePoint Space
abbrev inSpace (x : Space) : CompactifiedSpace := (x : OnePoint Space)

noncomputable def OpenSides {X : Type*} [TopologicalSpace X] (D A B : Set X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ∪ V = Dᶜ ∧ A ⊆ U ∧ B ⊆ V

noncomputable def PolyhedralSplit (A B : Set Space) : Prop :=
  ∃ (D : Set Space) (r : ℝ), 0 < r ∧ Polyhedral D ∧
    Nonempty (sphere (0:Coordinates) r ≃ₜ D) ∧
    OpenSides (inSpace '' D) (inSpace '' A) (inSpace '' B)

theorem split_to_polyhedral (moise : MoiseApproximation) {A B : Set Space}
    (ca : IsCompact A) (cb : IsCompact B) (split : SphereSeparated A B) : PolyhedralSplit A B := by
  obtain ⟨T,r,δ,rp,dp,stable⟩ := cube_separation_survives_approximation ca cb split
  obtain ⟨V,pl,close⟩ := moise T (δ/2) (half_pos dp)
  have near (x) : dist (V x) (T x) < δ := by
    apply (dist_pi_le_iff dist_nonneg).mpr (fun i => ?_) |>.trans_lt ((close x).trans_lt (half_lt_self dp))
    rw [dist_eq_norm,dist_eq_norm]
    exact PiLp.norm_apply_le (coordinateMap.symm (V x) - coordinateMap.symm (T x)) i
  obtain ⟨first,second⟩ := stable V (fun x _ => near x)
  let C := sphere (0 : Coordinates) r
  let D := V ⁻¹' C
  have imageD : V.symm '' C = D := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change V (V.symm z) ∈ C
      simpa using! hz
    · intro hx
      exact ⟨V x,hx,V.symm_apply_apply x⟩
  let I := V ⁻¹' ball 0 r
  let J := V ⁻¹' closedBall 0 r
  have sub : I ⊆ J := preimage_mono ball_subset_closedBall
  have cj : IsCompact J := V.isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)
  refine ⟨D,r,rp,polyhedral_compact_preimage pl (isCompact_sphere _ _) (sup_boundary rp),
    ⟨(V.symm.image C).trans (Homeomorph.setCongr imageD)⟩,
    inSpace '' I,(inSpace '' J)ᶜ,
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball.preimage V.continuous),
    (cj.image OnePoint.continuous_coe).isClosed.isOpen_compl,?_,?_,image_mono first,?_⟩
  · exact disjoint_left.mpr fun _ hi ho => ho (image_mono sub hi)
  · ext z
    induction z using OnePoint.rec with
    | infty => exact iff_of_true (Or.inr OnePoint.infty_notMem_image_coe) OnePoint.infty_notMem_image_coe
    | coe x =>
      change (inSpace x ∈ inSpace '' I ∨ inSpace x ∉ inSpace '' J) ↔ inSpace x ∉ inSpace '' D
      simp only [OnePoint.coe_injective.mem_set_image]
      change dist (V x) 0 < r ∨ ¬dist (V x) 0 ≤ r ↔ dist (V x) 0 ≠ r
      rw [not_le]
      exact ⟨fun h => h.elim LT.lt.ne LT.lt.ne',lt_or_gt_of_ne⟩
  · rintro _ ⟨x,hx,rfl⟩
    intro hit
    have member : x ∈ J := OnePoint.coe_injective.mem_set_image.mp hit
    exact second hx member

abbrev PlaneDisk := closedBall (0 : ℂ) 1
noncomputable def diskRim : Set PlaneDisk := {z | ‖z.val‖ = 1}

noncomputable def SimplePolygon (K : Set Space) : Prop :=
  FiniteSegments K ∧ ∃ f : Circle → Space, IsEmbedding f ∧ range f = K

theorem polygon_of_param {f : CircleMap} (emb : IsEmbedding f) (finite : FiniteSegments (range f)) :
    SimplePolygon (range f) := by
  let e := AddCircle.homeomorphCircle (show (3:ℝ) ≠ 0 by norm_num)
  exact ⟨finite,f ∘ e.symm,emb.comp e.symm.isEmbedding,by rw [range_comp,e.symm.surjective.range_eq,image_univ]⟩

noncomputable def TopologicalDiskBoundary (K : Set Space) : Prop :=
  ∃ f : PlaneDisk → Space, IsEmbedding f ∧ f '' diskRim = K

noncomputable def FiniteTriangles (D : Set Space) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Fin 3 → Space),
    (∀ i, AffineIndependent ℝ (v i)) ∧
    (∀ i j, convexHull ℝ (range (v i)) ∩ convexHull ℝ (range (v j)) =
      convexHull ℝ (range (v i) ∩ range (v j))) ∧
    D = ⋃ i, convexHull ℝ (range (v i))

noncomputable def PolyhedralDiskBoundary (K : Set Space) : Prop :=
  ∃ f : PlaneDisk → Space, IsEmbedding f ∧ f '' diskRim = K ∧ FiniteTriangles (range f)

noncomputable def HarroldDisk : Prop :=
  ∀ K : Set Space, SimplePolygon K → TopologicalDiskBoundary K → PolyhedralDiskBoundary K

theorem disk_to_polyhedral (harrold : HarroldDisk) {K : Set Space} (segs : FiniteSegments K)
    (H : Space ≃ₜ Space) (unk : H '' K = roundCircle) : PolyhedralDiskBoundary K := by
  obtain ⟨L,emb,image⟩ := planar_disk_of_round H unk
  let c : Circle → ℂ := fun z => z.val
  have circle : range c = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨u,rfl⟩
      exact u.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  have loop : SimplePolygon K := ⟨segs,L ∘ c,emb.comp IsEmbedding.subtypeVal,
    by rw [range_comp,circle,image]⟩
  apply harrold K loop
  refine ⟨fun z => L z.val,emb.comp IsEmbedding.subtypeVal,?_⟩
  rw [←image]
  ext x
  constructor
  · rintro ⟨z,h,rfl⟩
    exact ⟨z.val,mem_sphere_zero_iff_norm.mpr h,rfl⟩
  · rintro ⟨z,h,rfl⟩
    exact ⟨⟨z,sphere_subset_closedBall h⟩,mem_sphere_zero_iff_norm.mp h,rfl⟩

end
end TrexagonTransfer.PlanarBand.Direct
