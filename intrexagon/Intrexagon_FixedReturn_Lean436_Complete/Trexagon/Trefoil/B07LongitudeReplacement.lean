import TrexagonCompat
import Trefoil.B07FiniteFilling
import Trefoil.B07RelativeApproximation

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section
open private collar_buffer compact_buffer singleton_on_outer from Trefoil.B07FiniteFilling

noncomputable def CoincidenceCoverOn {X : Type*} (f : RoundDisk → X) (K : Set RoundDisk) (n : ℕ) : Prop :=
  ∃ A : Fin n → Set (RoundDisk × RoundDisk), (∀ i, IsPreconnected (A i)) ∧
    (∀ i, A i ⊆ diskCoincidences f ∩ (K ×ˢ K)) ∧
    ∀ q ∈ diskCoincidences f ∩ (K ×ˢ K), ∃ i, q∈A i

private noncomputable def scaledSquare (r : Time) (z : Disk) : Disk := ⟨r.val • z.val,
  mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg r.property.1]
    exact mul_le_one₀ r.property.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp z.property))⟩

private noncomputable def scaledPieces {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {f : Disk → Y}
    (p : AffineDiskPieces f) (r : Time) : AffineDiskPieces (f ∘ scaledSquare r) := by
  let L : Plane →ᵃ[ℝ] Plane := r.val • AffineMap.id ℝ Plane
  exact {
    count := p.count
    piece := fun i => Disk ∩ (L ⁻¹' p.piece i)
    convex := fun i => (convex_closedBall ..).inter (Convex.affine_preimage L (p.convex i))
    inside := fun _ _ h => h.1
    cover := fun z => by
      obtain ⟨i,hi⟩ := p.cover (scaledSquare r z)
      exact ⟨i,z.property,hi⟩
    formula := fun i => (p.formula i).comp L
    agrees := fun i z h => p.agrees i (scaledSquare r z) h.2 }

theorem affine_core_coincidences {g F : RoundDisk → Space} (p : AffineDiskPieces (g ∘ squareToRound))
    (r : Time) (hr : 0<r.val) (core : ∀ z : RoundDisk, ‖z.val‖≤r.val → F z=g z) :
    CoincidenceCoverOn F {z : RoundDisk | ‖z.val‖≤r.val} (p.count*p.count) := by
  let ρ := squareToRound ∘ scaledSquare r ∘ squareToRound.symm
  have cr : Continuous ρ := squareToRound.continuous.comp
    ((((continuous_const (y := r.val)).smul continuous_subtype_val).subtype_mk _).comp squareToRound.symm.continuous)
  have inside (z) : ‖(ρ z).val‖≤r.val := by
    rw [show ρ z=squareToRound (scaledSquare r (squareToRound.symm z)) from rfl,squareToRound_norm]
    change ‖r.val • (squareToRound.symm z).val‖≤r.val
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp (squareToRound.symm z).property)
  have onto (z : RoundDisk) (hz : ‖z.val‖≤r.val) : ∃ u, ρ u=z := by
    let y := squareToRound.symm z
    have hy : ‖y.val‖≤r.val := by
      rw [←squareToRound_norm,squareToRound.apply_symm_apply]
      exact hz
    let x : Disk := ⟨r.val⁻¹ • y.val,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,←div_eq_inv_mul]
      exact (div_le_one hr).mpr hy)⟩
    have recover : scaledSquare r x=y := Subtype.ext (by
      change r.val • (r.val⁻¹ • y.val)=y.val
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul])
    refine ⟨squareToRound x,?_⟩
    change squareToRound (scaledSquare r (squareToRound.symm (squareToRound x)))=z
    rw [squareToRound.symm_apply_apply,recover,squareToRound.apply_symm_apply]
  obtain ⟨A,pc,sub,cover⟩ :=
    (scaledPieces p r).coincidence squareToRound id (fun _ _ e => e)
  let Q := Prod.map ρ ρ
  refine ⟨fun i => Q '' A i,fun i => (pc i).image _ (cr.prodMap cr).continuousOn,?_,?_⟩
  · rintro i _ ⟨q,hq,rfl⟩
    refine ⟨?_,inside _,inside _⟩
    change F (ρ q.1)=F (ρ q.2)
    rw [core _ (inside _),core _ (inside _)]
    exact sub i hq
  · rintro ⟨x,y⟩ ⟨hit,hx,hy⟩
    obtain ⟨u,rfl⟩ := onto x hx
    obtain ⟨v,rfl⟩ := onto y hy
    change F (ρ u)=F (ρ v) at hit
    rw [core _ (inside _),core _ (inside _)] at hit
    obtain ⟨i,hi⟩ := cover (u,v) hit
    exact ⟨i,(u,v),hi,rfl⟩

structure FiniteCoreFilling (P : TubeChart) (a b c : ℝ) where
  disk : ProperLongitudeFilling P
  coreCount : ℕ
  coreFinite : CoincidenceCoverOn disk.map {z : RoundDisk | ‖z.val‖≤a} coreCount
  outer : ∀ (r : Time) (w : Angle), b≤r.val → disk.map (diskRay (r,w))=track P (6-4*r.val) w
  unique : ∀ y : RoundDisk, c≤‖y.val‖ → ∀ z, disk.map z=disk.map y → z=y
  pairs : ∀ x y : RoundDisk, x≠y → disk.map x=disk.map y →
    (‖x.val‖≤a ∧ ‖y.val‖≤a) ∨ (a<‖x.val‖ ∧ ‖x.val‖<b) ∨ (a<‖y.val‖ ∧ ‖y.val‖<b)

private theorem finite_core_replacement {P : TubeChart} (ep : IsOpenEmbedding P)
    (f : CollaredExteriorFilling P) {a b c ε : ℝ} (ha : 1/2<a) (ab : a<b) (bc : b<c)
    (hc : c<1) (pos : 0<ε) :
    ∃ D : FiniteCoreFilling P a b c, ∀ z, dist (D.disk.map z) (f.map z)<ε := by
  let W := Homeomorph.refl Space
  obtain ⟨δ,hδ,stable⟩ := stable_longitude_collar f ep W bc hc ((ha.trans ab).trans bc)
  obtain ⟨η,hη,buffer⟩ := collar_buffer f ep W ab (bc.trans hc).le (ha.trans ab)
  obtain ⟨g,cg,⟨p⟩,_,near⟩ := approximate_round_disk f.map f.cont (lt_min (lt_min hδ hη) pos)
  let t (z : RoundDisk) := max 0 (min 1 ((b-‖z.val‖)/(b-a)))
  have ct : Continuous t := by unfold t; fun_prop
  have bound (z) : t z≤1 := max_le zero_le_one (min_le_left _ _)
  let G (z) := AffineMap.lineMap (f.map z) (g z) (t z)
  have cont : Continuous G := by
    simp only [G,AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub ct).smul f.cont).add (ct.smul cg)
  have nearG (z) : dist (G z) (f.map z)<min (min δ η) ε := by
    rw [show G z=AffineMap.lineMap (f.map z) (g z) (t z) from rfl,dist_lineMap_left,
      Real.norm_of_nonneg (le_max_left _ _),dist_comm (f.map z) (g z)]
    exact (mul_le_of_le_one_left dist_nonneg (bound z)).trans_lt (near z)
  have geo (z) := (nearG z).trans_le (min_le_left _ _)
  have outer (z : RoundDisk) (hz : b≤‖z.val‖) : G z=f.map z := by
    have tz : t z=0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_pos.mpr ab).le))
    simp [G,tz]
  have core (z : RoundDisk) (hz : ‖z.val‖≤a) : G z=g z := by
    have tz : t z=1 := by
      change max 0 (min 1 _) = 1
      rw [min_eq_left ((one_le_div (sub_pos.mpr ab)).mpr (sub_le_sub_left hz _)),max_eq_right zero_le_one]
    simp [G,tz]
  obtain ⟨disk,eq,single⟩ := stable G cont outer (fun z _ => (geo z).trans_le (min_le_left _ _))
  have cross (x y : RoundDisk) (hx : ‖x.val‖≤a) (hy : b≤‖y.val‖) : G x≠G y := by
    rw [outer y hy]
    exact (buffer x hx _ ((geo x).trans_le (min_le_right _ _))).2 y hy
  have hpos : 0<a := by linarith
  let r : Time := ⟨a,hpos.le,(ab.trans (bc.trans hc)).le⟩
  refine ⟨⟨disk,_,eq.symm ▸ affine_core_coincidences p r hpos core,?_,eq.symm ▸ single,?_⟩,?_⟩
  · intro s w hs
    rw [eq,outer _ (by simpa only [diskRay_norm] using! hs)]
    exact f.outer s w ((ha.trans ab).le.trans hs)
  · intro x y ne hit
    rw [eq] at hit
    by_cases ix : ‖x.val‖≤a
    · by_cases iy : ‖y.val‖≤a
      · exact .inl ⟨ix,iy⟩
      · exact .inr (.inr ⟨lt_of_not_ge iy,lt_of_not_ge (fun hy => cross x y ix hy hit)⟩)
    · by_cases ox : b≤‖x.val‖
      · by_cases iy : ‖y.val‖≤a
        · exact False.elim (cross y x iy ox hit.symm)
        · by_cases oy : b≤‖y.val‖
          · rw [outer x ox,outer y oy] at hit
            exact False.elim (ne (singleton_on_outer f ep y ((ha.trans ab).trans_le oy) x hit))
          · exact .inr (.inr ⟨lt_of_not_ge iy,lt_of_not_ge oy⟩)
      · exact .inr (.inl ⟨lt_of_not_ge ix,lt_of_not_ge ox⟩)

  · intro z
    change dist (disk.map z) (f.map z)<ε
    rw [eq]
    exact (nearG z).trans_le (min_le_right _ _)

theorem finite_core_for_longitude {P : TubeChart} (ep : IsOpenEmbedding P) (fill : ExteriorFilling P)
    {a b c : ℝ} (ha : 1/2<a) (ab : a<b) (bc : b<c) (hc : c<1) :
    Nonempty (FiniteCoreFilling P a b c) := by
  obtain ⟨f⟩ := collar_exterior_filling ep fill
  obtain ⟨D,_⟩ := finite_core_replacement ep f ha ab bc hc (show (0:ℝ)<1 by norm_num)
  exact ⟨D⟩

theorem finite_core_outside_longitude_neighborhood {P : TubeChart} (ep : IsOpenEmbedding P)
    (fill : ExteriorFilling P) (V : Set Space) (op : IsOpen V) (inc : range (track P 2) ⊆ V) :
    ∃ a b c : ℝ, 1/2<a ∧ a<b ∧ b<c ∧ c<1 ∧ ∃ D : FiniteCoreFilling P a b c,
      (∀ z : RoundDisk, a≤‖z.val‖ → D.disk.map z∈V) ∧
      ∃ A : Fin D.coreCount → Set (RoundDisk × RoundDisk), (∀ i, IsPreconnected (A i)) ∧
        (∀ i, A i ⊆ diskCoincidences D.disk.map) ∧ ∀ x y : RoundDisk,
          D.disk.map x=D.disk.map y → D.disk.map x∉V → ∃ i, (x,y)∈A i := by
  obtain ⟨f⟩ := collar_exterior_filling ep fill
  let S := f.map ⁻¹' Vᶜ
  have bound : ∃ s<1, ∀ z : RoundDisk, f.map z∉V → ‖z.val‖≤s := by
    by_cases non : S.Nonempty
    · have compact : IsCompact S := (op.isClosed_compl.preimage f.cont).isCompact
      obtain ⟨z,hz,maximal⟩ := compact.exists_isMaxOn non (continuous_norm.comp continuous_subtype_val).continuousOn
      refine ⟨‖z.val‖,lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property) ?_,maximal⟩
      intro unit
      obtain ⟨⟨r,w⟩,e⟩ := diskRay_onto z
      have one : r=1 := Subtype.ext ((diskRay_norm (r,w)).symm.trans ((congrArg (fun v : RoundDisk => ‖v.val‖) e).trans unit))
      have boundary : z=boundaryPoint w := by rw [←e,one,diskRay_one]
      exact hz (boundary ▸ (f.boundary w ▸ inc (mem_range_self w)))
    · exact ⟨0,zero_lt_one,fun z h => False.elim (non ⟨z,h⟩)⟩
  obtain ⟨s,hs,cap⟩ := bound
  let a := (max (1/2) s+1)/2
  let b := (a+1)/2
  let c := (b+1)/2
  have less : max (1/2:ℝ) s<1 := max_lt (by norm_num) hs
  have ha : 1/2<a := by dsimp [a]; linarith [le_max_left (1/2:ℝ) s]
  have sa : s<a := by dsimp [a]; linarith [le_max_right (1/2:ℝ) s]
  have ab : a<b := by dsimp [a,b]; linarith
  have bc : b<c := by dsimp [a,b,c]; linarith
  have hc : c<1 := by dsimp [a,b,c]; linarith
  obtain ⟨δ,hd,buffer⟩ := compact_buffer f.map f.cont (Homeomorph.refl Space)
    {z : RoundDisk | a≤‖z.val‖}
    (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact
    Vᶜ op.isClosed_compl (fun z hz outside => (not_le_of_gt (sa.trans_le hz)) (cap z outside))
  obtain ⟨D,near⟩ := finite_core_replacement ep f ha ab bc hc hd
  have inside (z : RoundDisk) (hz : a≤‖z.val‖) : D.disk.map z∈V :=
    not_not.mp (buffer z hz _ (near z))
  obtain ⟨A,pc,sub,cover⟩ := D.coreFinite
  refine ⟨a,b,c,ha,ab,bc,hc,D,inside,A,pc,fun i q hq => (sub i hq).1,?_⟩
  intro x y hit outside
  have small (z : RoundDisk) (hz : D.disk.map z∉V) : ‖z.val‖≤a :=
    le_of_not_ge (fun large => hz (inside z large))
  exact cover (x,y) ⟨hit,small x outside,small y (hit ▸ outside)⟩

structure PolygonalLongitudeCollar (P : TubeChart) where
  ambient : Space ≃ₜ Space
  source : Disk ≃ₜ RoundDisk
  radius : ∀ z : Disk, ‖(source z).val‖=‖z.val‖
  start : ℝ
  half : 1/2≤start
  beforeRim : start<1
  pieces : AffineAnnulusPieces Space start
  marks : ∀ i (z : Disk) (r : Time) (w : Angle), z.val∈pieces.piece i → source z=diskRay (r,w) →
    pieces.formula i z.val=ambient (track P (6-4*r.val) w)

theorem finite_disk_of_polygonal_collar {P : TubeChart} (ep : IsOpenEmbedding P)
    (fill : ExteriorFilling P) (m : PolygonalLongitudeCollar P) :
    ∃ d : ProperLongitudeFilling P, ∃ n, CoincidenceCover d.map n := by
  obtain ⟨f⟩ := collar_exterior_filling ep fill
  let b := (m.start+1)/2
  let c := (b+1)/2
  have ab : m.start<b := by dsimp [b]; linarith [m.beforeRim]
  have bc : b<c := by dsimp [b,c]; linarith [m.beforeRim]
  have hc : c<1 := by dsimp [b,c]; linarith [m.beforeRim]
  obtain ⟨δ,pos,stable⟩ := stable_longitude_collar f ep m.ambient bc hc ((m.half.trans_lt ab).trans bc)
  let F := m.ambient ∘ f.map ∘ m.source
  have fixed (i) (z : Disk) (hz : z.val∈m.pieces.piece i) : F z=m.pieces.formula i z.val := by
    obtain ⟨⟨r,w⟩,e⟩ := diskRay_onto (m.source z)
    have hr : m.start≤r.val := by
      rw [←diskRay_norm (r,w),e,m.radius]
      exact m.pieces.outer i z.val hz
    change m.ambient (f.map (m.source z))=m.pieces.formula i z.val
    rw [m.marks i z r w hz e.symm,←e,f.outer r w (m.half.trans hr)]
  obtain ⟨h,ch,⟨p⟩,near,same⟩ := approximate_disk_fixing_annulus F
    (m.ambient.continuous.comp (f.cont.comp m.source.continuous)) m.pieces fixed ab pos
  let g (z : RoundDisk) := m.ambient.symm (h (m.source.symm z))
  have coords (z : RoundDisk) : F (m.source.symm z)=m.ambient (f.map z) :=
    congrArg (fun x => m.ambient (f.map x)) (m.source.apply_symm_apply z)
  have rim (z : RoundDisk) (hz : b≤‖z.val‖) : g z=f.map z := by
    have hrad := m.radius (m.source.symm z)
    rw [m.source.apply_symm_apply] at hrad
    change m.ambient.symm (h (m.source.symm z))=f.map z
    rw [same _ (hrad ▸ hz),coords,m.ambient.symm_apply_apply]
  obtain ⟨d,eq,_⟩ := stable g (m.ambient.symm.continuous.comp (ch.comp m.source.symm.continuous)) rim
    (fun z _ => by simpa only [g,m.ambient.apply_symm_apply,coords] using! near (m.source.symm z))
  refine ⟨d,p.count*p.count,?_⟩
  rw [eq]
  exact p.coincidence m.source m.ambient.symm m.ambient.symm.injective

theorem longitude_tower_of_polygonal_collar {P : TubeChart} (ep : IsOpenEmbedding P)
    (fill : ExteriorFilling P) (m : PolygonalLongitudeCollar P)
    (allow : ∀ v : TowerDisk.{0}, Set v.target → Prop) :
    ∃ (d : ProperLongitudeFilling P) (t : TowerDisk.{0}),
      Relation.ReflTransGen (TowerDisk.doubleStep allow)
        (⟨Space,⟨d.map,d.cont⟩⟩ : TowerDisk.{0}) t ∧
      ∀ (U : Set t.target), allow t U → ∀ (inc : ∀ z, t.map z∈U)
        (R : C(U,range (fun z => (⟨t.map z,inc z⟩ : U)))) (H : C(Time × U,U)),
        (∀ x, H (0,x)=(R x).val) → (∀ x, H (1,x)=x) →
        ∀ (E : Type) [TopologicalSpace E] [T2Space E] [PreconnectedSpace E] (p : E → U),
          IsCoveringMap p → ¬TwoSheeted p := by
  obtain ⟨d,n,finite⟩ := finite_disk_of_polygonal_collar ep fill m
  exact ⟨d,finite_double_tower_terminal allow (⟨Space,⟨d.map,d.cont⟩⟩ : TowerDisk.{0}) (n:=n) finite⟩

end
end TrexagonTransfer.BandAnnulus
