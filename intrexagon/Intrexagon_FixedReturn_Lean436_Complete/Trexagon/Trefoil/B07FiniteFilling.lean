import TrexagonCompat
import Trefoil.B07AffineApproximation
import Trefoil.DiskCylinderChart
import Mathlib.Topology.MetricSpace.Thickening

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section
open private normMap norm_normMap normMap_inv normMap_cont from Trefoil.DiskCylinderChart

private noncomputable def planeEquiv := Complex.equivRealProdCLM.symm

noncomputable def squareToRound : Disk ≃ₜ RoundDisk where
  toFun z := ⟨normMap planeEquiv z.val,mem_closedBall_zero_iff.mpr
    ((norm_normMap _ _).trans_le (mem_closedBall_zero_iff.mp z.property))⟩
  invFun z := ⟨normMap planeEquiv.symm z.val,mem_closedBall_zero_iff.mpr
    ((norm_normMap _ _).trans_le (mem_closedBall_zero_iff.mp z.property))⟩
  left_inv z := Subtype.ext (normMap_inv _ z.val)
  right_inv z := Subtype.ext (normMap_inv planeEquiv.symm z.val)
  continuous_toFun := ((normMap_cont _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((normMap_cont _).comp continuous_subtype_val).subtype_mk _

theorem squareToRound_norm (z : Disk) : ‖(squareToRound z).val‖=‖z.val‖ := norm_normMap _ _

private noncomputable def clipPlane (x : Plane) : Disk :=
  ⟨(max 1 ‖x‖)⁻¹ • x,mem_closedBall_zero_iff.mpr (by
    have hp : 0<max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,←div_eq_inv_mul]
    exact (div_le_one hp).mpr (le_max_right _ _))⟩

private theorem clipPlane_eq (z : Disk) : clipPlane z.val=z := by
  apply Subtype.ext
  change (max 1 ‖z.val‖)⁻¹ • z.val=z.val
  rw [max_eq_left (mem_closedBall_zero_iff.mp z.property),inv_one,one_smul]

private theorem clipPlane_cont : Continuous clipPlane :=
  ((continuous_const.max continuous_norm).inv₀ (fun x => (lt_of_lt_of_le
    zero_lt_one (le_max_left 1 ‖x‖)).ne') |>.smul continuous_id).subtype_mk _

theorem AffineDiskPieces.coincidence {Y X : Type*} [AddCommGroup Y] [Module ℝ Y]
    {f : Disk → Y} (p : AffineDiskPieces f) (e : Disk ≃ₜ RoundDisk)
    (W : Y → X) (inj : Function.Injective W) :
    CoincidenceCover (fun z => W (f (e.symm z))) (p.count*p.count) := by
  have base : CoincidenceCover (fun z => f (e.symm z)) (p.count*p.count) := by
    refine coincidence_cover_of_affine_pieces _ p.piece p.convex (fun _ x => e (clipPlane x))
      (fun _ => (e.continuous.comp clipPlane_cont).continuousOn) ?_ p.formula ?_
    · intro z
      obtain ⟨i,h⟩ := p.cover (e.symm z)
      exact ⟨i,(e.symm z).val,h,(congrArg e (clipPlane_eq (e.symm z))).trans (e.apply_symm_apply z)⟩
    · intro i x h
      let z : Disk := ⟨x,p.inside i h⟩
      rw [e.symm_apply_apply,show clipPlane x=z from clipPlane_eq z]
      exact p.agrees i z h
  have eq : diskCoincidences (fun z => W (f (e.symm z)))=diskCoincidences (fun z => f (e.symm z)) :=
    Set.ext fun _ => inj.eq_iff
  simpa only [CoincidenceCover,eq] using! base

theorem approximate_round_disk (f : RoundDisk → Space) (cf : Continuous f) {ε : ℝ} (pos : 0<ε) :
    ∃ g : RoundDisk → Space, Continuous g ∧
      Nonempty (AffineDiskPieces (g ∘ squareToRound)) ∧
      (∃ n, CoincidenceCover g n) ∧ ∀ z, dist (g z) (f z)<ε := by
  obtain ⟨h,ch,⟨p⟩,near⟩ := approximate_disk_by_affine_pieces (f ∘ squareToRound)
    (cf.comp squareToRound.continuous) pos
  let g := h ∘ squareToRound.symm
  have eq : g ∘ squareToRound=h := funext fun x => congrArg h (squareToRound.symm_apply_apply x)
  refine ⟨g,ch.comp squareToRound.symm.continuous,eq.symm ▸ ⟨p⟩,
    ⟨_,p.coincidence squareToRound id fun _ _ e => e⟩,fun z => ?_⟩
  simpa [g] using! near (squareToRound.symm z)

private theorem singleton_on_outer {P : TubeChart} (f : CollaredExteriorFilling P)
    (ep : IsOpenEmbedding P) (z : RoundDisk) (hz : 1/2<‖z.val‖) (v : RoundDisk)
    (hit : f.map v=f.map z) : v=z := by
  obtain ⟨⟨r,w⟩,rfl⟩ := diskRay_onto z
  rw [diskRay_norm] at hz
  exact f.unique_on_collar ep r w hz v hit

private theorem compact_buffer (f : RoundDisk → Space) (cf : Continuous f) (W : Space ≃ₜ Space)
    (K : Set RoundDisk) (compact : IsCompact K) (T : Set Space) (closedT : IsClosed T)
    (avoid : ∀ z∈K, f z∉T) :
    ∃ δ>0, ∀ z∈K, ∀ x, dist (W x) (W (f z))<δ → x∉T := by
  let V := W.symm ⁻¹' Tᶜ
  have sub : (W ∘ f) '' K ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    change W.symm (W (f z))∉T
    simpa only [W.symm_apply_apply] using! avoid z hz
  obtain ⟨δ,hδ,near⟩ := (compact.image (W.continuous.comp cf)).exists_thickening_subset_open
    (closedT.isOpen_compl.preimage W.symm.continuous) sub
  refine ⟨δ,hδ,fun z hz x hx => ?_⟩
  have inside := near (mem_thickening_iff.mpr ⟨W (f z),⟨z,hz,rfl⟩,hx⟩)
  change W.symm (W x)∉T at inside
  rwa [W.symm_apply_apply] at inside

private theorem outer_compact {P : TubeChart} (f : CollaredExteriorFilling P) (r : ℝ) :
    IsCompact (f.map '' {z : RoundDisk | r≤‖z.val‖}) :=
  (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image f.cont

private theorem collar_buffer {P : TubeChart} (f : CollaredExteriorFilling P) (ep : IsOpenEmbedding P)
    (W : Space ≃ₜ Space) {b c : ℝ} (bc : b<c) (ci : c≤1) (hc : 1/2<c) :
    ∃ δ>0, ∀ (z : RoundDisk), ‖z.val‖≤b → ∀ x, dist (W x) (W (f.map z))<δ →
      x∉tubeClosed P ∧ ∀ (y : RoundDisk), c≤‖y.val‖ → x≠f.map y := by
  let S := f.map '' {z : RoundDisk | c≤‖z.val‖}
  have closedT : IsClosed (tubeClosed P) := (((isCompact_closedBall (0:Plane) 2).prod
    (isCompact_univ (X:=Angle))).image ep.continuous).isClosed
  obtain ⟨δ,pos,buf⟩ := compact_buffer f.map f.cont W {z : RoundDisk | ‖z.val‖≤b}
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
    (tubeClosed P ∪ S) (closedT.union (outer_compact f c).isClosed) (by
      intro z hz hit
      rcases hit with ht|⟨y,hy,eq⟩
      · exact f.proper ep z (lt_of_le_of_lt hz (bc.trans_le ci)) ht
      · have same := singleton_on_outer f ep y (hc.trans_le hy) z eq.symm
        rw [same] at hz
        exact (not_le_of_gt bc) (le_trans hy hz))
  refine ⟨δ,pos,fun z hz x hx => ⟨fun ht => buf z hz x hx (.inl ht),?_⟩⟩
  intro y hy eq
  exact buf z hz x hx (.inr ⟨y,hy,eq.symm⟩)

private theorem boundary_of_unique {g : RoundDisk → Space} (cg : Continuous g) {c : ℝ}
    (ci : c<1) (single : ∀ (y : RoundDisk), c≤‖y.val‖ → ∀ z, g z=g y → z=y) :
    DehnBoundaryCondition g := by
  let K := {z : RoundDisk | c≤‖z.val‖}
  let U := {z : RoundDisk | c<‖z.val‖}
  have cl : IsClosed K := isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cl.isCompact
  have embed : IsEmbedding (fun z : K => g z.val) :=
    ((cg.comp continuous_subtype_val).isClosedEmbedding (fun _ y e => Subtype.ext (single y.val y.property _ e))).isEmbedding
  have sub : U⊆K := fun z (h : c<‖z.val‖) => (show c≤‖z.val‖ from h.le)
  refine ⟨U,isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val),?_,
    embed.comp (IsEmbedding.inclusion sub),?_⟩
  · rintro _ ⟨w,rfl⟩
    change c<‖w.val‖
    rwa [mem_sphere_zero_iff_norm.mp w.property]
  · ext z
    constructor
    · rintro ⟨y,hy,eq⟩
      exact (single y (sub hy) z eq.symm) ▸ hy
    · intro hz; exact ⟨z,hz,rfl⟩

structure ProperLongitudeFilling (P : TubeChart) where
  map : RoundDisk → Space
  cont : Continuous map
  rim : ∀ w, map (boundaryPoint w)=track P 2 w
  proper : ∀ z : RoundDisk, ‖z.val‖<1 → map z∉tubeClosed P
  dehn : DehnBoundaryCondition map

theorem stable_longitude_collar {P : TubeChart} (f : CollaredExteriorFilling P)
    (ep : IsOpenEmbedding P) (W : Space ≃ₜ Space) {b c : ℝ}
    (bc : b<c) (ci : c<1) (hc : 1/2<c) :
    ∃ δ>0, ∀ (g : RoundDisk → Space), Continuous g →
      (∀ z : RoundDisk, b≤‖z.val‖ → g z=f.map z) →
      (∀ z : RoundDisk, ‖z.val‖≤b → dist (W (g z)) (W (f.map z))<δ) →
      ∃ d : ProperLongitudeFilling P, d.map=g ∧
        ∀ y : RoundDisk, c≤‖y.val‖ → ∀ z, g z=g y → z=y := by
  obtain ⟨δ,hδ,buf⟩ := collar_buffer f ep W bc ci.le hc
  refine ⟨δ,hδ,fun g cg agree near => ?_⟩
  have single (y : RoundDisk) (hy : c≤‖y.val‖) (z : RoundDisk) (hit : g z=g y) : z=y := by
    rw [agree y (bc.le.trans hy)] at hit
    by_cases small : ‖z.val‖≤b
    · exact False.elim ((buf z small _ (near z small)).2 y hy hit)
    · rw [agree z (le_of_not_ge small)] at hit
      exact singleton_on_outer f ep y (hc.trans_le hy) z hit
  refine ⟨⟨g,cg,?_,?_,boundary_of_unique cg ci single⟩,rfl,single⟩
  · intro w
    rw [agree, f.boundary]
    change b≤‖w.val‖
    rw [mem_sphere_zero_iff_norm.mp w.property]
    exact (bc.trans ci).le
  · intro z hz
    by_cases small : ‖z.val‖≤b
    · exact (buf z small _ (near z small)).1
    · rw [agree z (le_of_not_ge small)]
      exact f.proper ep z hz

end
end TrexagonTransfer.BandAnnulus
