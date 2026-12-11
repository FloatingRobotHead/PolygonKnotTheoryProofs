import TrexagonCompat
import SmoothMarkedChordEvent
import Trefoil.IsolatedBandSphere

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section

open private nonzero_of_model from Trefoil.IsolatedBandSphere
open private strand_in_disk from CrossingBands

private noncomputable def strandExtension (k z : ℝ) : ℂ :=
  ⟨(1-2*z)/2,k*(1-(1-2*z)^2)⟩

private theorem strandExtension_ne {k : ℝ} (hk : k≠0) (z : ℝ) : strandExtension k z≠0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  change (1-2*z)/2=0 at hr
  change k*(1-(1-2*z)^2)=0 at hi
  have hz : 1-2*z=0 := by linarith
  exact hk (by simpa [hz] using! hi)

private theorem continuous_strandExtension (k : ℝ) : Continuous (strandExtension k) := by
  change Continuous (Complex.equivRealProdCLM.symm ∘ fun z : ℝ => ((1-2*z)/2,k*(1-(1-2*z)^2)))
  exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

private noncomputable def straightCoordinates (k : ℝ) (hk : k≠0) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := (p.1,p.2*strandExtension k p.1)
  invFun p := (p.1,p.2/strandExtension k p.1)
  left_inv _ := Prod.ext rfl (mul_div_cancel_right₀ _ (strandExtension_ne hk _))
  right_inv _ := Prod.ext rfl (div_mul_cancel₀ _ (strandExtension_ne hk _))
  continuous_toFun := continuous_fst.prodMk (continuous_snd.mul ((continuous_strandExtension k).comp continuous_fst))
  continuous_invFun := by
    have cf : Continuous (fun p : ℝ × ℂ => strandExtension k p.1) :=
      (continuous_strandExtension k).comp continuous_fst
    have hd := (continuous_snd : Continuous (fun p : ℝ × ℂ => p.2)).div cf
      (fun p : ℝ × ℂ => strandExtension_ne hk p.1)
    exact continuous_fst.prodMk hd

private theorem extended_rails {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝 E.b, ∀ hk : C.height s≠0,
      let J := (straightCoordinates (C.height s) hk).trans (C.box s)
      (∀ z : ℝ, J (z,0)=edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
        (C.v+C.shift s+C.radius*(1-2*z))) ∧
      (∀ z : ℝ, J (z,1)=edge (K.curve E.a) (K.curve s) ((C.w+C.radius*(1-2*z))/C.scale s)) := by
  obtain ⟨A,_,_,normal⟩ := g.linearNormal
  filter_upwards [C.marks] with s marks
  intro hk
  dsimp only
  let J := (straightCoordinates (C.height s) hk).trans (C.box s)
  have rail0 (z : ℝ) : J (z,0)=C.box s (z,0) := by simp [J,straightCoordinates]
  refine ⟨fun z => (rail0 z).trans (g.globalAxis s z),?_⟩
  let k := C.height s
  let V (z : ℝ) : ℝ × ℂ := (z-1/2,⟨(1-2*z)/2,k⟩)
  have coords (z : ℝ) : J (z,1)=C.box s (1/2,0)+A s (V z) := by
    change C.box s (z,1*strandExtension k z)=_
    rw [one_mul,normal]
    apply congrArg (fun v : ℝ × ℂ => C.box s (1/2,0)+A s v)
    change (z-1/2,_)=(z-1/2,_)
    apply congrArg (Prod.mk (z-1/2))
    apply Complex.ext
    · rfl
    · change k*(1-(1-2*z)^2)+(2*k*(1-2*z))*((1-2*z)/2)=k
      ring
  have linear (z : ℝ) : V z=(1-z) • V 0 + z • V 1 := by
    apply Prod.ext
    · change z-1/2 = (1-z)*(0-1/2)+z*(1-1/2)
      ring
    · apply Complex.ext <;> simp [V,Complex.real_smul] <;> ring
  have interp (z : ℝ) : J (z,1)=edge (J (0,1)) (J (1,1)) z := by
    rw [coords,coords,coords,linear z,map_add,map_smul,map_smul]
    unfold edge
    module
  have known (z : Time) : J (z.val,1)=
      edge (K.curve E.a) (K.curve s) ((C.w+C.radius*(1-2*z.val))/C.scale s) := by
    change C.box s (z.val,1*strandExtension k z.val)=_
    rw [one_mul]
    exact (marks z).2.2.2
  intro z
  change J (z,1)=_
  rw [interp z,show J (0,1)=_ from known 0,show J (1,1)=_ from known 1]
  change edge (edge _ _ ((C.w+C.radius*(1-2*0))/C.scale s))
    (edge _ _ ((C.w+C.radius*(1-2*1))/C.scale s)) z=_
  simp only [edge,div_eq_mul_inv]
  module

set_option maxHeartbeats 800000 in

theorem MarkedCrossingChart.standard_band_neighborhood {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (g : C.SmoothGeometry) :
    ∀ᶠ s in 𝓝[≠] E.b, ∃ (J : (ℝ × ℂ) ≃ₜ Space) (U : Set (ℝ × ℂ)),
      IsOpen U ∧ (∀ p : Time × Time, (p.1.val,(p.2.val : ℂ))∈U ∧
        J (p.1.val,(p.2.val : ℂ))=(C.box s ∘ chordBand (C.height s)) p) ∧
      ∀ p∈U, J p∈E.D.family s ↔ p.2=0 ∨ p.2=1 := by
  classical
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have scales : ∀ᶠ s in 𝓝 E.b, C.scale s≠0 := C.scale.continuous.continuousAt.eventually_ne
    (by rw [C.atEvent.2.2]; norm_num)
  filter_upwards [C.local_tangle,(extended_rails C g).filter_mono nhdsWithin_le_nhds,
    (C.marks.and (g.nearby.and (small.and scales))).filter_mono nhdsWithin_le_nhds] with s model rails h
  let k := C.height s
  have hk : k≠0 := nonzero_of_model model
  let J := (straightCoordinates k hk).trans (C.box s)
  let f (z : ℝ) := C.v+C.shift s+C.radius*(1-2*z)
  let m (z : ℝ) := (C.w+C.radius*(1-2*z))/C.scale s
  let P := K.curve (E.D.cut C.i).1
  let Q := K.curve (E.D.cut C.i).2
  let A := K.curve E.a
  let B := K.curve s
  have fixed (z : ℝ) : J (z,0)=edge P Q (f z) := (rails hk).1 z
  have moving (z : ℝ) : J (z,1)=edge A B (m z) := (rails hk).2 z
  have fs : Function.Surjective f := by
    intro t
    refine ⟨(1-(t-C.v-C.shift s)/C.radius)/2,?_⟩
    dsimp [f]; field_simp [C.positive.ne'] <;> ring
  have ms : Function.Surjective m := by
    intro t
    refine ⟨(1-(t*C.scale s-C.w)/C.radius)/2,?_⟩
    dsimp [m]; field_simp [C.positive.ne',h.2.2.2] <;> ring
  let remote := K.curve '' E.D.retainedParams s ∪ spectatorEdges E.D C.i
  have remoteCompact : IsCompact remote := by
    apply ((E.D.compact_params s).image (K.analytic.contDiff (n:=1)).continuous).union
    apply (E.D.sites.erase C.i).finite_toSet.isCompact_biUnion
    intro i _
    exact isCompact_Icc.image (by unfold edge; fun_prop)
  let U := J ⁻¹' remoteᶜ ∩ (fun p : ℝ × ℂ => f p.1) ⁻¹' Ioo 0 1 ∩
    (fun p : ℝ × ℂ => m p.1) ⁻¹' Ioo 0 1
  have flip : edge B A '' Icc 0 1=edge A B '' Icc 0 1 := by
    ext x
    constructor <;> rintro ⟨t,ht,rfl⟩ <;> refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩ <;>
      unfold edge <;> module
  refine ⟨J,U,((remoteCompact.isClosed.isOpen_compl.preimage J.continuous).inter
    (isOpen_Ioo.preimage (by dsimp [f]; fun_prop))).inter
    (isOpen_Ioo.preimage (by dsimp [m]; fun_prop)),?_,?_⟩
  · rintro ⟨z,u⟩
    have inDisk : ‖(u.val:ℂ)*strandExtension k z.val‖≤1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans (strand_in_disk h.2.2.1 z).le
    have inCylinder : J (z.val,(u.val:ℂ))∈C.box s '' cylinder :=
      ⟨(z.val,(u.val:ℂ)*strandExtension k z.val),⟨z.property,mem_closedBall_zero_iff.mpr inDisk⟩,rfl⟩
    exact ⟨⟨⟨disjoint_left.mp h.2.1.1 inCylinder,(h.1 z).1⟩,(h.1 z).2.1⟩,rfl⟩
  · rintro ⟨z,y⟩ ⟨⟨outside,hf⟩,hm⟩
    change ((J (z,y)∈K.curve '' E.D.retainedParams s ∨ J (z,y)∈edge B A '' Icc 0 1) ∨
      J (z,y)∈E.D.segments) ↔ y=0 ∨ y=1
    rw [flip]
    constructor
    · rintro ((src|⟨t,_,eq⟩)|seg)
      · exact (outside (Or.inl src)).elim
      · obtain ⟨w,rfl⟩ := ms t
        exact .inr (congrArg Prod.snd (J.injective ((moving w).trans eq))).symm
      · obtain ⟨i,hi,point⟩ := mem_iUnion₂.mp seg
        by_cases active : i=C.i
        · subst i
          obtain ⟨t,_,eq⟩ := point
          obtain ⟨w,rfl⟩ := fs t
          exact .inl (congrArg Prod.snd (J.injective ((fixed w).trans eq))).symm
        · exact (outside (Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_erase.mpr ⟨active,hi⟩,point⟩))).elim
    · rintro (rfl|rfl)
      · exact .inr (mem_iUnion₂.mpr ⟨C.i,C.site,f z,Ioo_subset_Icc_self hf,(fixed z).symm⟩)
      · exact .inl (.inr ⟨m z,Ioo_subset_Icc_self hm,(moving z).symm⟩)

end
end Trefoil.Tangle
