import TrexagonCompat
import Trefoil.B07SphereMotion
import Trefoil.B07BandComplement

namespace TrexagonTransfer
open Set Metric Topology Filter Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open scoped Topology OnePoint
noncomputable section

structure SphericalBandPresentation (o : AmbientThreeSphere) (K : Set AmbientThreeSphere)
    (b : Time × Time → AmbientThreeSphere) (a : Bool → AddCircle (3:ℝ) → AmbientThreeSphere)
    (inside : Bool) : Prop where
  band : IsEmbedding b
  circles : ∀ e, IsEmbedding (a e)
  disjoint : Disjoint (range (a false)) (range (a true))
  attachment : ∀ e p, b p∈range (a e) ↔ p.1=MarkedCrossingChart.face e
  smoothing : bandSmoothing b K=range (a false) ∪ range (a true)
  band_sum : bandSmoothing (b ∘ Prod.swap) (range (a false) ∪ range (a true))=K
  split : ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (r : ℝ), 0<r ∧
    MapsTo H (range (a inside)) (finitePoint o '' ball 0 r) ∧
    MapsTo H (range (a (!inside))) (finitePoint o '' closedBall 0 r)ᶜ
  unknot : ∃ H : AmbientThreeSphere ≃ₜ AmbientThreeSphere, H '' K=finitePoint o '' roundCircle
  collar : ∃ (P : (ℝ × ℂ) → AmbientThreeSphere) (U : Set (ℝ × ℂ)),
    IsOpenEmbedding P ∧ IsOpen U ∧ (∀ q, coord q∈U ∧ P (coord q)=b q) ∧
    ∀ p∈U, P p∈K ↔ p.2=0 ∨ p.2=1

noncomputable def SphericalTrivialBand : Prop :=
  ∀ (o : AmbientThreeSphere) (K : Set AmbientThreeSphere)
    (b : Time × Time → AmbientThreeSphere) (a : Bool → AddCircle (3:ℝ) → AmbientThreeSphere)
    (inside : Bool), SphericalBandPresentation o K b a inside →
    ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (r : ℝ), 0<r ∧
      MapsTo H (range (a inside)) (finitePoint o '' ball 0 r) ∧
      MapsTo H (range (a (!inside))) (finitePoint o '' closedBall 0 r)ᶜ ∧
      ProperArcIntersection b (H ⁻¹' (finitePoint o '' sphere 0 r))

private theorem image_smoothing {X Y : Type*} {f : X → Y} (inj : Function.Injective f)
    (b : Time × Time → X) (K : Set X) :
    bandSmoothing (f ∘ b) (f '' K)=f '' bandSmoothing b K := by
  simp only [bandSmoothing,image_union, image_diff inj,range_comp,image_comp]

theorem compactified_presentation (o : AmbientThreeSphere) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {A : Bool → CircleMap} {inside : Bool}
    (std : StandardBandSum S (J ∘ coord) A inside) (rails : RailNeighborhood S J) :
    SphericalBandPresentation o (finitePoint o '' S) (finitePoint o ∘ (J ∘ coord))
      (fun e => finitePoint o ∘ A e) inside := by
  let j := finitePoint o
  let B := J ∘ coord
  have emb := finitePoint_openEmbedding o
  obtain ⟨H,r,rp,_,lin,lout⟩ := split_in_three_sphere std.split o
  obtain ⟨G,_,_,_,_,onto⟩ := std.unknot.isotopy_in_three_sphere o
  obtain ⟨U,op,square,near⟩ := rails
  refine ⟨emb.isEmbedding.comp std.band_embedded, fun e => emb.isEmbedding.comp (std.circles_embedded e),
    ?_,?_,?_,?_,?_,⟨G 1,onto⟩,j ∘ J,U,emb.comp J.isOpenEmbedding,op,fun q => ⟨square q,rfl⟩,?_⟩
  · simpa only [range_comp] using! disjoint_image_of_injective emb.injective std.circles_disjoint
  · intro e p
    rw [range_comp]
    exact emb.injective.mem_set_image.trans (std.short_sides e p)
  · rw [image_smoothing emb.injective, std.forward_surgery, Set.image_union, range_comp, range_comp]
  · change bandSmoothing (j ∘ (B ∘ Prod.swap)) (range (j ∘ A false) ∪ range (j ∘ A true))=_
    rw [range_comp,range_comp,←image_union,image_smoothing emb.injective,std.inverse_surgery]
  · exact ⟨H,r,rp,by simpa only [range_comp] using! lin,by simpa only [range_comp] using! lout⟩
  · intro p hp
    exact emb.injective.mem_set_image.trans (near p hp)

private theorem membership_fixed {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    {K E : Set X} (fixes : EqOn T id K) (sub : E⊆K) (x : X) : T x∈E ↔ x∈E := by
  constructor
  · intro hx
    have eq := T.injective (fixes (sub hx))
    exact eq ▸ hx
  · intro hx
    change T x∈E
    rw [fixes (sub hx)]
    exact hx

theorem chart_from_unpointed_sphere (o : AmbientThreeSphere) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {A : Bool → CircleMap} {inside : Bool}
    (std : StandardBandSum S (J ∘ coord) A inside)
    (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) {r : ℝ} (rp : 0<r)
    (lin : MapsTo H (range (finitePoint o ∘ A inside)) (finitePoint o '' ball 0 r))
    (lout : MapsTo H (range (finitePoint o ∘ A (!inside))) (finitePoint o '' closedBall 0 r)ᶜ)
    :
    ∃ W : Space ≃ₜ Space, (∀ e, range (A e)⊆side W r inside e) ∧
      (∀ p, W ((J ∘ coord) p)∈sphere 0 r ↔
        H (finitePoint o ((J ∘ coord) p))∈finitePoint o '' sphere 0 r) ∧
      ∀ p, W ((J ∘ coord) p)∈sphere 0 r → ∀ᶠ y in 𝓝 ((J ∘ coord) p),
        finitePoint o (W y)=H (finitePoint o y) := by
  let j := finitePoint o
  let B := J ∘ coord
  let K := range B ∪ S
  let E := j '' closedBall 0 r
  have emb := finitePoint_openEmbedding o
  obtain ⟨F,_,_,_,onto⟩ := std.unknot
  have sc : IsCompact S := (F 1).isCompact_image.mp (onto ▸ compact_roundCircle)
  have kc : IsCompact K := (isCompact_range std.band_embedded.continuous).union sc
  have onComplex : ∀ e, range (A e)⊆K := by
    have link : range (A false)∪range (A true)⊆K := by
      rw [←std.forward_surgery]
      rintro _ (⟨s,_⟩|⟨q,_,rfl⟩)
      · exact .inr s
      · exact .inl (mem_range_self q)
    intro e x hx
    cases e
    · exact link (.inl hx)
    · exact link (.inr hx)
  have conn := compactified_complement o kc (banded_complement_connected J std.unknot)
  have dense : Dense (j '' K)ᶜ := by
    apply ((finitePoint_dense o).dense_image emb.continuous (banded_complement_dense J std.unknot)).mono
    rintro _ ⟨x,hx,rfl⟩ here
    exact hx (emb.injective.mem_set_image.mp here)
  have opens : IsOpen (H ⁻¹' Eᶜ) :=
    ((isCompact_closedBall (0:Space) r).image emb.continuous).isClosed.isOpen_compl.preimage H.continuous
  have nonempty : (H ⁻¹' Eᶜ).Nonempty :=
    ⟨j (A (!inside) 0),lout (mem_range_self (f:=j ∘ A (!inside)) 0)⟩
  obtain ⟨p,pout,off⟩ := dense.inter_open_nonempty _ opens nonempty
  have atInf : o∉j '' K := fun h => ((finitePoint_range o).le (image_subset_range _ _ h)) rfl
  have mark : j (B (0,0))∈j '' K := mem_image_of_mem _ (.inl (mem_range_self _))
  obtain ⟨P,KP,cp,subP,keep,changePole⟩ := move_in_spherical_open (kc.image emb.continuous).isClosed.isOpen_compl conn
    (o:=j (B (0,0))) (fun h => h mark) atInf off
  obtain ⟨T,KT,ct,subT,agreeT,sendPole⟩ := exterior_motion rp pout
  have fixed : EqOn T id E := fun z hz => agreeT (fun h => subT h hz)
  have sourceOff {x : Space} (hx : x∈K) : j x∉KP :=
    fun h => subP h (mem_image_of_mem j hx)
  let G := (P.trans H).trans T
  have fixes : G o=o := by change T (H (P o))=o; rwa [changePole]
  obtain ⟨W,action⟩ := descend_at_pole o G fixes
  change ∀ x : Space, j (W x)=G (j x) at action
  have onK {x : Space} (hx : x∈K) : j (W x)=T (H (j x)) := by
    rw [action]
    change T (H (P (j x)))=_
    exact congrArg (fun y => T (H y)) (keep (sourceOff hx))
  have transfer {D : Set Space} (dD : D⊆closedBall 0 r) {x : Space} (hx : x∈K) :
      W x∈D ↔ H (j x)∈j '' D := by
    have ej : Function.Injective j := emb.injective
    rw [←ej.mem_set_image (s:=D) (a:=W x),onK hx]
    exact membership_fixed T fixed (image_mono dD) _
  have labels (e : Bool) : range (A e)⊆side W r inside e := by
    intro x hx
    have markX : j x∈range (j ∘ A e) := by rw [range_comp]; exact mem_image_of_mem j hx
    by_cases h : e=inside
    · subst e
      simpa only [side, if_true, mem_preimage] using! (show W x∈ball 0 r from (transfer ball_subset_closedBall (onComplex _ hx)).mpr (lin markX))
    · have flip : e=(!inside) := by cases e <;> cases inside <;> simp_all
      have out := lout (flip ▸ markX)
      simp only [side,if_neg h,mem_preimage,mem_compl_iff]
      exact fun bad => out ((transfer Subset.rfl (onComplex e hx)).mp bad)
  have hits (p : Time × Time) := transfer sphere_subset_closedBall (show B p∈K from .inl (mem_range_self p))
  refine ⟨W,labels,hits,?_⟩
  intro p hp
  have insideClosed : H (j (B p))∈E := image_mono sphere_subset_closedBall ((hits p).mp hp)
  have c1 : Continuous j := emb.continuous
  have c2 : Continuous (H ∘ j) := H.continuous.comp c1
  have avoidP : ∀ᶠ y in 𝓝 (B p), j y∉KP :=
    c1.continuousAt (cp.isClosed.isOpen_compl.mem_nhds (sourceOff (.inl (mem_range_self p))))
  have avoidT : ∀ᶠ y in 𝓝 (B p), H (j y)∉KT :=
    c2.continuousAt (ct.isClosed.isOpen_compl.mem_nhds (fun h => subT h insideClosed))
  filter_upwards [avoidP,avoidT] with y yp yt
  calc
    j (W y) = T (H (P (j y))) := action y
    _ = T (H (j y)) := congrArg (fun a => T (H a)) (keep yp)
    _ = H (j y) := agreeT yt

theorem span_from_unpointed_sphere (o : AmbientThreeSphere) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {A : Bool → CircleMap} {inside : Bool}
    (std : StandardBandSum S (J ∘ coord) A inside)
    (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) {r : ℝ} (rp : 0<r)
    (lin : MapsTo H (range (finitePoint o ∘ A inside)) (finitePoint o '' ball 0 r))
    (lout : MapsTo H (range (finitePoint o ∘ A (!inside))) (finitePoint o '' closedBall 0 r)ᶜ)
    (arc : ProperArcIntersection (finitePoint o ∘ (J ∘ coord)) (H ⁻¹' (finitePoint o '' sphere 0 r))) :
    ∃ W : Space ≃ₜ Space, (∀ e, range (A e)⊆side W r inside e) ∧
      Nonempty (Span (J ∘ coord) W r) ∧
      (∀ p, W ((J ∘ coord) p)∈sphere 0 r ↔
        H (finitePoint o ((J ∘ coord) p))∈finitePoint o '' sphere 0 r) ∧
      ∀ p, W ((J ∘ coord) p)∈sphere 0 r → ∀ᶠ y in 𝓝 ((J ∘ coord) p),
        finitePoint o (W y)=H (finitePoint o y) := by
  obtain ⟨W,labels,hits,germ⟩ := chart_from_unpointed_sphere o J std H rp lin lout
  exact ⟨W,labels,span_of_spatial_arc ((finitePoint_openEmbedding o).isEmbedding.comp std.band_embedded)
    (fun p => (hits p).symm) arc (hit_each_width std labels),hits,germ⟩

theorem b07_of_spherical_trivial_band (trivialBand : SphericalTrivialBand) : B07SpanSupply := by
  let o : AmbientThreeSphere := ⟨EuclideanSpace.single (0 : Fin 4) (1:ℝ), by
    simp [mem_sphere_zero_iff_norm]⟩
  intro J S A inside std rails
  obtain ⟨H,r,rp,lin,lout,arc⟩ := trivialBand o _ _ _ inside (compactified_presentation o J std rails)
  obtain ⟨W,labels,span,_⟩ := span_from_unpointed_sphere o J std H rp lin lout arc
  exact ⟨W,r,labels,span⟩

end
end TrexagonTransfer
