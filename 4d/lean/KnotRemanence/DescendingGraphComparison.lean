module

public import KnotRemanence.DescendingGraphOrder
public import KnotRemanence.LongCutSphereRotation

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

def planeHeightCoordinates : PullSpace ≃ₜ ProjectionPlane × ℝ where
  toFun p := (pullProjection p,p 2)
  invFun p := pullPoint p.1.1 p.1.2 p.2
  left_inv := pullPoint_of_pullProjection
  right_inv _ := rfl
  continuous_toFun := pullProjection_continuous.prodMk (continuous_apply 2)
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd

def AmbientIsotopy.withHeight (H : AmbientIsotopy ProjectionPlane) : AmbientIsotopy PullSpace :=
  AmbientIsotopy.conjugate (X := PullSpace) (Y := ProjectionPlane × ℝ) {
    homeomorph := fun t => (H.homeomorph t).prodCongr (Homeomorph.refl ℝ)
    continuous := (H.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd
    continuous_symm := (H.continuous_symm.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd
    start := by rw [H.start]; rfl } planeHeightCoordinates

def PlanarPairedCurve.changePlane {J : Type*} (P : PlanarPairedCurve J)
    (F : ProjectionPlane ≃ₜ ProjectionPlane) : PlanarPairedCurve J where
  curve := F ∘ P.curve
  continuous := F.continuous.comp P.continuous
  endpoints := P.endpoints
  injective_endpoints := P.injective_endpoints
  ordered_endpoints := P.ordered_endpoints
  paired j := congrArg F (P.paired j)
  complete x y h he := P.complete x y h (F.injective he)

/-- A common horizontal coordinate on the core and its collars suffices
when their marked pieces are contained in corresponding graphs with matching fiberwise weak order.
The graphs can coincide along any closed set of shared parameters. -/
theorem descending_graph_lifts_ambientRelated
    {A B : Type*} [Finite A] [Finite B] {I : Type*} [Fintype I]
    (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B)
    (sP : A → Bool) (sQ : B → Bool)
    (hP : IsClosedMap P.curve) (hQ : IsClosedMap Q.curve)
    (L : DescendingOutsideIntervals I)
    (n : ℕ) (f g : Fin n → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hord : ∀ x i k, f i x ≤ f k x ↔ g i x ≤ g k x)
    (hcore : ∀ t, (∀ j, t ∉ Ioo (L.left j) (L.right j)) →
      ∃ i x, x ≤ 0 ∧ P.curve t = (x,f i x) ∧ Q.curve t = (x,g i x))
    (hnonneg : ∀ j t, t ∈ Icc (L.left j) (L.right j) → 0 ≤ (P.curve t).1)
    (hpos : ∀ j t, t ∈ Ioo (L.left j) (L.right j) → 0 < (P.curve t).1 ∧ 0 < (Q.curve t).1)
    (hsep : Disjoint L.outside (P.singularParameters sP ∪ Q.singularParameters sQ))
    (hOP : ∀ j, sP j = false → ∀ e : Bool, P.endpoints (j,e) ∈ L.outside)
    (hOQ : ∀ j, sQ j = false → ∀ e : Bool, Q.endpoints (j,e) ∈ L.outside)
    (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v)
    (hPu : P.CompatibleHeights sP u) (hQv : Q.CompatibleHeights sQ v) :
    AmbientRelated (fun t => pullPoint (P.curve t).1 (P.curve t).2 (u t))
      (fun t => pullPoint (Q.curve t).1 (Q.curve t).2 (v t)) := by
  obtain ⟨H,hX,hm⟩ := fiberwise_graph_alignment f g hf hg hord
  let P' := P.changePlane (H.homeomorph 1)
  have align : AlignedDescendingShadows L P'.curve Q.curve := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      obtain ⟨i,x,hx,hp,hq⟩ := hcore t ht
      change H.homeomorph 1 (P.curve t) = Q.curve t ∧ (H.homeomorph 1 (P.curve t)).1 ≤ 0
      rw [hp,hq,hm]
      exact ⟨rfl,hx⟩
    · intro j t ht
      exact (hX 1 (P.curve t)).symm ▸ hnonneg j t ht
    · intro j t ht
      exact ⟨(hX 1 (P.curve t)).symm ▸ (hpos j t ht).1,(hpos j t ht).2⟩
  apply ambientRelated_trans (g := fun t => pullPoint (P'.curve t).1 (P'.curve t).2 (u t))
  · exact ⟨H.withHeight,fun _ => rfl⟩
  · exact aligned_descending_lifts_ambientRelated P' Q sP sQ
      ((H.homeomorph 1).isClosedMap.comp hP) hQ L align hsep hOP hOQ u v hu hv hPu hQv

end
end KnotRemanence
