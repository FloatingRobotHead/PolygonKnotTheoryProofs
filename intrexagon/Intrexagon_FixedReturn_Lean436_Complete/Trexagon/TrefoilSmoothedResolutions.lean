import TrexagonCompat
import TrefoilProofStatus
import CurvedResolutionWinding
import ResolutionWinding

namespace Trefoil.OneHole.Extraction
open Filter Set
open scoped Topology

private noncomputable def connector (P U V : Space) (h : ℝ) :=
  Tangle.cornerArc P U V h '' Icc (-1:ℝ) 1

noncomputable def MeridianHit (loop rim : Set Space) (X Y : Space) : Prop :=
  ∃ (F : C(Space,ℂ)) (k : ℝ), k∈Ioo (0:ℝ) 1 ∧ F ⁻¹' {0}=rim ∧
    (∀ x∈loop, F x≠0) ∧ loop ∩ (F ⁻¹' closedRay)={edge X Y k}

noncomputable def LinkedSmoothing (loop rim : Set Space) : Prop :=
  UnitMeridianWinding loop rim ∧ ¬SphereSeparated loop rim

theorem linked_of_winding {loop rim : Set Space} (w : UnitMeridianWinding loop rim) :
    LinkedSmoothing loop rim := ⟨w,winding_not_sphere_separated w⟩

noncomputable def SmoothedSideAt (v : Fin 6 → Space) (P : Space) : Prop :=
  ∀ᶠ h in 𝓝 (0:ℝ), 0<h →
    SingleDiskPiercing
      (seg (v 0) (v 1) ∪ seg (v 1) (v 2) ∪ seg (v 2) (v 3) ∪ connector P (v 0) (v 3) h)
      (seg (v 5) (v 4) ∪ connector P (v 5) (v 4) h)
      (trimmedDisk P (v 5) (v 4) h) (v 1) (v 2) ∧
    (seg (v 5) (v 4) ∪ connector P (v 5) (v 4) h =
      inCutPlane P (v 5) (v 4) '' frontier (clippedTriangleCoords h)) ∧
    MeridianHit (seg (v 0) (v 1) ∪ seg (v 1) (v 2) ∪ seg (v 2) (v 3) ∪ connector P (v 0) (v 3) h)
      (seg (v 5) (v 4) ∪ connector P (v 5) (v 4) h) (v 1) (v 2) ∧
    LinkedSmoothing (seg (v 0) (v 1) ∪ seg (v 1) (v 2) ∪ seg (v 2) (v 3) ∪ connector P (v 0) (v 3) h)
      (seg (v 5) (v 4) ∪ connector P (v 5) (v 4) h)

noncomputable def SmoothedCurvedAt (v : Fin 6 → Space) (P : Space) : Prop :=
  ∀ h ∈ Ioc (0:ℝ) 1,
    let loop := seg (v 0) (v 1) ∪ seg (v 1) (v 2) ∪ connector P (v 0) (v 2) h
    let boundary := seg (v 5) (v 4) ∪ seg (v 3) (v 4) ∪ connector P (v 5) (v 3) h
    let tent := triangleDisk (v 5) (v 3) (v 4)
    let cap := trimmedDisk P (v 5) (v 3) h
    tent ∩ cap = seg (v 5) (v 3) ∧ Disjoint loop cap ∧
      SingleDiskPiercing loop boundary tent (v 0) (v 1) ∧
      AmbientIsotopicFixing cap (tent ∪ cap) (clippedSquare P (v 5) (v 3) h) ∧
      MeridianHit loop boundary (v 0) (v 1) ∧ LinkedSmoothing loop boundary ∧
      ∃ H : Time → Space ≃ₜ Space,
        Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' (tent ∪ cap) = clippedSquare P (v 5) (v 3) h ∧
        H 1 '' boundary = inCutPlane P (v 5) (v 3) '' frontier (clippedSquareCoords h)

noncomputable def SmoothedCase (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) (P : Space) : Prop :=
  (t 2=l ∧ t 3=r ∧ CurvedPiercingAt (K.curve ∘ t) ∧ SmoothedCurvedAt (K.curve ∘ t) P) ∨
  (t 3=l ∧ t 4=r ∧ SidePiercingAt (K.curve ∘ t) P ∧ SmoothedSideAt (K.curve ∘ t) P)

noncomputable def SourceResolutions (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) : Prop :=
  ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
    let u := Function.update t 5 (t 5+h)
    StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
      ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
        edge (K.curve (t 0)) (K.curve (t 5+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve (t 5)

theorem smoothed_resolutions_with_neighborhood {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ (t : Fin 6 → ℝ) (P : Space), t 0=a ∧ t 5=b ∧
      (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      SmoothedCase K t l r P ∧ OffPlaneResolution (K.curve ∘ t) G.normal G.level ∧
      (∃ k : Fin 6, (k=2 ∨ k=3) ∧ t k=l ∧ t (k+1)=r ∧ OtherEdgesDisjoint (K.curve ∘ t) k) ∧ SourceResolutions K t l r := by
  obtain ⟨P,marks,shape⟩ := disk_piercing_of_good_cut np pair G ha hr hb
  obtain ⟨v,hv,w,hw,cut,ret⟩ := marks
  obtain ⟨s,_,ind⟩ := pair.2.2.2.2.2.1
  let n := deriv K.curve s
  have basisInd := (Tangle.corner_directions_independent (K.curve a) (K.curve b)
    (K.curve l) (K.curve r) P n hw hv ret cut ind).2
  rcases shape with side|curved
  · obtain ⟨x,y,_,_,_,cert,wall,isolated,small⟩ := side_resolutions_with_neighborhood np pair G ha hr hb side
    let t : Fin 6 → ℝ := ![a,x,y,l,r,b]
    have smooth : SmoothedSideAt (K.curve ∘ t) P := by
      have geom := smoothed_side_disk_piercing _ _ _ _ _ _ P n basisInd hv hw cut ret cert
      filter_upwards [geom, eventually_lt_nhds (show (0:ℝ)<1 by norm_num)] with h pierce upper positive
      exact ⟨pierce positive,side_rim_is_frontier P (K.curve b) (K.curve r) ⟨positive.le,upper.le⟩,
        side_meridian_single_hit P _ _ n _ _ basisInd ⟨positive.le,upper.le⟩ _ (pierce positive),
        linked_of_winding (side_resolution_winding _ _ _ _ _ _ P n basisInd hv hw cut ret cert
          ⟨positive,upper.le⟩ (pierce positive))⟩
    refine ⟨t,P,rfl,rfl,⟨v,hv,w,hw,cut,ret⟩,Or.inr ⟨rfl,rfl,cert,smooth⟩,wall,⟨3,Or.inr rfl,rfl,rfl,isolated⟩,?_⟩
    unfold SourceResolutions
    filter_upwards [small] with h res
    have eq : Function.update t 5 (t 5+h)=![a,x,y,l,r,b+h] := by funext i; fin_cases i <;> rfl
    rw [eq]; exact res
  · obtain ⟨s₁,_,f,_,offE,offF,cert,wall,isolated,small⟩ := curved_resolutions_with_neighborhood np pair G ha hr hb curved
    let t : Fin 6 → ℝ := ![a,s₁,l,r,f,b]
    have affine (U V : Space) (k : ℝ) : G.normal (edge U V k) = (1-k)*G.normal U+k*G.normal V := by simp [edge]
    have pp : G.normal P=G.level := by rw [ret,affine,ha,hb]; ring
    have hl : G.normal (K.curve l)=G.level := by
      have eq := congrArg G.normal cut
      rw [pp,affine,hr] at eq
      have zero : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination -eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr hv.2.ne'))
    have smooth : SmoothedCurvedAt (K.curve ∘ t) P := by
      intro h hh
      have geom := smoothed_curved_disk_piercing (K.curve a) (K.curve s₁) (K.curve l) (K.curve r) (K.curve f) (K.curve b) P n basisInd hv hw cut ret G.normal
        (ha.trans pp.symm) (hl.trans pp.symm) (hb.trans pp.symm) (hr.trans pp.symm)
        (fun e => offE (e.trans pp)) (fun e => offF (e.trans pp)) cert h hh.1 hh.2
      obtain flat := flatten_disk_and_boundary _ _ _ _ _ P n basisInd hv hw cut ret G.normal (hb.trans pp.symm)
        (hr.trans pp.symm) (fun e => offF (e.trans pp)) ⟨hh.1.le,hh.2⟩
      obtain ⟨H,forward,inverse,initial,disk,rim⟩ := flat
      exact ⟨geom.1,geom.2.1,geom.2.2,flatten_smoothed_disk _ _ _ _ _ P n basisInd hv hw cut ret
        G.normal (hb.trans pp.symm) (hr.trans pp.symm) (fun e => offF (e.trans pp)) h hh.2,
        curved_meridian_single_hit P _ _ n _ _ basisInd ⟨hh.1.le,hh.2⟩ _ _ _ _
          geom.2.1 geom.2.2 (H 1) disk rim,
        linked_of_winding (curved_resolution_winding _ _ _ _ _ _ P n basisInd hv hw cut ret G.normal
          (ha.trans pp.symm) (hl.trans pp.symm) (hb.trans pp.symm) (hr.trans pp.symm)
          (fun e => offE (e.trans pp)) (fun e => offF (e.trans pp))
          (curve_distinct_short K pair.1 (pair.2.1.trans (pair.2.2.1.trans pair.2.2.2.1))).symm
          hh geom.2.1 geom.2.2),⟨H,forward,inverse,initial,disk,rim⟩⟩
    refine ⟨t,P,rfl,rfl,⟨v,hv,w,hw,cut,ret⟩,Or.inl ⟨rfl,rfl,cert,smooth⟩,wall,⟨2,Or.inl rfl,rfl,rfl,isolated⟩,?_⟩
    unfold SourceResolutions
    filter_upwards [small] with h res
    have eq : Function.update t 5 (t 5+h)=![a,s₁,l,r,f,b+h] := by funext i; fin_cases i <;> rfl
    rw [eq]; exact res

theorem smoothed_resolutions_of_good_cut {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ (t : Fin 6 → ℝ) (P : Space), t 0=a ∧ t 5=b ∧
      (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      SmoothedCase K t l r P ∧ SourceResolutions K t l r := by
  obtain ⟨t,P,atA,atB,hit,shape,_,_,family⟩ := smoothed_resolutions_with_neighborhood np pair G ha hr hb
  exact ⟨t,P,atA,atB,hit,shape,family⟩

noncomputable def SmoothedResolutionClassification : Prop :=
  ∀ (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) (P : Space) (G : GoodCut K),
    NonsplitQuad K (t 0) l r (t 5) →
    G.normal (K.curve (t 0))=G.level → G.normal (K.curve r)=G.level → G.normal (K.curve (t 5))=G.level →
    (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve (t 0)) (K.curve (t 5)) w) →
    SmoothedCase K t l r P → SourceResolutions K t l r →
    ∃ᶠ h in 𝓝 (0:ℝ), h≠0 ∧ ∃ m : Bool,
      AmbientIsotopic (range (polygonMap (K.curve ∘ Function.update t 5 (t 5+h)))) (torusTrefoil m)

theorem main_from_transfer_selection_smoothed_classification
    (transfer : SmoothingTransfer) (select : GoodQuadSelection)
    (classify : SmoothedResolutionClassification) : MainClaim := by
  intro K knotted
  obtain ⟨E⟩ := ordinary_event K knotted
  rcases transfer K knotted E with pair|done
  · obtain ⟨a,l,r,b,G,quad,ha,hr,hb⟩ := select K E knotted pair
    obtain ⟨t,P,rfl,rfl,marks,shape,family⟩ :=
      smoothed_resolutions_of_good_cut (nonplanar_of_knotted K knotted) quad G ha hr hb
    obtain ⟨h,⟨nz,m,knot⟩,resolve⟩ := ((classify K t l r P G quad ha hr hb marks shape family).and_eventually family).exists
    obtain ⟨ordered,span,emb,_⟩ := resolve nz
    exact hexagon_of_cyclic_source_order K _ ordered span emb m knot
  · exact done

end Trefoil.OneHole.Extraction
