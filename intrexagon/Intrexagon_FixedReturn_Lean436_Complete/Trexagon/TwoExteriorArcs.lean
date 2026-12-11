import TrexagonCompat
import DirectBandSphere

namespace TrexagonTransfer.PlanarBand.Direct
open Set Metric Filter Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

@[local simp] private theorem unpack (x : ℝ) (z : ℂ) :
    packLinear.symm (Planar.pack x z) = (x,z) := packLinear.symm_apply_apply (x,z)

abbrev spatial := packLinear.toHomeomorph
noncomputable def railCoordinate (p : Space) : ℂ := (packLinear.symm p).2

noncomputable def SupportedIntervalWith (P : Set Space → Prop) : Prop :=
  ∀ (x : Time → Space), IsEmbedding x →
    (∃ T : Space ≃ₜ Space, MapsTo T (range x) roundCircle) →
    (∀ᶠ t in 𝓝 (0 : Time), railCoordinate (x t) = 1) →
    (∀ᶠ t in 𝓝 (1 : Time), railCoordinate (x t) = 0) →
    ∀ U : Set Space, IsOpen U → (∀ t, t ≠ 0 → t ≠ 1 → x t ∈ U) →
      ∃ H : Space ≃ₜ Space, EqOn H id Uᶜ ∧ P (H '' range x)

abbrev SupportedInterval := SupportedIntervalWith Polyhedral

noncomputable def rectangle (p : Time × Time) : Space := spatial (coord p)

private theorem fixed_pieces :
    Polyhedral (range rectangle) ∧
    Polyhedral (rectangle '' {p | p.2 = 0 ∨ p.2 = 1}) ∧
    ∀ e, Polyhedral (range (fun u : Time => rectangle (face e,u))) := by
  let x := (LinearMap.fst ℝ ℝ ℂ).comp packLinear.symm.toLinearMap
  let z := (LinearMap.snd ℝ ℝ ℂ).comp packLinear.symm.toLinearMap
  let y := Complex.reCLM.toLinearMap.comp z
  let w := Complex.imCLM.toLinearMap.comp z
  have coords (p : Time × Time) : x (rectangle p) = p.1.val ∧
      y (rectangle p) = p.2.val ∧ w (rectangle p) = 0 := by
    have h : packLinear.symm (rectangle p) = coord p := packLinear.symm_apply_apply _
    exact ⟨congrArg Prod.fst h,congrArg (fun v : ℝ × ℂ => v.2.re) h,congrArg (fun v : ℝ × ℂ => v.2.im) h⟩
  have box : range rectangle =
      {v | x v ∈ Icc (0:ℝ) 1} ∩ ({v | y v ∈ Icc (0:ℝ) 1} ∩ {v | w v = 0}) := by
    ext v
    constructor
    · rintro ⟨p,rfl⟩
      change x (rectangle p) ∈ Icc 0 1 ∧ y (rectangle p) ∈ Icc 0 1 ∧ w (rectangle p) = 0
      rw [(coords p).1,(coords p).2.1,(coords p).2.2]
      exact ⟨p.1.property,p.2.property,rfl⟩
    · rintro ⟨hx,hy,hw⟩
      refine ⟨(⟨x v,hx⟩,⟨y v,hy⟩),packLinear.symm.injective ?_⟩
      rw [show ∀ q, packLinear.symm (rectangle q) = coord q from fun q => packLinear.symm_apply_apply _]
      exact Prod.ext rfl (Complex.ext rfl hw.symm)
  have pb : Polyhedral (range rectangle) := box ▸ (Polyhedral.interval x 0 1).inter
    ((Polyhedral.interval y 0 1).inter (Polyhedral.fiber w 0))
  have rails : rectangle '' {p | p.2 = 0 ∨ p.2 = 1} =
      range rectangle ∩ ({v | y v = 0} ∪ {v | y v = 1}) := by
    ext v
    constructor
    · rintro ⟨p,h,rfl⟩
      refine ⟨mem_range_self _,?_⟩
      change y (rectangle p) = 0 ∨ y (rectangle p) = 1
      rw [(coords p).2.1]
      exact h.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro ⟨⟨p,rfl⟩,h⟩
      change y (rectangle p) = 0 ∨ y (rectangle p) = 1 at h
      rw [(coords p).2.1] at h
      exact ⟨p,h.imp Subtype.ext Subtype.ext,rfl⟩
  refine ⟨pb,rails ▸ pb.inter ((Polyhedral.fiber y 0).union (Polyhedral.fiber y 1)),?_⟩
  intro e
  have ends : range (fun u : Time => rectangle (face e,u)) =
      range rectangle ∩ {v | x v = (face e).val} := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨mem_range_self _,(coords _).1⟩
    · rintro ⟨⟨p,rfl⟩,h⟩
      have eq : p.1 = face e := Subtype.ext ((coords p).1.symm.trans h)
      exact ⟨p.2,congrArg rectangle (Prod.ext eq.symm rfl)⟩
  exact ends ▸ pb.inter (Polyhedral.fiber x _)

private theorem two_repairs {P : Set Space → Prop} (one : SupportedIntervalWith P) (X : Bool → Time → Space)
    (emb : ∀ e, IsEmbedding (X e)) (T : Space ≃ₜ Space)
    (onCircle : ∀ e, MapsTo T (range (X e)) roundCircle)
    (start : ∀ e, ∀ᶠ t in 𝓝 (0 : Time), railCoordinate (X e t) = 1)
    (finish : ∀ e, ∀ᶠ t in 𝓝 (1 : Time), railCoordinate (X e t) = 0)
    (C : Set Space) (closedC : IsClosed C) (outside : ∀ e t, t ≠ 0 → t ≠ 1 → X e t ∉ C)
    (apart : Disjoint (range (X false)) (range (X true))) :
    ∃ H : Space ≃ₜ Space, EqOn H id C ∧ ∀ e, P (H '' range (X e)) := by
  have compactX (e) := isCompact_range (emb e).continuous
  let U := (C ∪ range (X true))ᶜ
  obtain ⟨H,hfix,hpoly⟩ := one (X false) (emb _) ⟨T,onCircle _⟩ (start _) (finish _) U
    (closedC.union (compactX true).isClosed).isOpen_compl (fun t h0 h1 hit =>
      hit.elim (outside false t h0 h1) (disjoint_left.mp apart (mem_range_self t)))
  have onOther : EqOn H id (range (X true)) := fun _ h => hfix (not_not.mpr (.inr h))
  let V := (C ∪ (H '' range (X false)))ᶜ
  obtain ⟨G,gfix,gpoly⟩ := one (X true) (emb _) ⟨T,onCircle _⟩ (start _) (finish _) V
    (closedC.union ((compactX false).image H.continuous).isClosed).isOpen_compl (by
      intro t h0 h1 hit
      rcases hit with h|⟨z,hz,eq⟩
      · exact outside true t h0 h1 h
      · have same : z = X true t := H.injective (eq.trans (onOther (mem_range_self t)).symm)
        exact disjoint_left.mp apart (same ▸ hz) (mem_range_self t))
  refine ⟨H.trans G,fun z hz => ?_,?_⟩
  · change G (H z) = z
    rw [show H z = z from hfix (not_not.mpr (.inl hz))]
    exact gfix (not_not.mpr (.inl hz))
  · intro e
    change P ((G ∘ H) '' range (X e))
    rw [image_comp]
    cases e
    · have keep : EqOn G id (H '' range (X false)) := fun _ h => gfix (not_not.mpr (.inr h))
      rwa [keep.image_eq, image_id]
    · rwa [onOther.image_eq,image_id]

theorem straightened_frame {P : Set Space → Prop} (one : SupportedIntervalWith P) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {a : Bool → CircleMap} {i : Bool} (s : StandardBandSum S (J ∘ coord) a i)
    (rails : RailNeighborhood S J) : ∃ (G : Space ≃ₜ Space) (X : Bool → Time → Space),
      Frame S (J ∘ coord) a X ∧ (∀ p, G ((J ∘ coord) p) = rectangle p) ∧
      ∀ e, P (G '' range (X e)) := by
  let B := J ∘ coord
  let F := J.symm.trans spatial
  have act (q) : F (B q) = rectangle q := by simp [F,B,rectangle]
  obtain ⟨U,op,cover,near⟩ := rails
  have trace (p : Time × Time) : B p ∈ S ↔ p.2 = 0 ∨ p.2 = 1 := by
    refine (near _ (cover p)).trans ?_
    change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
    constructor
    · exact fun h => h.imp (fun e => Subtype.ext (Complex.ofReal_injective e)) (fun e => Subtype.ext (Complex.ofReal_injective e))
    · rintro (h|h) <;> rw [h] <;> simp
  obtain ⟨X,frame⟩ := frame_from_surgery s.band_embedded s.circles_embedded s.circles_disjoint
      s.forward_surgery (fun e => (s.short_sides e _).mpr rfl) trace
  let Y (e : Bool) := F ∘ X e
  have emb (e) : IsEmbedding (Y e) := F.isEmbedding.comp (frame.arc_emb e)
  have win (e) (t : Time) (h : t=0 ∨ t=1) : J.symm (X e t) ∈ U := by
    rcases h with rfl|rfl <;> simp only [frame.start,frame.finish,Function.comp_apply,J.symm_apply_apply] <;> apply cover
  have nearEnd (e) (t : Time) (endpt : t=0 ∨ t=1) :
      ∀ᶠ u in 𝓝 t, railCoordinate (Y e u) = railCoordinate (Y e t) := by
    have c := J.symm.continuous.comp (frame.arc_emb e).continuous
    have nU := c.continuousAt (op.mem_nhds (win e t endpt))
    have dich : ∀ᶠ u in 𝓝 t, railCoordinate (Y e u)=0 ∨ railCoordinate (Y e u)=1 := by
      filter_upwards [nU] with u hu
      have k := (near (J.symm (X e u)) hu).mp (by simpa using! frame.exterior e (mem_range_self u))
      simpa [railCoordinate,Y,F,spatial] using! k
    have endHit := dich.self_of_nhds
    have c' : Continuous (fun u => railCoordinate (Y e u)) :=
      continuous_snd.comp (packLinear.symm.continuous.comp (emb e).continuous)
    rcases endHit with h|h
    · have away := c'.continuousAt.eventually_ne (h.trans_ne zero_ne_one)
      filter_upwards [dich,away] with u k n
      exact (k.resolve_right n).trans h.symm
    · have away := c'.continuousAt.eventually_ne (h.trans_ne one_ne_zero)
      filter_upwards [dich,away] with u k n
      exact (k.resolve_left n).trans h.symm
  have start (e) : ∀ᶠ u in 𝓝 (0:Time), railCoordinate (Y e u)=1 := by
    simpa [railCoordinate,Y,F,spatial,frame.start,coord] using! nearEnd e 0 (.inl rfl)
  have finish (e) : ∀ᶠ u in 𝓝 (1:Time), railCoordinate (Y e u)=0 := by
    simpa [railCoordinate,Y,F,spatial,frame.finish,coord] using! nearEnd e 1 (.inr rfl)
  obtain ⟨T,_,_,_,round⟩ := s.unknot
  change (T 1) '' S = roundCircle at round
  have toRound (e) : MapsTo (F.symm.trans (T 1)) (range (Y e)) roundCircle := by
    rintro _ ⟨u,rfl⟩
    simpa [Y,←round] using! mem_image_of_mem (T 1) (frame.exterior e (mem_range_self u))
  have bandImage : F '' range B = range rectangle := by
    rw [←range_comp]; exact congrArg range (funext act)
  have outside (e) (t : Time) (h0 : t ≠ 0) (h1 : t ≠ 1) : Y e t ∉ range rectangle := by
    rintro ⟨p,hp⟩
    have eq : B p = X e t := F.injective ((act _).trans hp)
    obtain ⟨side,h|h⟩ := (frame.incidence e p).mp ⟨t,eq.symm⟩
    · exact h1 ((frame.arc_emb e).injective (eq.symm.trans
        ((congrArg B (Prod.ext side h)).trans (frame.finish e).symm)))
    · exact h0 ((frame.arc_emb e).injective (eq.symm.trans
        ((congrArg B (Prod.ext side h)).trans (frame.start e).symm)))
  have subA (e) : range (X e) ⊆ range (a e) := (frame.components e).symm ▸ subset_union_left
  have apart : Disjoint (range (Y false)) (range (Y true)) := by
    simpa [Y,range_comp] using! disjoint_image_of_injective F.injective
      (s.circles_disjoint.mono (subA false) (subA true))
  have closedB : IsClosed (range rectangle) := bandImage ▸
    ((isCompact_range s.band_embedded.continuous).image F.continuous).isClosed
  obtain ⟨H,fix,poly⟩ := two_repairs one Y emb _ toRound start finish _ closedB outside apart
  let G := F.trans H
  have still (p) : G (B p) = rectangle p := (congrArg H (act p)).trans (fix (mem_range_self p))
  have moved (e) : P (G '' range (X e)) := by
    change P ((H ∘ F) '' _)
    rw [image_comp,←range_comp]
    exact poly e
  exact ⟨G,X,frame,still,moved⟩

theorem frame_sum_decomposition {S : Set Space} {B : Time × Time → Space}
    {a : Bool → CircleMap} {X : Bool → Time → Space} (frame : Frame S B a X) :
    S = B '' {p | p.2=0 ∨ p.2=1} ∪ (range (X false) ∪ range (X true)) := by
  ext v
  constructor
  · intro hv
    by_cases hit : v ∈ range B
    · obtain ⟨p,rfl⟩ := hit
      exact .inl ⟨p,(frame.trace p).mp hv,rfl⟩
    · obtain ⟨e,mem⟩ := frame.outside v hv hit
      cases e
      · exact .inr (.inl mem)
      · exact .inr (.inr mem)
  · rintro (⟨p,h,rfl⟩|h|h)
    exacts [(frame.trace p).mpr h,frame.exterior _ h,frame.exterior _ h]

theorem marked_polyhedral_from_intervals (one : SupportedInterval) (J : (ℝ × ℂ) ≃ₜ Space)
    {S : Set Space} {a : Bool → CircleMap} {i : Bool} (s : StandardBandSum S (J ∘ coord) a i)
    (rails : RailNeighborhood S J) : GloballyPolyhedral (marked S (J ∘ coord) a) := by
  let B := J ∘ coord
  obtain ⟨G,X,frame,still,moved⟩ := straightened_frame one J s rails
  refine ⟨G,?_⟩
  intro m
  cases m with
  | band =>
    change Polyhedral (G '' range B)
    rw [←range_comp,show (⇑G ∘ B)=rectangle from funext still]
    exact fixed_pieces.1
  | component e =>
    change Polyhedral (G '' range (a e))
    rw [frame.components e,image_union]
    have eq : G ∘ (fun u : Time => B (face e,u)) = fun u : Time => rectangle (face e,u) := funext fun u => still _
    have last : G '' range (fun u : Time => B (face e,u)) = range (fun u : Time => rectangle (face e,u)) := (range_comp _ _).symm.trans (congrArg range eq)
    rw [last]
    exact (moved e).union (fixed_pieces.2.2 e)
  | sum =>
    have dec := frame_sum_decomposition frame
    change Polyhedral (G '' S)
    rw [dec,image_union,image_union,←image_comp,show (⇑G ∘ B)=rectangle from funext still]
    exact fixed_pieces.2.1.union ((moved false).union (moved true))

theorem b07_from_intervals_and_sphere (one : SupportedInterval) (band : PolyhedralBandSphere) :
    B07SpanSupply := fun J _ _ _ s rails =>
  span_of_polyhedral_sphere band J s (marked_polyhedral_from_intervals one J s rails)

theorem theorem_one_from_intervals_and_sphere (one : SupportedInterval) (band : PolyhedralBandSphere) :
    Manuscript.ManuscriptClaim := manuscript_of_B07 (b07_from_intervals_and_sphere one band)

end
end TrexagonTransfer.PlanarBand.Direct
