import TrexagonCompat
import Trefoil.B07RoundExterior

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
open private segments_contain segments_compact segments_star original_component_parts from Trefoil.B07RoundExterior

noncomputable def chordSide (p q x : Space) : ℝ := (q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)

private theorem chordSide_edge (p q x y : Space) (t : ℝ) :
    chordSide p q (edge x y t)=(1-t)*chordSide p q x+t*chordSide p q y := by
  change (q 0-p 0)*((1-t)*x 1+t*y 1-p 1)-(q 1-p 1)*((1-t)*x 0+t*y 0-p 0)=_
  unfold chordSide
  ring

private theorem on_round {x : Space} (hx : x∈roundCircle) : x 2=0 ∧ (x 0)^2+(x 1)^2=1 := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨rfl,Real.cos_sq_add_sin_sq a⟩

private theorem plane_ext {x y : Space} (zero : x 0=y 0) (one : x 1=y 1) (two : x 2=y 2) : x=y := by
  ext i; fin_cases i <;> assumption

private theorem secant_intersections {p q x : Space} (hp : p∈roundCircle) (hq : q∈roundCircle)
    (hx : x∈roundCircle) (different : p≠q) (side : chordSide p q x=0) : x=p ∨ x=q := by
  obtain ⟨p2,hpn⟩ := on_round hp
  obtain ⟨q2,hqn⟩ := on_round hq
  obtain ⟨x2,hxn⟩ := on_round hx
  have sep : q 0≠p 0 ∨ q 1≠p 1 := by
    by_contra! both
    exact different (plane_ext both.1.symm both.2.symm (p2.trans q2.symm))
  have delta : 0<(q 0-p 0)^2+(q 1-p 1)^2 := by
    rcases sep with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  unfold chordSide at side
  obtain ⟨a,ax,ay⟩ : ∃ a : ℝ, x 0=p 0+a*(q 0-p 0) ∧ x 1=p 1+a*(q 1-p 1) := by
    rcases sep with h|h
    · refine ⟨(x 0-p 0)/(q 0-p 0),?_,?_⟩
      · field_simp [sub_ne_zero.mpr h] <;> ring
      · field_simp [sub_ne_zero.mpr h]; linarith only [side]
    · refine ⟨(x 1-p 1)/(q 1-p 1),?_,?_⟩
      · field_simp [sub_ne_zero.mpr h]; linarith only [side]
      · field_simp [sub_ne_zero.mpr h] <;> ring
  rw [ax,ay] at hxn
  have prod : a*(a-1)*((q 0-p 0)^2+(q 1-p 1)^2)=0 := by
    linear_combination hxn - a*hqn - (1-a)*hpn
  rcases mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right delta.ne') with zero|one
  · left
    apply plane_ext (by simpa [zero] using! ax) (by simpa [zero] using! ay) (x2.trans p2.symm)
  · right
    have a1 : a=1 := sub_eq_zero.mp one
    apply plane_ext (by simpa [a1] using! ax) (by simpa [a1] using! ay) (x2.trans q2.symm)

theorem exterior_cone_misses_secant {Z : Set Space} (connected : IsPreconnected Z) (roundZ : Z⊆roundCircle)
    {v p q : Space} (atV : v∈Z) (hp : p∈roundCircle) (hq : q∈roundCircle) (different : p≠q)
    (offP : p∉Z) (offQ : q∉Z) {x : Space} (inCone : x∈segmentUnion v Z) : chordSide p q x≠0 := by
  let d := chordSide p q
  have cont : Continuous d := by unfold d chordSide; fun_prop
  have nz {y : Space} (hy : y∈Z) : d y≠0 := by
    intro zero
    exact (secant_intersections hp hq (roundZ hy) different zero).elim (fun e => offP (e ▸ hy)) (fun e => offQ (e ▸ hy))
  have sign {y z : Space} (hy : y∈Z) (hz : z∈Z) (pos : 0<d y) : 0<d z := by
    by_contra! le
    obtain ⟨a,ha,zero⟩ := connected.intermediate_value hz hy cont.continuousOn (show 0∈Icc (d z) (d y) from ⟨le,pos.le⟩)
    exact nz ha zero
  obtain ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩ := inCone
  change t∈Icc (0:ℝ) 1 at ht
  change y∈Z at hy
  rw [chordSide_edge]
  rcases ht.2.lt_or_eq with lt|one
  · have s := sub_pos.mpr lt
    rcases lt_or_gt_of_ne (nz atV) with neg|pos
    · have ny : d y<0 := lt_of_le_of_ne (not_lt.mp (fun yes => neg.asymm (sign hy atV yes))) (nz hy)
      exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg s neg) (mul_nonpos_of_nonneg_of_nonpos ht.1 ny.le)).ne
    · exact (add_pos_of_pos_of_nonneg (mul_pos s pos) (mul_nonneg ht.1 (sign atV hy pos).le)).ne'
  · simpa [one] using! nz hy

private theorem exterior_is_arc (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J) (e : Bool) :
    ∃ X : Time → Space, IsEmbedding X ∧ S∩range (A e)=range X := by
  obtain ⟨U,_,sub,near⟩ := rails
  have trace (p : Time × Time) : (J ∘ coord) p∈S ↔ p.2=0 ∨ p.2=1 := by
    change J (coord p)∈S ↔ _
    rw [near (coord p) (sub p)]
    change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
    constructor
    · exact fun h => h.imp (fun eq => Subtype.ext (Complex.ofReal_injective eq)) (fun eq => Subtype.ext (Complex.ofReal_injective eq))
    · rintro (eq|eq) <;> rw [eq] <;> simp
  obtain ⟨X,frame⟩ := frame_from_surgery std.band_embedded std.circles_embedded std.circles_disjoint
    std.forward_surgery (fun e => (std.short_sides e _).mpr rfl) trace
  refine ⟨X e,frame.arc_emb e,?_⟩
  ext x
  constructor
  · rintro ⟨xs,xa⟩
    rw [frame.components e] at xa
    obtain outer|⟨u,rfl⟩ := xa
    · exact outer
    · exact (frame.incidence e (face e,u)).mpr ⟨rfl,(trace _).mp xs⟩
  · intro ext
    exact ⟨frame.exterior e ext,(frame.components e).symm ▸ Or.inl ext⟩

theorem span_of_chord_caps (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (F : Space ≃ₜ Space) (round : F '' S=roundCircle)
    (chords : ∀ e, F '' attachingEdge J e ⊆
      edge (F (J (coord (face e,0)))) (F (J (coord (face e,1)))) '' Icc 0 1) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧ Nonempty (Span (J ∘ coord) V r) := by
  classical
  let B := J ∘ coord
  let Z := F '' (S∩range (A i))
  let v := F (B (face i,0))
  let p := F (B (face (!i),0))
  let q := F (B (face (!i),1))
  have trace := rails
  obtain ⟨U,_,sub,near⟩ := trace
  have onS (e : Bool) (u : Time) (hu : u=0 ∨ u=1) : B (face e,u)∈S := by
    rcases hu with rfl|rfl
    · exact (near _ (sub _)).mpr (.inl rfl)
    · exact (near _ (sub _)).mpr (.inr rfl)
  have onA (e : Bool) (u : Time) : B (face e,u)∈range (A e) := (std.short_sides e _).mpr rfl
  have vIn : v∈Z := mem_image_of_mem F ⟨onS i 0 (.inl rfl),onA i 0⟩
  have endIn : F (B (face i,1))∈Z := mem_image_of_mem F ⟨onS i 1 (.inr rfl),onA i 1⟩
  have onRound (e : Bool) (u : Time) (hu : u=0 ∨ u=1) : F (B (face e,u))∈roundCircle := round ▸ mem_image_of_mem F (onS e u hu)
  have distinct : Disjoint (range (A i)) (range (A (!i))) := by cases i <;> first | exact std.circles_disjoint | exact std.circles_disjoint.symm
  have off (u : Time) : F (B (face (!i),u))∉Z := fun h =>
    disjoint_left.mp distinct (F.injective.mem_set_image.mp h).2 (onA (!i) u)
  have pq : p≠q := fun eq => zero_ne_one (congrArg Prod.snd (std.band_embedded.injective (F.injective eq)))
  have inCircle : Z⊆roundCircle := round ▸ image_mono inter_subset_left
  obtain ⟨X,emb,zeq⟩ := exterior_is_arc J std rails i
  have compact : IsCompact Z  := by
    unfold Z; rw [zeq]
    exact (isCompact_range emb.continuous).image F.continuous
  have connected : IsPreconnected Z  := by
    unfold Z; rw [zeq]
    exact (isPreconnected_range emb.continuous).image F F.continuous.continuousOn
  let K := segmentUnion v Z
  have noCap {x : Space} (xc : x∈attachingEdge J (!i)) (hit : F x∈K) : False := by
    have nz := exterior_cone_misses_secant connected inCircle vIn (onRound (!i) 0 (.inl rfl))
      (onRound (!i) 1 (.inr rfl)) pq (off 0) (off 1) hit
    obtain ⟨t,_,eq⟩ := chords (!i) (mem_image_of_mem F xc)
    apply nz
    rw [←eq]
    change chordSide p q (edge p q t)=0
    rw [chordSide_edge]
    unfold chordSide
    ring
  have tr := fun {x : Space} (xs : x∈S) => round_exterior_trace J std rails F round i xs
  apply span_of_attached_star_convex_set J std F K (segments_compact v compact) (segments_star v Z)
  · intro x hx
    obtain exterior|cap := (original_component_parts J std i) ▸ hx
    · exact segments_contain v (mem_image_of_mem F exterior)
    · obtain ⟨t,ht,eq⟩ := chords i (mem_image_of_mem F cap)
      exact ⟨(t,F (B (face i,1))),⟨ht,endIn⟩,eq⟩
  · intro x hx hit
    obtain exterior|cap := (original_component_parts J std (!i)) ▸ hx
    · exact disjoint_left.mp distinct ((tr exterior.1).mp hit) hx
    · exact noCap cap hit
  · intro z hit
    have zs : J (z.val,0)∈S := (near _ (sub (z,0))).mpr (.inl rfl)
    exact (std.short_sides i (z,0)).mp (by simpa [coord] using! (tr zs).mp hit)

end
end TrexagonTransfer
