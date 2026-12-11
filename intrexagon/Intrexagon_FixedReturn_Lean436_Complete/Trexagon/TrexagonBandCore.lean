import TrexagonCompat
import TrexagonAllSources
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

namespace TrexagonTransfer.PlanarBand
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
open scoped Topology OnePoint
noncomputable section

noncomputable def pole : AmbientThreeSphere :=
  ⟨EuclideanSpace.single (0 : Fin 4) (1 : ℝ), by simp [mem_sphere_zero_iff_norm]⟩

noncomputable def plane : ℝ × ℝ →ₗ[ℝ] Space :=
  packLinear.toLinearMap.comp ((LinearMap.fst ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.toLinearMap.comp (LinearMap.snd ℝ ℝ ℝ)))

private theorem plane_injective : Function.Injective plane := by
  intro x y h
  have eq : (x.1, (x.2 : ℂ)) = (y.1, (y.2 : ℂ)) := packLinear.injective h
  exact Prod.ext (congrArg (Prod.fst : ℝ × ℂ → ℝ) eq) (Complex.ofReal_injective (congrArg (Prod.snd : ℝ × ℂ → ℂ) eq))

noncomputable def footprint (l r : ℝ) : Set (ℝ × ℝ) := Icc l r ×ˢ Icc 0 1

noncomputable def square (l r : ℝ) : Set Space := plane '' footprint l r

noncomputable def rim (l r : ℝ) : Set Space :=
  plane '' {p | p ∈ footprint l r ∧ (p.1 = l ∨ p.1 = r ∨ p.2 = 0 ∨ p.2 = 1)}

noncomputable def cap (left : Bool) : Set Space := if left then square (-1) 0 else square 1 2
noncomputable def loop (left : Bool) : Set Space := if left then rim (-1) 0 else rim 1 2

private theorem rim_subset (l r : ℝ) : rim l r ⊆ square l r :=
  image_mono (Set.sep_subset _ _)

theorem loop_subset_cap (j : Bool) : loop j ⊆ cap j := by
  cases j <;> apply rim_subset

theorem cap_compact (j : Bool) : IsCompact (cap j) := by
  have h (l r : ℝ) : IsCompact (square l r) :=
    (isCompact_Icc.prod isCompact_Icc).image plane.continuous_of_finiteDimensional
  cases j <;> apply h

theorem cap_convex (j : Bool) : Convex ℝ (cap j) := by
  have h (l r : ℝ) : Convex ℝ (square l r) :=
    ((convex_Icc l r).prod (convex_Icc 0 1)).linear_image plane
  cases j <;> apply h

theorem caps_disjoint (j : Bool) : Disjoint (cap (!j)) (cap j) := by
  have h : Disjoint (square (-1) 0) (square 1 2) := by
    apply disjoint_left.mpr
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, eq⟩
    obtain rfl := plane_injective eq
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (hq.1.1.trans hp.1.2)
  cases j
  · exact h
  · exact h.symm

theorem band_inter_cap (j : Bool) : square 0 1 ∩ cap j ⊆ loop j := by
  have left : square 0 1 ∩ square (-1) 0 ⊆ rim (-1) 0 := by
    rintro _ ⟨⟨p,hp,rfl⟩,⟨q,hq,eq⟩⟩
    obtain rfl := plane_injective eq
    exact ⟨_,⟨hq, Or.inr (Or.inl (le_antisymm hq.1.2 hp.1.1))⟩,rfl⟩
  have right : square 0 1 ∩ square 1 2 ⊆ rim 1 2 := by
    rintro _ ⟨⟨p,hp,rfl⟩,⟨q,hq,eq⟩⟩
    obtain rfl := plane_injective eq
    exact ⟨_,⟨hq, Or.inl (le_antisymm hp.1.2 hq.1.1)⟩,rfl⟩
  cases j
  · exact right
  · exact left

noncomputable def StandardPair (L : Bool → Set AmbientThreeSphere) (B : Set AmbientThreeSphere) : Prop :=
  ∃ (H : AmbientThreeSphere ≃ₜ AmbientThreeSphere) (σ : Equiv.Perm Bool),
    H '' B = finitePoint pole '' square 0 1 ∧
    ∀ e, H '' L e = finitePoint pole '' loop (σ e)

private theorem mark_covered {J : (ℝ × ℂ) ≃ₜ Space} {S : Set Space}
    {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) :
    S ⊆ range (J ∘ coord) ∪ (range (A false) ∪ range (A true)) := by
  intro x hx
  by_cases h : x ∈ range (J ∘ coord)
  · exact .inl h
  · exact .inr (std.forward_surgery ▸ (show x ∈ bandSmoothing (J ∘ coord) S from .inl ⟨hx,h⟩))

private theorem links_on_mark {J : (ℝ × ℂ) ≃ₜ Space} {S : Set Space}
    {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    (e : Bool) : range (A e) ⊆ range (J ∘ coord) ∪ S := by
  have h : range (A false) ∪ range (A true) ⊆ range (J ∘ coord) ∪ S := by
    rw [← std.forward_surgery]
    rintro _ (⟨hs,_⟩ | ⟨q,_,rfl⟩)
    · exact .inr hs
    · exact .inl (mem_range_self q)
  cases e
  · exact fun _ hx => h (.inl hx)
  · exact fun _ hx => h (.inr hx)

theorem euclidean_model (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    (model : StandardPair (fun e => finitePoint pole '' range (A e))
      (finitePoint pole '' range (J ∘ coord))) :
    ∃ (W : Space ≃ₜ Space) (σ : Equiv.Perm Bool), W '' range (J ∘ coord) = square 0 1 ∧
      ∀ e, W '' range (A e) = loop (σ e) := by
  let j := finitePoint pole
  let B := J ∘ coord
  let K := range B ∪ S
  have ej := finitePoint_openEmbedding pole
  obtain ⟨F,_,_,_,round⟩ := std.unknot
  have cs : IsCompact S := (F 1).isCompact_image.mp (round ▸ compact_roundCircle)
  have ck : IsCompact K := (isCompact_range std.band_embedded.continuous).union cs
  have conn := compactified_complement pole ck (banded_complement_connected J std.unknot)
  obtain ⟨H,σ,hB,hL⟩ := model
  have pole_outside (E : Set Space) : pole ∉ j '' E := fun h =>
    ((finitePoint_range pole).le (image_subset_range _ _ h)) rfl
  have noB : pole ∉ H '' (j '' range B) := hB.symm ▸ pole_outside _
  have noL (e) : pole ∉ H '' (j '' range (A e)) := (hL e).symm ▸ pole_outside _
  have target : H.symm pole ∉ j '' K := by
    rintro ⟨x,hx,eq⟩
    have same : H (j x) = pole := H.apply_eq_iff_eq_symm_apply.mpr eq
    have parts : x ∈ range B ∪ (range (A false) ∪ range (A true)) :=
      hx.elim Or.inl (fun h => mark_covered std h)
    rcases parts with hb | hl | hr
    · exact noB ⟨_,mem_image_of_mem j hb,same⟩
    · exact noL false ⟨_,mem_image_of_mem j hl,same⟩
    · exact noL true ⟨_,mem_image_of_mem j hr,same⟩
  have base : j (B (0,0)) ∈ j '' K := mem_image_of_mem _ (.inl (mem_range_self _))
  obtain ⟨P,supp,_,clear,fixed,moved⟩ := move_in_spherical_open
    (ck.image ej.continuous).isClosed.isOpen_compl conn
    (o := j (B (0,0))) (fun h => h base) (pole_outside K) target
  have fixPole : (P.trans H) pole = pole := by
    change H (P pole) = pole
    rw [moved, H.apply_symm_apply]
  obtain ⟨W,action⟩ := descend_at_pole pole (P.trans H) fixPole
  have acts (x) (hx : x ∈ K) : j (W x) = H (j x) :=
    (action x).trans (congrArg H (fixed (fun h => clear h (mem_image_of_mem j hx))))
  have transfer (E R : Set Space) (sub : E ⊆ K) (eq : H '' (j '' E) = j '' R) :
      W '' E = R := by
    apply ej.injective.image_injective
    rw [image_image, ← eq, image_image]
    exact image_congr (fun x hx => acts x (sub hx))
  exact ⟨W,σ,transfer _ _ subset_union_left hB,
    fun e => transfer _ _ (links_on_mark std e) (hL e)⟩

theorem span_of_standard_pair (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    {A : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    (model : StandardPair (fun e => finitePoint pole '' range (A e))
      (finitePoint pole '' range (J ∘ coord))) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e) ⊆ side V r i e) ∧
      Nonempty (Span (J ∘ coord) V r) := by
  obtain ⟨W,σ,hB,hL⟩ := euclidean_model J std model
  have tip : J ((face i).val,0) ∈ range (A i) := by
    simpa [coord] using! (std.short_sides i (face i,0)).mpr rfl
  have inside : MapsTo W (range (A i)) (cap (σ i)) := fun _ hx =>
    loop_subset_cap _ ((hL i) ▸ mem_image_of_mem W hx)
  have other : σ (!i) = !(σ i) := by
    have ne : σ (!i) ≠ σ i := fun h => (show (!i) ≠ i by cases i <;> decide) (σ.injective h)
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ ne
  apply span_of_attached_star_convex_set J std W (cap (σ i)) (cap_compact _)
    ((cap_convex _).starConvex (inside tip)) inside
  · intro x hx
    have h : W x ∈ cap (!(σ i)) := other ▸ loop_subset_cap _ ((hL (!i)) ▸ mem_image_of_mem W hx)
    exact fun hc => disjoint_left.mp (caps_disjoint _) h hc
  · intro z hc
    have hb : W (J (z.val,0)) ∈ square 0 1 :=
      hB ▸ mem_image_of_mem W (mem_range_self (f := J ∘ coord) (z,0))
    have hl : W (J (z.val,0)) ∈ W '' range (A i) := (hL i).symm ▸ band_inter_cap _ ⟨hb,hc⟩
    exact (std.short_sides i (z,0)).mp (W.injective.mem_set_image.mp hl)

end
end TrexagonTransfer.PlanarBand

namespace TrexagonTransfer.PlanarBand
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

inductive Polyhedral {E : Type*} [AddCommGroup E] [Module ℝ E] : Set E → Prop
  | empty : Polyhedral ∅
  | univ : Polyhedral univ
  | le (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Polyhedral {x | f x ≤ c}
  | ge (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Polyhedral {x | c ≤ f x}
  | inter {s t : Set E} : Polyhedral s → Polyhedral t → Polyhedral (s ∩ t)
  | union {s t : Set E} : Polyhedral s → Polyhedral t → Polyhedral (s ∪ t)

namespace Polyhedral
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

theorem precomp {s : Set E} (h : Polyhedral s) (g : E' →ₗ[ℝ] E) : Polyhedral (g ⁻¹' s) := by
  induction h with
  | empty => exact .empty
  | univ => exact .univ
  | le f c => exact .le (f.comp g) c
  | ge f c => exact .ge (f.comp g) c
  | inter _ _ l r => exact l.inter r
  | union _ _ l r => exact l.union r

theorem fiber (f : E →ₗ[ℝ] ℝ) (c : ℝ) : Polyhedral {x | f x = c} := by
  convert! (le f c).inter (ge f c) using 1
  ext x
  exact le_antisymm_iff

theorem interval (f : E →ₗ[ℝ] ℝ) (l r : ℝ) : Polyhedral {x | f x ∈ Icc l r} :=
  (ge f l).inter (le f r)

end Polyhedral

inductive Mark
  | band | sum | component (e : Bool)
  deriving DecidableEq

noncomputable def marked (S : Set Space) (b : Time × Time → Space) (a : Bool → CircleMap) : Mark → Set Space
  | .band => range b
  | .sum => S
  | .component e => range (a e)

noncomputable def GloballyPolyhedral (X : Mark → Set Space) : Prop :=
  ∃ F : Space ≃ₜ Space, ∀ m, Polyhedral (F '' X m)

noncomputable def LocallyPolyhedral (X : Mark → Set Space) : Prop :=
  ∀ x : Space, ∃ (F : Space ≃ₜ Space) (U : Set Space), IsOpen U ∧ x ∈ F '' U ∧
    ∀ m, ∃ P : Set Space, Polyhedral P ∧ ∀ y ∈ U, F y ∈ X m ↔ y ∈ P

private structure PatchAt {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    (x : Space) (S B L : Set Space) (g : V ≃ₜ Space) where
  dom : Set V
  op : IsOpen dom
  here : x ∈ g '' dom
  bModel : Set V
  sModel : Set V
  lModel : Set V
  pb : Polyhedral bModel
  ps : Polyhedral sModel
  pl : Polyhedral lModel
  band_iff : ∀ y ∈ dom, g y ∈ B ↔ y ∈ bModel
  sum_iff : ∀ y ∈ dom, g y ∈ S ↔ y ∈ sModel
  link_iff : ∀ y ∈ dom, g y ∈ L ↔ y ∈ lModel

private theorem label_patch_fixed {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (coords : Space ≃L[ℝ] V) {g : V ≃ₜ Space} {x : Space}
    {S : Set Space} {b : Time × Time → Space} {a : Bool → CircleMap}
    (cl : ∀ e, IsClosed (range (a e))) (dis : Disjoint (range (a false)) (range (a true)))
    (p : PatchAt x S (range b) (range (a false) ∪ range (a true)) g) :
    let F := coords.toHomeomorph.trans g
    ∃ U : Set Space, IsOpen U ∧ x ∈ F '' U ∧
      ∀ m, ∃ P : Set Space, Polyhedral P ∧ ∀ y ∈ U, F y ∈ marked S b a m ↔ y ∈ P := by
  classical
  let keep := decide (x ∉ range (a false))
  have off : x ∉ range (a (!keep)) := by
    by_cases h : x ∈ range (a false)
    · simpa [keep,h] using! (disjoint_left.mp dis h)
    · simp [keep,h]
  let F := coords.toHomeomorph.trans g
  let U := (coords ⁻¹' p.dom) ∩ F ⁻¹' (range (a (!keep)))ᶜ
  obtain ⟨v,hv,gv⟩ := p.here
  have here : F (coords.symm v) = x := by simpa [F] using! gv
  refine ⟨U,(p.op.preimage coords.continuous).inter
    ((cl _).isOpen_compl.preimage F.continuous),⟨coords.symm v,⟨?_,?_⟩,here⟩,?_⟩
  · simpa using! hv
  · change F (coords.symm v) ∉ _
    rwa [here]
  intro m
  cases m with
  | band =>
    exact ⟨coords ⁻¹' p.bModel,p.pb.precomp coords.toLinearMap,
      fun y hy => p.band_iff _ hy.1⟩
  | sum =>
    exact ⟨coords ⁻¹' p.sModel,p.ps.precomp coords.toLinearMap,
      fun y hy => p.sum_iff _ hy.1⟩
  | component e =>
    by_cases same : e = keep
    · subst e
      refine ⟨coords ⁻¹' p.lModel,p.pl.precomp coords.toLinearMap,fun y hy => ?_⟩
      apply Iff.trans _ (p.link_iff _ hy.1)
      have out : F y ∉ range (a (!keep)) := hy.2
      change F y ∈ range (a keep) ↔ F y ∈ range (a false) ∪ range (a true)
      exact (show ∀ k : Bool, F y ∉ range (a (!k)) →
        (F y ∈ range (a k) ↔ F y ∈ range (a false) ∪ range (a true)) by
        intro k hk
        cases k
        · exact ⟨Or.inl, fun h => h.resolve_right hk⟩
        · exact ⟨Or.inr, fun h => h.resolve_left hk⟩) keep out
    · have other : e = !keep := (show ∀ u v : Bool, u ≠ v → u = !v by decide) _ _ same
      exact ⟨∅,.empty,fun _ hy => iff_of_false (other ▸ hy.2) (fun h => h)⟩

private theorem label_patch {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (coords : Space ≃L[ℝ] V) {g : V ≃ₜ Space} {x : Space}
    {S : Set Space} {b : Time × Time → Space} {a : Bool → CircleMap}
    (cl : ∀ e, IsClosed (range (a e))) (dis : Disjoint (range (a false)) (range (a true)))
    (p : PatchAt x S (range b) (range (a false) ∪ range (a true)) g) :
    ∃ (F : Space ≃ₜ Space) (U : Set Space), IsOpen U ∧ x ∈ F '' U ∧
      ∀ m, ∃ P : Set Space, Polyhedral P ∧ ∀ y ∈ U, F y ∈ marked S b a m ↔ y ∈ P := by
  exact ⟨_, label_patch_fixed coords cl dis p⟩

private noncomputable def ribbonAxial : ℝ × ℂ →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℂ
private noncomputable def ribbonReal : ℝ × ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)
private noncomputable def ribbonImag : ℝ × ℂ →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ)

private theorem interval_on_real_axis (w : ℂ) :
    (∃ t : Time, w = (t.val : ℂ)) ↔ w.re ∈ Icc (0:ℝ) 1 ∧ w.im = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t.property,rfl⟩
  · rintro ⟨ht,hi⟩
    exact ⟨⟨w.re,ht⟩,Complex.ext rfl hi⟩

private theorem complex_fiber (c : ℝ) : Polyhedral {p : ℝ × ℂ | p.2 = (c : ℂ)} := by
  convert! (Polyhedral.fiber ribbonReal c).inter (Polyhedral.fiber ribbonImag 0) using 1
  ext p
  exact Complex.ext_iff

private noncomputable def ends (p : ℝ × ℂ) : Prop := p.1 = 0 ∨ p.1 = 1
private noncomputable def railLines (p : ℝ × ℂ) : Prop := p.2 = 0 ∨ p.2 = 1
private noncomputable def axisSpan (p : ℝ × ℂ) : Prop := ∃ u : Time, p.2 = (u.val : ℂ)

private theorem band_patch {x : Space} {J : (ℝ × ℂ) ≃ₜ Space} {S : Set Space}
    {a : Bool → CircleMap} {i : Bool} (std : StandardBandSum S (J ∘ coord) a i)
    (rails : RailNeighborhood S J) (hit : x ∈ range (J ∘ coord)) :
    Nonempty (PatchAt x S (range (J ∘ coord)) (range (a false) ∪ range (a true)) J) := by
  obtain ⟨q,rfl⟩ := hit
  obtain ⟨U,op,sq,localSum⟩ := rails
  have linkNear := local_surgery_coordinates std.forward_surgery J U (fun _ => rfl) localSum
  have spanP : Polyhedral {p : ℝ × ℂ | axisSpan p} := by
    convert! (Polyhedral.interval ribbonReal 0 1).inter (Polyhedral.fiber ribbonImag 0) using 1
    ext p
    exact interval_on_real_axis _
  have endsP : Polyhedral {p | ends p} := (Polyhedral.fiber ribbonAxial 0).union (Polyhedral.fiber ribbonAxial 1)
  have railsP : Polyhedral {p | railLines p} := by
    simpa [railLines] using! (complex_fiber 0).union (complex_fiber 1)
  have outsideP := (Polyhedral.le ribbonAxial 0).union (Polyhedral.ge ribbonAxial 1)
  refine ⟨⟨U,op,⟨coord q,sq q,rfl⟩,_,_,_,(Polyhedral.interval ribbonAxial 0 1).inter spanP,
    railsP,(railsP.inter outsideP).union (endsP.inter spanP),?_,localSum,?_⟩⟩
  · intro p _
    constructor
    · rintro ⟨u,eq⟩
      obtain rfl := J.injective eq
      exact ⟨u.1.property,u.2,rfl⟩
    · rintro ⟨hz,u,hu⟩
      exact ⟨(⟨p.1,hz⟩,u),congrArg J (Prod.ext rfl hu.symm)⟩
  · intro p hp
    rw [linkNear p hp]
    change ((p.2 = 0 ∨ p.2 = 1) ∧ p.1 ∉ Icc 0 1) ∨
      ((p.1 = 0 ∨ p.1 = 1) ∧ axisSpan p) ↔
      (railLines p ∧ (p.1 ≤ 0 ∨ 1 ≤ p.1)) ∨ (ends p ∧ axisSpan p)
    have atRail (h : railLines p) : axisSpan p := by
      rcases h with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    simp only [railLines,ends,mem_Icc,not_and_or,not_le]
    constructor
    · rintro (⟨lr,x0|x1⟩|cap)
      · exact .inl ⟨lr,.inl x0.le⟩
      · exact .inl ⟨lr,.inr x1.le⟩
      · exact .inr cap
    · rintro (⟨lr,x0|x1⟩|cap)
      · rcases lt_or_eq_of_le x0 with h|h
        · exact .inl ⟨lr,.inl h⟩
        · exact .inr ⟨.inl h,atRail lr⟩
      · rcases lt_or_eq_of_le x1 with h|h
        · exact .inl ⟨lr,.inr h⟩
        · exact .inr ⟨.inr h.symm,atRail lr⟩
      · exact .inr cap

theorem fixed_band_models (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {a : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) a i) (rails : RailNeighborhood S J)
    {x : Space} (hit : x ∈ range (J ∘ coord)) :
    let F := packLinear.symm.toHomeomorph.trans J
    ∃ U : Set Space, IsOpen U ∧ x ∈ F '' U ∧
      ∀ m, ∃ P : Set Space, Polyhedral P ∧ ∀ y ∈ U, F y ∈ marked S (J ∘ coord) a m ↔ y ∈ P := by
  obtain ⟨p⟩ := band_patch std rails hit
  exact label_patch_fixed packLinear.symm
    (fun e => (isCompact_range (std.circles_embedded e).continuous).isClosed) std.circles_disjoint p

private theorem square_wire : Polyhedral {y : Fin 3 → ℝ | y 2 = 0 ∧ ‖y‖ = 1} := by
  let f (i : Fin 3) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  let bounded (i : Fin 3) := {y : Fin 3 → ℝ | y i ∈ Icc (-1 : ℝ) 1}
  let boundary (i : Fin 3) := {y : Fin 3 → ℝ | y i = -1 ∨ y i = 1}
  have pb (i : Fin 3) : Polyhedral (bounded i) := Polyhedral.interval (f i) (-1) 1
  have pe (i : Fin 3) : Polyhedral (boundary i) := (Polyhedral.fiber (f i) (-1)).union (Polyhedral.fiber (f i) 1)
  convert! (Polyhedral.fiber (f 2) 0).inter
    (((pb 0).inter ((pb 1).inter (pb 2))).inter ((pe 0).union ((pe 1).union (pe 2)))) using 1
  ext y
  change (y 2 = 0 ∧ ‖y‖ = 1) ↔ y 2 = 0 ∧ _
  apply and_congr_right
  intro _
  have upper : ‖y‖ ≤ 1 ↔ ∀ i, -1 ≤ y i ∧ y i ≤ 1 := by
    simp only [pi_norm_le_iff_of_nonneg zero_le_one,Real.norm_eq_abs,abs_le]
  have lower : 1 ≤ ‖y‖ ↔ ∃ i, y i ≤ -1 ∨ 1 ≤ y i := by
    rw [←not_lt,pi_norm_lt_iff zero_lt_one]
    simp only [Real.norm_eq_abs,abs_lt,not_forall,not_and_or,not_lt]
  have equiv : ‖y‖ = 1 ↔ (∀ i, y i ∈ Icc (-1 : ℝ) 1) ∧
      ∃ i, y i = -1 ∨ y i = 1 := by
    constructor
    · intro unit
      have bounds := upper.mp unit.le
      obtain ⟨i,h|h⟩ := lower.mp unit.ge
      · exact ⟨bounds,i,.inl (le_antisymm h (bounds i).1)⟩
      · exact ⟨bounds,i,.inr (le_antisymm (bounds i).2 h)⟩
    · rintro ⟨bounds,i,hi⟩
      exact le_antisymm (upper.mpr bounds)
        (lower.mpr ⟨i,hi.imp (fun h => h.le) (fun h => h.ge)⟩)
  rw [equiv]
  simp only [Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.val_zero,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,IsEmpty.forall_iff,IsEmpty.exists_iff,and_true,or_false,mem_inter_iff,
    mem_union,bounded,boundary,mem_setOf_eq]

theorem local_models (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {a : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) a i) (rails : RailNeighborhood S J) :
    LocallyPolyhedral (marked S (J ∘ coord) a) := by
  intro x
  have cl (e) := (isCompact_range (std.circles_embedded e).continuous).isClosed
  by_cases hit : x ∈ range (J ∘ coord)
  · obtain ⟨p⟩ := band_patch std rails hit
    exact label_patch packLinear.symm cl std.circles_disjoint p
  · obtain ⟨F,_,_,_,h⟩ := std.unknot
    change (F 1) '' S = roundCircle at h
    obtain ⟨R,hR⟩ := round_to_square
    let g := R.symm.trans (F 1).symm
    have equivS (y) : g y ∈ S ↔ y 2 = 0 ∧ ‖y‖ = 1 := by
      calc g y ∈ S ↔ (F 1) (g y) ∈ (F 1) '' S := (F 1).injective.mem_set_image.symm
           _ ↔ R.symm y ∈ roundCircle := by
             rw [show (F 1) (g y) = R.symm y from (F 1).apply_symm_apply _, h]
           _ ↔ y 2 = 0 ∧ ‖y‖ = 1 := by simpa using! hR (R.symm y)
    obtain ⟨V,op,xv,apart,eq⟩ := exterior_neighborhood_of_surgery
      std.band_embedded.continuous std.forward_surgery hit
    let dom := g ⁻¹' V
    have p : PatchAt x S (range (J ∘ coord)) (range (a false) ∪ range (a true)) g :=
      ⟨dom,op.preimage g.continuous,⟨g.symm x,by simpa [dom] using! xv,g.apply_symm_apply x⟩,
       ∅,_,_,.empty,square_wire,square_wire,
       fun y hy => iff_of_false (disjoint_left.mp apart hy) (fun h => h),
       fun y _ => equivS y,fun y hy => by
         have t : g y ∈ S ↔ g y ∈ range (a false) ∪ range (a true) := by
           have := Set.ext_iff.mp eq (g y)
           simpa [mem_inter_iff,show g y ∈ V from hy] using! this
         exact t.symm.trans (equivS y)⟩
    exact label_patch (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)) cl std.circles_disjoint p

end
end TrexagonTransfer.PlanarBand

namespace TrexagonTransfer.PlanarBand
open Set Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

namespace MaterialModel

abbrev V := ℝ × (ℝ × ℝ)
abbrev Cells := (Time × Time) ⊕ (Bool × Time)

noncomputable def sheet (p : Time × Time) : V := (p.1.val,p.2.val,0)

noncomputable def arch (e : Bool) (t : Time) : V := ((face e).val,1-t.val,min t.val (1-t.val))

noncomputable def draw : Cells → V := Sum.elim sheet (fun et => arch et.1 et.2)

private theorem draw_cont : Continuous draw := by
  apply Continuous.sumElim
  · unfold sheet
    fun_prop
  · apply continuous_prod_of_discrete_left.mpr
    intro e
    unfold arch
    fun_prop

private noncomputable def x : V →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (ℝ × ℝ)
private noncomputable def y : V →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
private noncomputable def z : V →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))

private theorem sheet_poly : Polyhedral (range sheet) := by
  convert! (Polyhedral.interval x 0 1).inter ((Polyhedral.interval y 0 1).inter (Polyhedral.fiber z 0)) using 1
  ext v
  change (∃ p, sheet p = v) ↔ v.1 ∈ Icc 0 1 ∧ v.2.1 ∈ Icc 0 1 ∧ v.2.2 = 0
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p.1.property,p.2.property,rfl⟩
  · rintro ⟨hx,hy,hz⟩
    exact ⟨(⟨v.1,hx⟩,⟨v.2.1,hy⟩), Prod.ext rfl (Prod.ext rfl hz.symm)⟩

private theorem arch_poly (e : Bool) : Polyhedral (range (arch e)) := by
  convert! (Polyhedral.fiber x (face e).val).inter ((Polyhedral.interval y 0 1).inter
    ((Polyhedral.le (z-y) 0).inter ((Polyhedral.le (z+y) 1).inter
      ((Polyhedral.fiber (z-y) 0).union (Polyhedral.fiber (z+y) 1))))) using 1
  ext v
  change (∃ t, arch e t = v) ↔ v.1 = (face e).val ∧ v.2.1 ∈ Icc 0 1 ∧
    v.2.2-v.2.1 ≤ 0 ∧ v.2.2+v.2.1 ≤ 1 ∧ (v.2.2-v.2.1=0 ∨ v.2.2+v.2.1=1)
  constructor
  · rintro ⟨t,rfl⟩
    change (face e).val = (face e).val ∧ 1-t.val ∈ Icc 0 1 ∧
      min t.val (1-t.val) - (1-t.val) ≤ 0 ∧ min t.val (1-t.val) + (1-t.val) ≤ 1 ∧
      (min t.val (1-t.val) - (1-t.val) = 0 ∨ min t.val (1-t.val) + (1-t.val) = 1)
    have lo := t.property.1
    have hi := t.property.2
    rcases le_total t.val (1-t.val) with h|h
    · rw [min_eq_left h]
      refine ⟨rfl,⟨by linarith,by linarith⟩,by linarith,by linarith,.inr (by ring)⟩
    · rw [min_eq_right h]
      refine ⟨rfl,⟨by linarith,by linarith⟩,by linarith,by linarith,.inl (by ring)⟩
  · rintro ⟨hx,hy,lo,hi,hz⟩
    let t : Time := ⟨1-v.2.1,⟨by linarith [hy.2],by linarith [hy.1]⟩⟩
    refine ⟨t,Prod.ext hx.symm (Prod.ext (by change 1-(1-v.2.1)=v.2.1; ring) ?_)⟩
    change min (1-v.2.1) (1-(1-v.2.1))=v.2.2
    rw [show 1-(1-v.2.1)=v.2.1 by ring]
    rcases hz with hz|hz
    · rw [min_eq_right (by linarith)]
      linarith
    · rw [min_eq_left (by linarith)]
      linarith

noncomputable def body : Set V := range draw

private theorem body_eq : body = range sheet ∪ (range (arch false) ∪ range (arch true)) := by
  ext v
  constructor
  · rintro ⟨p,rfl⟩
    rcases p with p|⟨e,t⟩
    · exact .inl (mem_range_self p)
    · cases e
      · exact .inr (.inl (mem_range_self t))
      · exact .inr (.inr (mem_range_self t))
  · rintro (⟨p,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩)
    · exact ⟨.inl p,rfl⟩
    · exact ⟨.inr (false,t),rfl⟩
    · exact ⟨.inr (true,t),rfl⟩

theorem body_poly : Polyhedral body :=
  body_eq ▸ sheet_poly.union ((arch_poly false).union (arch_poly true))

theorem body_compact : IsCompact body := isCompact_range draw_cont

noncomputable def part : Mark → Set V
  | .band => range sheet
  | .sum => (range sheet ∩ {v | v.2.1=0 ∨ v.2.1=1}) ∪ (range (arch false) ∪ range (arch true))
  | .component e => (range sheet ∩ {v | v.1=(face e).val}) ∪ range (arch e)

theorem part_poly (m : Mark) : Polyhedral (part m) := by
  cases m with
  | band => exact sheet_poly
  | sum =>
    exact (sheet_poly.inter ((Polyhedral.fiber y 0).union (Polyhedral.fiber y 1))).union
      ((arch_poly false).union (arch_poly true))
  | component e => exact (sheet_poly.inter (Polyhedral.fiber x (face e).val)).union (arch_poly e)

theorem body_parts : body = part .band ∪ part .sum := by
  rw [body_eq]
  apply le_antisymm
  · rintro v (h|h)
    · exact .inl h
    · exact .inr (.inr h)
  · rintro v (h|⟨h,_⟩|h)
    exacts [.inl h,.inl h,.inr h]

theorem part_sub (m : Mark) : part m ⊆ body := by
  rw [body_eq]
  cases m with
  | band => exact subset_union_left
  | sum => rintro v (⟨h,_⟩|h); exacts [.inl h,.inr h]
  | component e =>
    rintro v (⟨h,_⟩|h)
    · exact .inl h
    · cases e
      · exact .inr (.inl h)
      · exact .inr (.inr h)

private noncomputable def attachment (p : Time × Time) (e : Bool) (t : Time) : Prop :=
  (t=0 ∧ p=(face e,1)) ∨ (t=1 ∧ p=(face e,0))

private theorem model_cross (p : Time × Time) (e : Bool) (t : Time) :
    sheet p = arch e t ↔ attachment p e t := by
  constructor
  · intro hit
    have hx : p.1=face e := Subtype.ext (congrArg Prod.fst hit)
    have hy : p.2.val=1-t.val := congrArg (fun v : V => v.2.1) hit
    have hz : 0=min t.val (1-t.val) := congrArg (fun v : V => v.2.2) hit
    rcases min_cases t.val (1-t.val) with h|h
    · have zt : t.val=0 := h.1.symm.trans hz.symm
      exact .inl ⟨Subtype.ext zt,Prod.ext hx (Subtype.ext (by change p.2.val=1; linarith))⟩
    · have ot : t.val=1 := by linarith [h.1]
      exact .inr ⟨Subtype.ext ot,Prod.ext hx (Subtype.ext (by change p.2.val=0; linarith))⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [sheet,arch]

private theorem material_cross {S B A X} (f : Frame S B A X) (p : Time × Time) (e : Bool) (t : Time) :
    B p = X e t ↔ attachment p e t := by
  constructor
  · intro hit
    obtain ⟨hf,hu|hu⟩ := (f.incidence e p).mp ⟨t,hit.symm⟩
    · have eq : p=(face e,0) := Prod.ext hf hu
      exact .inr ⟨(f.arc_emb e).injective (hit.symm.trans ((congrArg B eq).trans (f.finish e).symm)),eq⟩
    · have eq : p=(face e,1) := Prod.ext hf hu
      exact .inl ⟨(f.arc_emb e).injective (hit.symm.trans ((congrArg B eq).trans (f.start e).symm)),eq⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact (f.start e).symm
    · exact (f.finish e).symm

private noncomputable def realise (B : (Time × Time) → Space) (X : Bool → Time → Space) : Cells → Space :=
  Sum.elim B (fun et => X et.1 et.2)

private theorem fibers {S B A X} (f : Frame S B A X) (dis : Disjoint (range (A false)) (range (A true))) :
    ∀ p q, draw p = draw q ↔ realise B X p = realise B X q := by
  have bInj : Function.Injective sheet := fun _ _ h => Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg (fun v : V => v.2.1) h))
  have arInj : Function.Injective (fun et : Bool × Time => arch et.1 et.2) := by
    rintro ⟨e,s⟩ ⟨k,t⟩ h
    have first : (face e).val = (face k).val := congrArg Prod.fst h
    have second : 1-s.val = 1-t.val := congrArg (fun v : V => v.2.1) h
    refine Prod.ext ?_ (Subtype.ext (by linarith))
    cases e <;> cases k <;> norm_num [face] at first <;> rfl
  have exInj : Function.Injective (fun et : Bool × Time => X et.1 et.2) := by
    rintro ⟨e,s⟩ ⟨k,t⟩ h
    change X e s = X k t at h
    have on (j u) : X j u ∈ range (A j) := (f.components j).symm ▸ Or.inl (mem_range_self u)
    have same : e=k := by
      cases e <;> cases k
      · rfl
      · exact (disjoint_left.mp dis (on false s) (h.symm ▸ on true t)).elim
      · exact (disjoint_left.mp dis (h.symm ▸ on false t) (on true s)).elim
      · rfl
    subst k
    exact Prod.ext rfl ((f.arc_emb e).injective h)
  rintro (p|⟨e,t⟩) (q|⟨k,s⟩)
  · exact bInj.eq_iff.trans f.band_emb.injective.eq_iff.symm
  · exact (model_cross p k s).trans (material_cross f p k s).symm
  · exact eq_comm.trans (((model_cross q e t).trans (material_cross f q e t).symm).trans eq_comm)
  · exact arInj.eq_iff.trans exInj.eq_iff.symm

theorem embedded_model (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap} {i : Bool}
    (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J) :
    ∃ g : body → Space, IsEmbedding g ∧
      ∀ m, g '' ((Subtype.val : body → V) ⁻¹' part m) = marked S (J ∘ coord) A m := by
  let B := J ∘ coord
  obtain ⟨U,_,sub,near⟩ := rails
  have trace (p : Time × Time) : B p∈S ↔ p.2=0 ∨ p.2=1 := by
    change J (coord p)∈S ↔ _
    rw [near (coord p) (sub p)]
    change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
    constructor
    · exact fun h => h.imp (fun eq => Subtype.ext (Complex.ofReal_injective eq)) (fun eq => Subtype.ext (Complex.ofReal_injective eq))
    · rintro (eq|eq) <;> rw [eq] <;> simp
  obtain ⟨X,f⟩ := frame_from_surgery std.band_embedded std.circles_embedded std.circles_disjoint
    std.forward_surgery (fun e => (std.short_sides e _).mpr rfl) trace
  let q : Cells → body := rangeFactorization draw
  letI : CompactSpace body := isCompact_iff_compactSpace.mp body_compact
  obtain ⟨g,eg,acts⟩ := BandAnnulus.paste_embedding q (draw_cont.subtype_mk _) (by rintro ⟨v,p,hp⟩; exact ⟨p,Subtype.ext hp⟩)
    (realise B X) (f.band_emb.continuous.sumElim (continuous_prod_of_discrete_left.mpr
      (fun e => (f.arc_emb e).continuous))) (fun p r => Subtype.ext_iff.trans (fibers f std.circles_disjoint p r))
  have inside (v : body) (p : Cells) (eq : draw p = v.val) : g v = realise B X p :=
    (congrArg g (show v=q p from Subtype.ext eq.symm)).trans (acts p)
  refine ⟨g,eg,?_⟩
  intro m
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    cases m with
    | band =>
      obtain ⟨p,eq⟩ := hv
      exact ⟨p,(inside v (.inl p) eq).symm⟩
    | sum =>
      rcases hv with ⟨⟨p,eq⟩,h⟩|⟨t,eq⟩|⟨t,eq⟩
      · rw [inside v (.inl p) eq]
        apply (trace p).mpr
        change v.val.2.1=0 ∨ v.val.2.1=1 at h
        rw [←eq] at h
        exact h.imp (fun k => Subtype.ext k) (fun k => Subtype.ext k)
      · rw [inside v (.inr (false,t)) eq]
        exact f.exterior false (mem_range_self t)
      · rw [inside v (.inr (true,t)) eq]
        exact f.exterior true (mem_range_self t)
    | component e =>
      rcases hv with ⟨⟨p,eq⟩,h⟩|⟨t,eq⟩
      · rw [inside v (.inl p) eq]
        apply (std.short_sides e p).mpr
        exact Subtype.ext ((congrArg Prod.fst eq).trans h)
      · rw [inside v (.inr (e,t)) eq]
        change X e t ∈ range (A e)
        exact (f.components e).symm ▸ Or.inl (mem_range_self t)
  · intro hu
    have lift_piece (p : Cells) (hp : draw p ∈ part m) (eq : realise B X p=u) :
        u∈g '' ((Subtype.val : body → V) ⁻¹' part m) :=
      ⟨q p,hp,(acts p).trans eq⟩
    cases m with
    | band =>
      obtain ⟨p,rfl⟩ := hu
      exact lift_piece (.inl p) (mem_range_self p) rfl
    | sum =>
      by_cases hb : u∈range B
      · obtain ⟨p,rfl⟩ := hb
        have h := (trace p).mp hu
        exact lift_piece (.inl p) (.inl ⟨mem_range_self p,h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩) rfl
      · obtain ⟨e,t,eq⟩ := f.outside u hu hb
        apply lift_piece (.inr (e,t)) _ eq
        cases e
        · exact .inr (.inl (mem_range_self t))
        · exact .inr (.inr (mem_range_self t))
    | component e =>
      change u∈range (A e) at hu
      rw [f.components e] at hu
      rcases hu with ⟨t,rfl⟩|⟨t,rfl⟩
      · exact lift_piece (.inr (e,t)) (.inr (mem_range_self t)) rfl
      · exact lift_piece (.inl (face e,t)) (.inl ⟨mem_range_self _,rfl⟩) rfl

theorem carrier_eq {g : body → Space} {X : Mark → Set Space}
    (images : ∀ m, g '' ((Subtype.val : body → V) ⁻¹' part m) = X m) :
    range g = X .band ∪ X .sum := by
  rw [←images .band,←images .sum,←image_union,←preimage_union,←body_parts]
  ext u
  exact ⟨fun ⟨v,h⟩ => ⟨v,v.property,h⟩,fun ⟨v,_,h⟩ => ⟨v,h⟩⟩

end MaterialModel
end
end TrexagonTransfer.PlanarBand

namespace TrexagonTransfer.PlanarBand
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
open scoped Topology OnePoint
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

noncomputable def bandSum (b : Time × Time → Space) (a : Bool → CircleMap) : Set Space :=
  bandSmoothing (b ∘ Prod.swap) (range (a false) ∪ range (a true))

theorem bandSum_edges (b : Time × Time → Space) (a : Bool → CircleMap) :
    bandSum b a = ((range (a false) ∪ range (a true)) \ range b) ∪
      b '' {p | p.2 = 0 ∨ p.2 = 1} := by
  have r : range (b ∘ Prod.swap) = range b := by
    ext y
    exact ⟨fun ⟨p,h⟩ => ⟨p.swap,h⟩,fun ⟨p,h⟩ => ⟨p.swap,h⟩⟩
  unfold bandSum bandSmoothing
  rw [r]
  congr 1
  ext y
  exact ⟨fun ⟨p,h,e⟩ => ⟨p.swap,h,e⟩,fun ⟨p,h,e⟩ => ⟨p.swap,h,e⟩⟩

private theorem bandSum_image (F : Space ≃ₜ Space) (b : Time × Time → Space) (a : Bool → CircleMap) :
    bandSum (F ∘ b) (fun e => F ∘ a e) = F '' bandSum b a := by
  simp only [bandSum_edges,range_comp,image_union,image_diff F.injective,image_comp]

private noncomputable def compactify (F : Space ≃ₜ Space) : AmbientThreeSphere ≃ₜ AmbientThreeSphere :=
  ((compactificationToSphere pole).symm.trans F.onePointCongr).trans (compactificationToSphere pole)

private theorem compactify_on (F : Space ≃ₜ Space) (x : Space) :
    compactify F (finitePoint pole x) = finitePoint pole (F x) := by
  unfold finitePoint compactify
  simp

private theorem pull_back_standard (F : Space ≃ₜ Space) (L : Bool → Set Space) (B : Set Space)
    (h : StandardPair (fun e => finitePoint pole '' (F '' L e)) (finitePoint pole '' (F '' B))) :
    StandardPair (fun e => finitePoint pole '' L e) (finitePoint pole '' B) := by
  obtain ⟨H, σ, hb, hl⟩ := h
  have transfer (D : Set Space) :
      ((compactify F).trans H) '' (finitePoint pole '' D) = H '' (finitePoint pole '' (F '' D)) := by
    simp only [Set.image_image,Homeomorph.trans_apply,compactify_on]
  exact ⟨(compactify F).trans H,σ,(transfer B).trans hb,fun e => (transfer _).trans (hl e)⟩

noncomputable def ClosedPolyhedralPatches (K : Set Space) : Prop :=
  ∀ x ∈ K, ∃ (F : Space ≃ₜ (Fin 3 → ℝ)) (D : Set (Fin 3 → ℝ)),
    IsCompact D ∧ D ∈ 𝓝 (F x) ∧ Polyhedral D ∧ Polyhedral (D ∩ F.symm ⁻¹' K)

theorem sup_cube_poly (v : Fin 3 → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Polyhedral (closedBall v r) := by
  let proj (i : Fin 3) := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  let box (i : Fin 3) : Set (Fin 3 → ℝ) := {w | w i ∈ Icc (v i-r) (v i+r)}
  have poly (i) : Polyhedral (box i) := Polyhedral.interval (proj i) _ _
  convert! (poly 0).inter ((poly 1).inter (poly 2)) using 1
  ext w
  simp only [Metric.mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg hr,
    Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have coord (i : Fin 3) : (-r ≤ w i-v i ∧ w i-v i ≤ r) ↔ w i ∈ Icc (v i-r) (v i+r) := by
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simp only [coord,Fin.forall_fin_succ,Fin.val_zero,Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two,IsEmpty.forall_iff,and_true,mem_inter_iff,box,mem_setOf_eq]

theorem closed_carrier_patches {X : Mark → Set Space} (localCharts : LocallyPolyhedral X) :
    ClosedPolyhedralPatches (X .band ∪ X .sum) := by
  intro x _
  obtain ⟨G,U,hU,⟨u,hu,gu⟩,models⟩ := localCharts x
  obtain ⟨B,pB,iB⟩ := models .band
  obtain ⟨S,pS,iS⟩ := models .sum
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let F := G.symm.trans E.toHomeomorph
  let v := E u
  have fv : F x = v := by simp [F,v,←gu]
  have op : IsOpen (E.symm ⁻¹' U) := hU.preimage E.symm.continuous
  have here : v ∈ E.symm ⁻¹' U := by simpa [v] using! hu
  obtain ⟨r,hr,ballU⟩ := Metric.isOpen_iff.mp op v here
  let D := closedBall v (r/2)
  have small : (r/2) < r := by linarith
  have pos : 0 < r/2 := by linarith
  have sub : D ⊆ E.symm ⁻¹' U := (closedBall_subset_ball small).trans ballU
  have pd : Polyhedral D := sup_cube_poly v pos.le
  refine ⟨F,D,isCompact_closedBall ..,fv.symm ▸ closedBall_mem_nhds _ pos,pd,?_⟩
  convert! pd.inter ((pB.union pS).precomp E.symm.toLinearMap) using 1
  ext w
  apply and_congr_right
  intro hw
  exact or_congr (iB _ (sub hw)) (iS _ (sub hw))

end
end TrexagonTransfer.PlanarBand
