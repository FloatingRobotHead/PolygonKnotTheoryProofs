import TrexagonCompat
import Trefoil.InsetBandIncidence

namespace Trefoil.Tangle
open Set Filter Metric Topology
open scoped Topology
noncomputable section

namespace BandTrim
noncomputable def side (W : Space ≃ₜ Space) (r : ℝ) (inside e : Bool) : Set Space :=
  if e=inside then W ⁻¹' ball 0 r else W ⁻¹' (closedBall 0 r)ᶜ

theorem side_open (W : Space ≃ₜ Space) (r : ℝ) (inside e : Bool) : IsOpen (side W r inside e) := by
  by_cases same : e=inside
  · simpa only [side,if_pos same] using! isOpen_ball.preimage W.continuous
  · simpa only [side,if_neg same] using! isClosed_closedBall.isOpen_compl.preimage W.continuous

theorem side_misses {W : Space ≃ₜ Space} {r : ℝ} {inside e : Bool} {x : Space}
    (hx : x∈side W r inside e) : W x∉sphere 0 r := by
  unfold side at hx
  split_ifs at hx with eq
  · exact fun h => (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp h)
  · exact fun h => hx (sphere_subset_closedBall h)

theorem side_disjoint (W : Space ≃ₜ Space) (r : ℝ) (inside : Bool) :
    Disjoint (side W r inside false) (side W r inside true) := by
  apply disjoint_left.mpr
  cases inside <;> simp only [side,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false]
  · exact fun _ l h => h (ball_subset_closedBall l)
  · exact fun _ h l => h (ball_subset_closedBall l)

theorem split_sides {A : Bool → Set Space} {inside : Bool} :
    SphereSeparated (A inside) (A (!inside)) ↔
      ∃ (W : Space ≃ₜ Space) (r : ℝ), 0<r ∧ ∀ e, A e⊆side W r inside e := by
  constructor
  · rintro ⟨W,r,rp,first,last⟩
    refine ⟨W,r,rp,?_⟩
    intro e
    cases inside <;> cases e <;> first | exact first | exact last
  · rintro ⟨W,r,rp,all⟩
    refine ⟨W,r,rp,?_,?_⟩ <;> cases inside <;> first | exact all true | exact all false

section
variable {S : Set Space} {B : Time × Time → Space} {A : Bool → CircleMap} {X : Bool → Time → Space}
variable (F : Frame S B A X)
include F

theorem Frame.choose_inset (V : Bool → Set Space) (op : ∀ e, IsOpen (V e))
    (old : ∀ e, range (A e) ⊆ V e) :
    ∃ d : Time, 0<d ∧ d.val<1/2 ∧ ∀ e, range (X e)∪B '' {p | wing e d p} ⊆ V e := by
  have per (e : Bool) : ∃ δ : ℝ, 0<δ ∧ ∀ z u : Time, z.val<δ → B (mirror e z,u)∈V e := by
    let D (p : Time × Time) := B (mirror e p.1,p.2)
    have c : Continuous D := F.band_emb.continuous.comp (((mirror_continuous e).comp continuous_fst).prodMk continuous_snd)
    have near : ({0}:Set Time) ×ˢ (univ:Set Time) ⊆ D ⁻¹' V e := by
      rintro ⟨z,u⟩ ⟨hz,_⟩
      have h : z=0 := hz
      change B (mirror e z,u)∈V e
      rw [h,mirror_zero]
      exact old e ((F.components e).ge (.inr (mem_range_self u)))
    obtain ⟨Z,_,oz,_,zero,width,safe⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
      ((op e).preimage c) near
    obtain ⟨δ,δp,ball⟩ := Metric.isOpen_iff.mp oz 0 (zero (mem_singleton _))
    refine ⟨δ,δp,fun z u hz => safe (show (z,u)∈Z ×ˢ _ from ⟨ball ?_,width (mem_univ u)⟩)⟩
    change |z.val-0|<δ
    simpa only [sub_zero,abs_of_nonneg z.property.1] using! hz
  choose δ positive near using per
  let v := min (1/4:ℝ) (min (δ false/2) (δ true/2))
  have pos : 0<v := lt_min (by norm_num) (lt_min (half_pos (positive false)) (half_pos (positive true)))
  have ub : v≤1/4 := min_le_left ..
  let d : Time := ⟨v,pos.le,by linarith⟩
  have bound (e : Bool) : v<δ e := by
    have m := min_le_right (1/4:ℝ) (min (δ false/2) (δ true/2))
    cases e
    · exact (m.trans (min_le_left ..)).trans_lt (half_lt_self (positive false))
    · exact (m.trans (min_le_right ..)).trans_lt (half_lt_self (positive true))
  refine ⟨d,pos,by change v<1/2; linarith,?_⟩
  intro e x hx
  rcases hx with h|⟨p,h,rfl⟩
  · exact old e ((F.components e).ge (.inl h))
  · have safe := near e (mirror e p.1) p.2 (lt_of_le_of_lt (show (mirror e p.1).val≤v from h) (bound e))
    simpa only [mirror_twice,Prod.mk.eta] using! safe
end
end BandTrim

namespace MarkedCrossingChart
open BandTrim
variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

theorem prescribed_inset_standard_sum :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ inside : Bool, IsUnknot (E.D.family s) →
      SphereSeparated (range (C.smoothingCircle s inside)) (range (C.smoothingCircle s (!inside))) →
      let B := C.box s ∘ chordBand (C.height s)
      ∃ (d : Time) (sm : d.val<1/2) (A' : Bool → CircleMap), 0<d ∧
        StandardBandSum (E.D.family s) (B ∘ core d sm) A' inside ∧
        ∀ e, range (A' e)=range (C.exteriorArc s e) ∪ B '' {p | rim e d p} := by
  filter_upwards [C.prescribed_band_frame,C.prescribed_inset_neighborhood] with s F collar
  intro inside unk split
  let B := C.box s ∘ chordBand (C.height s)
  obtain ⟨W,r,rp,old⟩ := (split_sides (A:=fun e => range (C.smoothingCircle s e))).1 split
  let V := side W r inside
  obtain ⟨d,hd,sm,wings⟩ := F.choose_inset V (side_open W r inside) old
  obtain ⟨A',emb,parts⟩ := F.inset_circles d hd
  have inSide (e : Bool) : range (A' e)⊆V e := by
    rw [parts]
    exact (union_subset_union_right _ (image_mono (Set.sep_subset _ _))).trans (wings e)
  obtain ⟨surg,inv,hits⟩ := F.inset_surgery d hd sm A' parts
  have farLt : far d<1 := by change 1-d.val<1; linarith [show 0<d.val from hd]
  obtain ⟨J,U,op,rect,rails,localLink⟩ := collar d (far d) hd (ordered sm) farLt
  refine ⟨d,sm,A',hd,⟨F.band_emb.comp (core_embedding d sm),emb,(side_disjoint W r inside).mono
    (inSide false) (inSide true),hits,surg,inv,split_sides.2 ⟨W,r,rp,inSide⟩,unk,J,U,op,rect,rails,?_⟩,parts⟩
  intro p hp
  rw [←surg]
  exact localLink p hp

end MarkedCrossingChart
end
end Trefoil.Tangle
