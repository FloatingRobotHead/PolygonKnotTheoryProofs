import TrexagonCompat
import Trefoil.UnknotRailSphere
import Trefoil.B07ChordCaps
import TwoExteriorArcs
import RailIntervalCrossing

namespace Trefoil
open Set Metric Topology
open private equator equator_period equator_distance from Trefoil.UnknotRailSphere
noncomputable section

theorem IsUnknot.complementary_pair_cuts {S : Set Space} (unk : IsUnknot S)
    {p q : Space} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) :
    ∃ (W V : Space ≃ₜ Space) (r u : ℝ), 0 < r ∧ 0 < u ∧
      (∀ x ∈ S, ‖W x‖ = r ↔ x = p ∨ x = q) ∧
      (∀ x ∈ S, (‖V x‖ < u ↔ r < ‖W x‖) ∧ (‖V x‖ = u ↔ ‖W x‖ = r) ∧
        (u < ‖V x‖ ↔ ‖W x‖ < r)) ∧
      (∃ x ∈ S, ‖W x‖ < r) ∧ ∃ x ∈ S, r < ‖W x‖ := by
  obtain ⟨T,_,_,_,onto⟩ := unk
  let F := T 1
  change F '' S = roundCircle at onto
  have circle {x : Space} (hx : x ∈ S) := onto ▸ mem_image_of_mem F hx
  obtain ⟨a,ha⟩ := circle hp
  obtain ⟨b,hb⟩ := circle hq
  change equator a = F p at ha
  change equator b = F q at hb
  let m := (a+b)/2
  let o := equator m
  let v := equator (m+Real.pi)
  let W := F.trans (Homeomorph.subRight o)
  let V := F.trans (Homeomorph.subRight v)
  let r := ‖W p‖
  let u := ‖V p‖
  have sum (x) (hx : x ∈ S) : ‖W x‖^2 + ‖V x‖^2 = 4 := by
    obtain ⟨t,eq⟩ := circle hx
    change equator t = F x at eq
    change ‖F x - equator m‖^2 + ‖F x - equator (m+Real.pi)‖^2 = 4
    rw [←eq,equator_distance,equator_distance,show t-(m+Real.pi)=t-m-Real.pi by ring,Real.cos_sub_pi]
    ring
  have totals : r^2+u^2=4 := sum p hp
  have equalQ : ‖W q‖ = r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖F q-equator m‖^2=‖F p-equator m‖^2
    rw [←ha,←hb,equator_distance,equator_distance,show b-m=-(a-m) by dsimp [m]; ring,Real.cos_neg]
  have bothPositive (G : Space ≃ₜ Space) (eq : ‖G q‖=‖G p‖) : 0 < ‖G p‖ := by
    apply norm_pos_iff.mpr
    intro zero
    exact ne (G.injective (zero.trans (norm_eq_zero.mp (eq.trans (by simp [zero]))).symm))
  have rp := bothPositive W equalQ
  have uq : ‖V q‖ = u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [sum q hq,totals,congrArg (fun z : ℝ => z^2) equalQ]
  have up := bothPositive V uq
  have swap (x) (hx : x ∈ S) : (‖V x‖ < u ↔ r < ‖W x‖) ∧
      (‖V x‖ = u ↔ ‖W x‖ = r) ∧ (u < ‖V x‖ ↔ ‖W x‖ < r) := by
    rw [←sq_lt_sq₀ (norm_nonneg _) up.le,←sq_lt_sq₀ rp.le (norm_nonneg _),
      ←sq_eq_sq₀ (norm_nonneg _) up.le,←sq_eq_sq₀ (norm_nonneg _) rp.le,
      ←sq_lt_sq₀ up.le (norm_nonneg _),←sq_lt_sq₀ (norm_nonneg _) rp.le]
    have h := sum x hx
    constructor <;> [skip; constructor] <;> constructor <;> intro e <;> linarith only [h,totals,e]
  refine ⟨W,V,r,u,rp,up,?_,swap,?_,?_⟩
  · intro x hx
    constructor
    · intro hit
      obtain ⟨t,eq⟩ := circle hx
      change equator t = F x at eq
      have sq := congrArg (fun z : ℝ => z^2) hit
      change ‖F x-equator m‖^2=‖F p-equator m‖^2 at sq
      rw [←eq,←ha,equator_distance,equator_distance] at sq
      obtain ⟨k,h|h⟩ := Real.cos_eq_cos_iff.mp (show Real.cos (a-m)=Real.cos (t-m) by linarith)
      · exact Or.inl (F.injective (by rw [←eq,←ha,show t=a+k*(2*Real.pi) by linarith only [h],equator_period]))
      · exact Or.inr (F.injective (by rw [←eq,←hb,show t=b+k*(2*Real.pi) by dsimp [m] at h; linarith only [h],equator_period]))
    · rintro (rfl|rfl)
      exacts [rfl,equalQ]
  · obtain ⟨x,hx,fx⟩ := (show o ∈ F '' S by rw [onto]; exact ⟨m,rfl⟩)
    exact ⟨x,hx,by change ‖F x-o‖ < r; simpa [fx] using! (show (0:ℝ)<r from rp)⟩
  · obtain ⟨x,hx,fx⟩ := (show v ∈ F '' S by rw [onto]; exact ⟨m+Real.pi,rfl⟩)
    apply Exists.intro x
    refine ⟨hx,(swap x hx).1.mp ?_⟩
    change ‖F x-v‖ < u
    simpa [fx] using! (show (0:ℝ)<u from up)

end
end Trefoil

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
open PlanarBand.Direct (frame_sum_decomposition)
noncomputable section
local instance : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩

private theorem same_side_on_connected {X : Type*} [TopologicalSpace X] {D : Set X}
    (conn : IsPreconnected D) {g : X → ℝ} (cg : Continuous g) {r : ℝ}
    (off : ∀ z ∈ D, g z ≠ r) {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    g x < r ↔ g y < r := by
  have imp (a b : X) (ha : a ∈ D) (hb : b ∈ D) (lt : g a < r) : g b < r := by
    by_contra! bad
    obtain ⟨z,hz,eq⟩ := conn.intermediate_value ha hb cg.continuousOn ⟨lt.le,bad⟩
    exact off z hz eq
  exact ⟨imp _ _ hx hy,imp _ _ hy hx⟩

private theorem frame_exterior_signs {S : Set Space} {B : Time × Time → Space}
    {A : Bool → CircleMap} {X : Bool → Time → Space} (F : Frame S B A X)
    (c : Time) (c0 : (0:Time) < c) (c1 : c < 1) (g : Space → ℝ) (cg : Continuous g) (r : ℝ)
    (hits : ∀ x ∈ S, g x = r ↔ x = B (c,0) ∨ x = B (c,1))
    (low : ∃ x ∈ S, g x < r) (high : ∃ x ∈ S, r < g x) :
    ∃ e : Bool, (∀ x ∈ range (X e), g x < r) ∧ ∀ x ∈ range (X (!e)), r < g x := by
  let tip (e : Bool) := B (face e,0)
  have interior (e : Bool) : c ≠ face e := by cases e <;> first | exact c1.ne | exact c0.ne'
  have avoids (e) (x) (hx : x ∈ range (X e)) : g x ≠ r := by
    intro eq
    rcases (hits x (F.exterior e hx)).mp eq with h|h
    all_goals exact interior e ((F.incidence e _).mp (h ▸ hx)).1
  have onArc (e : Bool) {x : Space} (hx : x ∈ range (X e)) :
      g x < r ↔ g (tip e) < r :=
    same_side_on_connected (isPreconnected_range (F.arc_emb e).continuous) cg (avoids e) hx
      (⟨1,F.finish e⟩ : tip e ∈ range (X e))
  have classify (x) (xs : x ∈ S) (off : g x ≠ r) : ∃ e : Bool, g x < r ↔ g (tip e) < r := by
    rw [frame_sum_decomposition F] at xs
    rcases xs with ⟨⟨z,v⟩,rail,rfl⟩|onLeft|onRight
    · have railV : v = 0 ∨ v = 1 := rail
      let h (t : Time) := g (B (t,v))
      have ch : Continuous h := cg.comp (F.band_emb.continuous.comp (continuous_id.prodMk continuous_const))
      have single (t : Time) : h t = r ↔ t = c := by
        have k := hits (B (t,v)) ((F.trace (t,v)).mpr railV)
        change g (B (t,v)) = r ↔ t = c
        rw [k,F.band_emb.injective.eq_iff,F.band_emb.injective.eq_iff]
        rcases railV with rfl|rfl <;> simp
      have zc : z ≠ c := fun eq => off ((single z).mpr eq)
      have attach (e : Bool) : h (face e) < r ↔ g (tip e) < r :=
        onArc e ((F.incidence e (face e,v)).mpr ⟨rfl,railV⟩)
      rcases lt_or_gt_of_ne zc with l|h'
      · exact ⟨true,(same_side_on_connected (isPreconnected_Iio : IsPreconnected (Iio c)) ch
          (fun t ht eq => (show t < c from ht).ne ((single t).mp eq)) l c0).trans (attach true)⟩
      · exact ⟨false,(same_side_on_connected (isPreconnected_Ioi : IsPreconnected (Ioi c)) ch
          (fun t ht eq => (show c < t from ht).ne' ((single t).mp eq)) h' c1).trans (attach false)⟩
    · exact ⟨false,onArc false onLeft⟩
    · exact ⟨true,onArc true onRight⟩
  obtain ⟨a,ha,below⟩ := low
  obtain ⟨b,hb,above⟩ := high
  obtain ⟨i,hi⟩ := classify a ha below.ne
  obtain ⟨j,hj⟩ := classify b hb above.ne'
  have cold := hi.mp below
  have hot : ¬g (tip j) < r := fun h => lt_asymm above (hj.mpr h)
  have opp : j = !i := by
    have ne : j ≠ i := fun eq => hot (eq ▸ cold)
    cases j <;> cases i <;> simp_all
  refine ⟨i,fun _ hx => (onArc i hx).mpr cold,?_⟩
  intro x hx
  rw [←opp] at hx
  exact lt_of_le_of_ne (le_of_not_gt (fun h => hot ((onArc j hx).mp h))) (avoids j x hx).symm

private theorem bool_other {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem bool_remaining {a b c : Bool} (h : a ≠ b) (k : c ≠ b) : a = c :=
  (bool_other h).trans (bool_other k).symm

theorem signed_exterior_separator (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i) (rails : RailNeighborhood S J)
    (c : Time) (c0 : (0:Time) < c) (c1 : c < 1) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), 0 < r ∧
      (∀ e, S ∩ range (A e) ⊆ side W r i e) ∧
      ∀ x ∈ S, ‖W x‖ = r ↔ x = J (coord (c,0)) ∨ x = J (coord (c,1)) := by
  let B := J ∘ coord
  obtain ⟨U,_,sub,near⟩ := rails
  have trace (p : Time × Time) : B p ∈ S ↔ p.2=0 ∨ p.2=1 := by
    refine (near _ (sub p)).trans ?_
    change ((p.2.val:ℂ)=0 ∨ (p.2.val:ℂ)=1) ↔ _
    constructor
    · exact fun h => h.imp (fun e => Subtype.ext (Complex.ofReal_injective e)) (fun e => Subtype.ext (Complex.ofReal_injective e))
    · rintro (h|h) <;> rw [h] <;> simp
  obtain ⟨X,F⟩ := frame_from_surgery std.band_embedded std.circles_embedded std.circles_disjoint
    std.forward_surgery (fun e => (std.short_sides e _).mpr rfl) trace
  have extArc (e) {x : Space} (hx : x ∈ S ∩ range (A e)) : x ∈ range (X e) := by
    rcases (F.components e ▸ hx.2) with arc|⟨v,eq⟩
    · exact arc
    · change B (face e,v) = x at eq
      subst x
      exact (F.incidence e _).mpr ⟨rfl,(trace _).mp hx.1⟩
  have ne : B (c,0) ≠ B (c,1) := fun eq => zero_ne_one (congrArg Prod.snd (std.band_embedded.injective eq))
  obtain ⟨W,V,r,u,rp,up,hits,swap,low,high⟩ := std.unknot.complementary_pair_cuts
    ((trace (c,0)).mpr (.inl rfl)) ((trace (c,1)).mpr (.inr rfl)) ne
  obtain ⟨j,inner,outer⟩ := frame_exterior_signs F c c0 c1 (fun x => ‖W x‖) W.continuous.norm r hits low high
  by_cases ji : j = i
  · subst j
    refine ⟨W,r,rp,?_,hits⟩
    intro e x hx
    by_cases ei : e = i
    · subst e
      simpa [side] using! inner _ (extArc i hx)
    · have opp : e = !i := bool_other ei
      simpa [side,ei] using! outer _ (opp ▸ extArc e hx)
  · have opp : i = !j := bool_other (Ne.symm ji)
    refine ⟨V,u,up,?_,fun x hx => ((swap x hx).2.1).trans (hits x hx)⟩
    intro e x hx
    by_cases ei : e = i
    · subst e
      simpa [side] using! (swap x hx.1).1.mpr (outer _ (opp ▸ extArc i hx))
    · have ej : e = j := bool_remaining ei ji
      simpa [side,ei] using! (swap x hx.1).2.2.mpr (inner _ (ej ▸ extArc e hx))

end
end TrexagonTransfer
