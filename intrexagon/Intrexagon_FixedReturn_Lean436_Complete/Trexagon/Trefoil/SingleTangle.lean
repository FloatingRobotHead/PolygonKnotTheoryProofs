import TrexagonCompat
import Trefoil.LocalCrossingBox

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

private theorem reverse_edge (A B : Space) :
    edge B A '' Icc 0 1 = edge A B '' Icc 0 1 := by
  have flip (P Q : Space) : edge P Q '' Icc 0 1 ⊆ edge Q P '' Icc 0 1 := by
    rintro _ ⟨x,h,rfl⟩
    refine ⟨1-x,⟨by linarith [h.2],by linarith [h.1]⟩,?_⟩
    dsimp [edge]; module
  exact Subset.antisymm (flip B A) (flip A B)

def OrdinaryCutTangle (K : AnalyticKnot) (a l r b R : ℝ) : Prop :=
  ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
    height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
    Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
    (∀ᶠ s in 𝓝 b,
      Disjoint (box s '' cylinder) (K.curve '' Icc a l ∪ K.curve '' Icc r R) ∧
      ∀ z : Time, ∀ y : ℂ, ‖y‖ ≤ 1 →
        (box s (z.val,y) ∈ cutShortcut K a l r s ↔ y=0 ∨ y=crossingStrand (height s) z)) ∧
    (∀ᶠ s in 𝓝[≠] b, Relative 0 (crossingStrand (height s)) 0 (halfTurn (decide (b<s))) {0,1})

theorem ordinary_cut_tangle_of_cross (K : AnalyticKnot) {a l r b R w : ℝ}
    (bR : b < R) (hw : w ∈ Ioo (0:ℝ) 1)
    (H : edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w)
    (indep : LinearIndependent ℝ ![deriv K.curve b, K.curve r-K.curve l, K.curve b-K.curve a])
    (clear : Disjoint (edge (K.curve l) (K.curve r) '' Ioo 0 1)
      (K.curve '' Icc a l ∪ K.curve '' Icc r R)) : OrdinaryCutTangle K a l r b R := by
  let S := K.curve '' Icc a l ∪ K.curve '' Icc r R
  have con : Continuous K.curve := (K.analytic.contDiff (n := 1)).continuous
  have compact : IsCompact S := (isCompact_Icc.image con).union (isCompact_Icc.image con)
  obtain ⟨box,h,zero,cf,ci,localBox,model⟩ := local_chord_box K hw H indep compact.isClosed.isOpen_compl
    (show edge (K.curve l) (K.curve r) (1/2) ∈ Sᶜ from
      Set.disjoint_left.mp clear ⟨1/2,by constructor <;> norm_num,rfl⟩)
  refine ⟨box,h,zero,cf,ci,?_,model⟩
  filter_upwards [localBox,isOpen_Iio.mem_nhds bR] with s loc sR
  have off : Disjoint (box s '' cylinder) S := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v,hv,rfl⟩; exact loc.1 hv
  refine ⟨off,?_⟩
  intro z y hy
  have outside : box s (z.val,y) ∉ S :=
    loc.1 (show (z.val,y) ∈ cylinder from ⟨z.property,by simpa using! hy⟩)
  have missing : box s (z.val,y) ∉ K.curve '' Icc a l ∪ K.curve '' Icc r s :=
    fun x => outside ((union_subset_union (Subset.rfl) (image_mono (Icc_subset_Icc_right sR.le))) x)
  rw [cutShortcut,reverse_edge]
  obtain ⟨eqL,eqR⟩ := loc.2 z y hy
  simp only [mem_union] at missing ⊢
  tauto

theorem transverse_tangle_with_other_hits (K : AnalyticKnot) {a u p t q z δ : ℝ}
    (hδ : 0 < δ) (ha : a ∈ Ico 0 1) (au : a < u) (up : u < p) (pt : p < t)
    (tq : t < q) (qturn : q < a+1) (hz : z ∈ Ioo (0:ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (transverse : transverseHit K a t u)
    (left : ¬contact K a p) (right : ¬contact K a q) :
    ∃ l r b : ℝ, a < l ∧ l < u ∧ u < r ∧ r < p ∧ b ∈ Ioo p q ∧
      l ∈ ball u δ ∧ r ∈ ball u δ ∧
      AmbientIsotopic (shortcut K a p) (cutShortcut K a l r p) ∧
      AmbientIsotopic (shortcut K a q) (cutShortcut K a l r q) ∧
      OrdinaryCutTangle K a l r b q := by
  obtain ⟨l,r,b,w,al,lu,ur,rp,pb,bq,hw,H,indep,L,R,hl,hr,clear⟩ :=
    transverse_cut_bracket_near K hδ ha au up pt tq qturn hz hit transverse left right
  exact ⟨l,r,b,al,lu,ur,rp,⟨pb,bq⟩,hl,hr,L,R,ordinary_cut_tangle_of_cross K bq hw H indep clear⟩

theorem single_transverse_tangle (K : AnalyticKnot) {a u p t q z : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (ut : u < t) (pt : p < t) (tq : t < q)
    (qturn : q < a+1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (single : ∀ x ∈ Ioo a t, ∀ v ∈ Ioo (0:ℝ) 1,
      K.curve x = edge (K.curve a) (K.curve t) v → x = u)
    (transverse : transverseHit K a t u)
    (left : ∀ s ∈ Ico p t, ¬contact K a s ∧ IsUnknot (shortcut K a s))
    (right : ∀ s ∈ Ioc t q, ¬contact K a s ∧ ¬IsUnknot (shortcut K a s)) :
    ∃ l r L b R : ℝ, a < l ∧ l < u ∧ u < r ∧ r < L ∧
      p < L ∧ L < t ∧ t < R ∧ R < q ∧ b ∈ Ioo L R ∧
      (∀ s ∈ Icc L R, cutContact K a l r s ↔ s = b) ∧
      IsUnknot (cutShortcut K a l r L) ∧ ¬IsUnknot (cutShortcut K a l r R) ∧
      OrdinaryCutTangle K a l r b R := by
  obtain ⟨l,r,L,R,b,w,al,lu,ur,rL,pL,Lt,tR,Rq,hb,hw,H,indep,clear,only,yes,no⟩ :=
    unique_transverse_cut_loss K ha au ut pt tq qturn hz hit single transverse left right
  refine ⟨l,r,L,b,R,al,lu,ur,rL,pL,Lt,tR,Rq,hb,only,yes,no,?_⟩
  exact ordinary_cut_tangle_of_cross K hb.2 hw H indep clear

end Trefoil.Tangle
