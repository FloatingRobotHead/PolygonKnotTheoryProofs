import TrexagonCompat
import Trefoil.CutMovie
import Mathlib.Topology.Order.Monotone

namespace Trefoil
open Set Filter Metric
open scoped Topology

theorem first_ordinary_loss {L R : ℝ} (LR : L<R) (f : ℝ → Set Space)
    {E : Set ℝ} (finite : E.Finite) (inside : E ⊆ Ioo L R)
    (move : ∀ b ∈ Icc L R, b ∉ E → ∀ᶠ s in 𝓝 b, AmbientIsotopic (f b) (f s))
    (yes : IsUnknot (f L)) (no : ¬IsUnknot (f R)) :
    ∃ b ∈ E, ∃ p q, L<p ∧ p<b ∧ b<q ∧ q<R ∧
      (∀ s ∈ Ioo p q, s∈E ↔ s=b) ∧
      (∀ s ∈ Ioo p b, IsUnknot (f s)) ∧ (∀ s ∈ Ioo b q, ¬IsUnknot (f s)) := by
  classical
  let N := {x ∈ Icc L R | x∉E ∧ ¬IsUnknot (f x)}
  have leftSafe : L∉E := fun h => lt_irrefl _ (inside h).1
  have rightSafe : R∉E := fun h => lt_irrefl _ (inside h).2
  have endN : R∈N := ⟨right_mem_Icc.mpr LR.le,rightSafe,no⟩
  have bounded : BddBelow N := ⟨L,fun _ hx => hx.1.1⟩
  let b := sInf N
  have nb : N.Nonempty := ⟨R,endN⟩
  have closureN : b∈closure N := csInf_mem_closure nb bounded
  have Lb : L≤b := le_csInf nb (fun _ hx => hx.1.1)
  have bR : b≤R := csInf_le bounded endN
  have lower {x} (h : x∈N) : b≤x := csInf_le bounded h
  have Llt : L<b := by
    refine lt_of_le_of_ne Lb ?_
    intro eq
    have near := move L (left_mem_Icc.mpr LR.le) leftSafe
    obtain ⟨x,hx,m⟩ := ((mem_closure_iff_frequently.mp (eq ▸ closureN : L∈closure N)).and_eventually near).exists
    exact hx.2.2 (m.symm.trans yes)
  have event : b∈E := by
    by_contra safe
    have iso := move b ⟨Lb,bR⟩ safe
    obtain ⟨x,hx,m⟩ := ((mem_closure_iff_frequently.mp closureN).and_eventually iso).exists
    have kn : ¬IsUnknot (f b) := fun h => hx.2.2 (m.symm.trans h)
    have nbh := iso.and ((finite.isClosed.isOpen_compl.mem_nhds safe : Eᶜ ∈ 𝓝 b) :
      ∀ᶠ s in 𝓝 b, s∉E)
    obtain ⟨d,hd,near⟩ := Metric.mem_nhds_iff.mp nbh
    obtain ⟨s,hs⟩ := nonempty_Ioo.mpr (max_lt Llt (show b-d<b by linarith))
    have small : s∈ball b d := by rw [Real.ball_eq_Ioo]; exact ⟨(le_max_right ..).trans_lt hs.1,by linarith [hs.2]⟩
    have M := near small
    exact (not_le_of_gt hs.2) (lower (show s∈N from ⟨⟨(le_max_left ..).trans hs.1.le,hs.2.le.trans bR⟩,M.2,fun y => kn (M.1.trans y)⟩))
  have bounds := inside event
  have far : b ∈ (E \ {b})ᶜ := by simp
  obtain ⟨d,dp,iso⟩ := Metric.mem_nhds_iff.mp ((finite.diff (t := {b})).isClosed.isOpen_compl.mem_nhds far)
  obtain ⟨p,pl,pb⟩ := nonempty_Ioo.mpr (max_lt bounds.1 (show b-d<b by linarith))
  obtain ⟨q,bq,qr⟩ := nonempty_Ioo.mpr (lt_min bounds.2 (show b<b+d by linarith))
  have lp := (le_max_left ..).trans_lt pl
  have qR := qr.trans_le (min_le_left ..)
  have only (s) (hs : s∈Ioo p q) : s∈E ↔ s=b := by
    refine ⟨fun h => by_contra (fun ne => ?_),fun eq => eq ▸ event⟩
    apply iso (show s ∈ ball b d by rw [Real.ball_eq_Ioo];exact
      ⟨((le_max_right ..).trans_lt pl).trans hs.1,hs.2.trans (qr.trans_le (min_le_right ..))⟩)
    exact ⟨h,ne⟩
  refine ⟨b,event,p,q,lp,pb,bq,qR,only,?_,?_⟩
  · intro s hs
    have reg := mt (only s ⟨hs.1,hs.2.trans bq⟩).mp hs.2.ne
    by_contra kn
    exact (not_le_of_gt hs.2) (lower (show s∈N from ⟨⟨(lp.trans hs.1).le,hs.2.le.trans bR⟩,reg,kn⟩))
  · obtain ⟨x,hx,xq⟩ := ((mem_closure_iff_frequently.mp closureN).and_eventually
      (show ∀ᶠ x in 𝓝 b, x<q from isOpen_Iio.mem_nhds bq)).exists
    have bx := lt_of_le_of_ne (lower hx) (fun e => hx.2.1 (e ▸ event))
    intro s hs k
    have m := family_motion_on_connected f isPreconnected_Ioo
      (fun u (hu : u∈Ioo b q) => move u ⟨Lb.trans hu.1.le,(hu.2.trans qR).le⟩
        (mt (only u ⟨pb.trans hu.1,hu.2⟩).mp hu.1.ne')) (show x∈Ioo b q from ⟨bx,xq⟩) hs
    exact hx.2.2 (m.trans k)

namespace ResolvedSweep
variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)

theorem punctured_motion (ha : a∈Ico 0 1) (Ra : R<a+1) {b} (eb : b∈D.events)
    (F : Slide.SourceFan K a b) :
    ∃ X : Space, (D.segments ∩ edge (K.curve a) (K.curve b) '' Icc 0 1) = {X} ∧
      ∀ W : Set Space, IsOpen W → X∈W → ∀ᶠ s in 𝓝 b,
        Slide.SourceFan.RelativeMotion (D.segments \ W) (D.withSegments (D.segments \ W) b) (D.withSegments (D.segments \ W) s) := by
  obtain ⟨i,hi,event⟩ := mem_iUnion₂.mp eb
  obtain ⟨hb,v,hv,w,hw,cross⟩ := event
  have ei : b∈secantEvents K a (D.cut i).1 (D.cut i).2 L R := ⟨hb,v,hv,w,hw,cross⟩
  let X := edge (K.curve a) (K.curve b) w
  have unique : D.segments ∩ edge (K.curve a) (K.curve b) '' Icc 0 1 = {X} := by
    apply Subset.antisymm
    · rintro _ ⟨h,⟨y,hy,rfl⟩⟩
      obtain ⟨j,hj,z,hz,yp,other⟩ := D.segment_intersection ha Ra hb hy h
      have ej : b∈secantEvents K a (D.cut j).1 (D.cut j).2 L R := ⟨hb,z,hz,y,yp,other⟩
      have eq : j=i := by_contra fun e => Set.disjoint_left.mp (D.separateTimes hj hi e) ej ei
      subst j
      have sub : (z-v) • (K.curve (D.cut i).2-K.curve (D.cut i).1) -
          (y-w) • (K.curve b-K.curve a) = 0 := by
        calc
          _ = (edge (K.curve (D.cut i).1) (K.curve (D.cut i).2) z -
               edge (K.curve (D.cut i).1) (K.curve (D.cut i).2) v) -
               (edge (K.curve a) (K.curve b) y-edge (K.curve a) (K.curve b) w) := by dsimp [edge]; module
          _ = 0 := by rw [other,cross,sub_self]
      let k : Fin 3 → ℝ := ![0,z-v,-(y-w)]
      have lin := Fintype.linearIndependent_iff.mp (D.transverse i hi b ei)
      have rel : ∑ n, k n • (![deriv K.curve b,K.curve (D.cut i).2-K.curve (D.cut i).1,K.curve b-K.curve a] : Fin 3 → Space) n=0 := by
        simp only [Fin.sum_univ_three,k,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,zero_smul,zero_add,neg_smul]
        change (z-v) • (K.curve (D.cut i).2-K.curve (D.cut i).1)+(-(y-w)) • (K.curve b-K.curve a)=0
        rw [neg_smul,←sub_eq_add_neg]; exact sub
      have e : -(y-w)=0 := lin k rel 2
      have : y=w := by linarith
      subst y; rfl
    · rintro _ rfl
      exact ⟨mem_iUnion₂.mpr ⟨i,hi,v,Ioo_subset_Icc_self hv,cross⟩,w,Ioo_subset_Icc_self hw,rfl⟩
  refine ⟨X,unique,fun W op here => D.motion_fixing_segments ha hb F _ (D.compact_segments.diff op) ?_⟩
  apply Set.disjoint_left.mpr
  rintro x ⟨seg,out⟩ onRet
  have mem : x∈({X}:Set Space) := unique ▸ (show x∈D.segments ∩ _ from ⟨seg,onRet⟩)
  exact out (mem_singleton_iff.mp mem ▸ here)

end ResolvedSweep

theorem knotted_has_ordinary_transition_at_exposed_anchor (K : AnalyticKnot) (knotted : ¬ IsUnknot (range K.curve))
    (skip : Set ℝ) (small : skip.Countable) :
    ∃ (a L R : ℝ) (D : ResolvedSweep K a L R) (b p q : ℝ),
      a∈Ico 0 1 ∧ a∉skip ∧ Exposed K a ∧ a<L ∧ L<p ∧ p<b ∧ b<q ∧ q<R ∧ R<a+1 ∧ b∈D.events ∧
      (∀ s ∈ Ioo p q, s∈D.events ↔ s=b) ∧
      (∀ s ∈ Ioo p b, IsUnknot (D.family s)) ∧ (∀ s ∈ Ioo b q, ¬IsUnknot (D.family s)) ∧
      ∃ X : Space, D.segments ∩ edge (K.curve a) (K.curve b) '' Icc 0 1 = {X} ∧
        ∀ W : Set Space, IsOpen W → X∈W → ∀ᶠ s in 𝓝 b,
          Slide.SourceFan.RelativeMotion (D.segments \ W) (D.withSegments (D.segments \ W) b) (D.withSegments (D.segments \ W) s) := by
  have np := nonplanar_of_knotted K knotted
  obtain ⟨bad,fin,jets⟩ := generic_tangent_jets K (nonplanar_has_ordinary_point K np)
  obtain ⟨a,ha,good,sup,start,t,R,h₁,h₂,h₃,Ra,hit,left,right⟩ :=
    knotted_has_physical_transition K knotted (skip ∪ bad) (small.union fin.countable)
  obtain ⟨L,hL,⟨D⟩⟩ := resolve_physical_event K np ha h₂ h₃ Ra hit
    (fun s hs => (left s hs).1) (fun s hs => (right s hs).1)
  have aL := h₁.trans hL.1
  have LR := hL.2.trans h₃
  have fan (b) (hb : b∈Icc L R) : Nonempty (Slide.SourceFan K a b) := by
    have turn : b∈Ioo a (a+1) := ⟨aL.trans_le hb.1,hb.2.trans_lt Ra⟩
    apply Slide.sourceFan_exists K ha turn sup
    by_cases h : endpointTangent K a b
    · exact jets a ha (fun m => good (Or.inr m)) b turn h
    · exact Slide.odd_jet_of_nontangent K (Cap.distinct_anchor K ha turn) h
  have inside : D.events ⊆ Ioo L R := by
    intro b e; obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp e; exact D.interiorTimes i hi h
  obtain ⟨b,ev,p,q,Lp,pb,bq,qR,only,yes,no⟩ := first_ordinary_loss LR D.family D.events_finite inside
    (fun b hb reg => D.regular_motion ha Ra hb (fan b hb).some reg)
    (D.left.symm.trans (left L ⟨hL.1.le,hL.2⟩).2)
    (fun h => (right R ⟨h₃,le_rfl⟩).2.1 (D.right.trans h))
  exact ⟨a,L,R,D,b,p,q,ha,fun m => good (Or.inl m),sup,aL,Lp,pb,bq,qR,Ra,ev,only,yes,no,
    D.punctured_motion ha Ra ev (fan b (Ioo_subset_Icc_self (inside ev))).some⟩

theorem knotted_has_ordinary_transition (K : AnalyticKnot) (knotted : ¬ IsUnknot (range K.curve)) :
    ∃ (a L R : ℝ) (D : ResolvedSweep K a L R) (b p q : ℝ),
      a∈Ico 0 1 ∧ a<L ∧ L<p ∧ p<b ∧ b<q ∧ q<R ∧ R<a+1 ∧ b∈D.events ∧
      (∀ s ∈ Ioo p q, s∈D.events ↔ s=b) ∧
      (∀ s ∈ Ioo p b, IsUnknot (D.family s)) ∧ (∀ s ∈ Ioo b q, ¬IsUnknot (D.family s)) ∧
      ∃ X : Space, D.segments ∩ edge (K.curve a) (K.curve b) '' Icc 0 1 = {X} ∧
        ∀ W : Set Space, IsOpen W → X∈W → ∀ᶠ s in 𝓝 b,
          Slide.SourceFan.RelativeMotion (D.segments \ W) (D.withSegments (D.segments \ W) b) (D.withSegments (D.segments \ W) s) := by
  obtain ⟨a,L,R,D,b,p,q,ha,_,_,h⟩ :=
    knotted_has_ordinary_transition_at_exposed_anchor K knotted ∅ Set.countable_empty
  exact ⟨a,L,R,D,b,p,q,ha,h⟩

end Trefoil
