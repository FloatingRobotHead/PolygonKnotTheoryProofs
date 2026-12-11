import TrexagonCompat
import TransferGeometry
import PlaneAtMarks

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

structure PrivateCut (K : AnalyticKnot) (a l r b : ℝ) (G : GoodCut K) : Prop where
  order : a<l ∧ l<r ∧ r<b ∧ b<a+1
  hits : G.normal (K.curve a)=G.level ∧ G.normal (K.curve l)=G.level ∧
    G.normal (K.curve r)=G.level ∧ G.normal (K.curve b)=G.level
  crosses : ∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1,
    edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w
  transverse : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a]
  firstSimple : simpleClosure K a l
  secondSimple : simpleClosure K r b
  disjointLoops : Disjoint (closedArc K a l) (closedArc K r b)

theorem PrivateCut.nonsplitQuad {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (C : PrivateCut K a l r b G) (h : ¬SphereSeparated (closedArc K a l) (closedArc K r b)) :
    NonsplitQuad K a l r b :=
  ⟨C.order.1,C.order.2.1,C.order.2.2.1,C.order.2.2.2,C.crosses,
    ⟨b,by simp,C.transverse⟩,C.firstSimple,C.secondSimple,C.disjointLoops,h⟩

theorem private_cuts_accumulate {K : AnalyticKnot} (np : ¬LiesInPlane K) {a l r b v w : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1)
    (cross : edge (K.curve l) (K.curve r) v=edge (K.curve a) (K.curve b) w)
    (T : LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ᶠ p : Marks in 𝓝 ((a,l),(r,b)), ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G := by
  let t : PlaneMarks := ![a,l,r,b]
  let p₀ : Marks := ((a,l),(r,b))
  have planes : ∃ᶠ p : Marks in 𝓝 p₀, ∃ G : GoodCut K,
      G.normal (K.curve p.1.1)=G.level ∧ G.normal (K.curve p.1.2)=G.level ∧
      G.normal (K.curve p.2.1)=G.level ∧ G.normal (K.curve p.2.2)=G.level := by
    rw [Filter.Frequently, Metric.eventually_nhds_iff]
    rintro ⟨δ,hd,avoid⟩
    obtain ⟨G,s,_,h⟩ := good_plane_near_marks np t 3 hv hw cross T hd
    have near (i : Fin 4) : dist (s i) (t i)<δ := by rw [Real.dist_eq]; exact (h i).1
    apply avoid (y:=((s 0,s 1),(s 2,s 3)))
    · change max (max (dist (s 0) (t 0)) (dist (s 1) (t 1)))
          (max (dist (s 2) (t 2)) (dist (s 3) (t 3)))<δ
      exact max_lt (max_lt (near 0) (near 1)) (max_lt (near 2) (near 3))
    · exact ⟨G,(h 0).2,(h 1).2,(h 2).2,(h 3).2⟩
  let axes (p : Marks) : Fin 3 → Space :=
    ![deriv K.curve p.2.2,K.curve p.2.1-K.curve p.1.2,K.curve p.2.2-K.curve p.1.1]
  have c := (K.analytic.contDiff (n:=1)).continuous
  have derivC : Continuous (deriv K.curve) := (K.analytic.contDiff (n:=1)).continuous_deriv (by norm_num)
  have axc : Continuous axes := continuous_pi (fun j => by
    fin_cases j
    · exact derivC.comp continuous_snd.snd
    · exact (c.comp continuous_snd.fst).sub (c.comp continuous_fst.snd)
    · exact (c.comp continuous_snd.snd).sub (c.comp continuous_fst.fst))
  have init : LinearIndependent ℝ (axes p₀) := T
  have o₁ : ∀ᶠ p : Marks in 𝓝 p₀, p.1.1<p.1.2 := (isOpen_lt continuous_fst.fst continuous_fst.snd).mem_nhds al
  have o₂ : ∀ᶠ p : Marks in 𝓝 p₀, p.1.2<p.2.1 := (isOpen_lt continuous_fst.snd continuous_snd.fst).mem_nhds lr
  have o₃ : ∀ᶠ p : Marks in 𝓝 p₀, p.2.1<p.2.2 := (isOpen_lt continuous_snd.fst continuous_snd.snd).mem_nhds rb
  have o₄ : ∀ᶠ p : Marks in 𝓝 p₀, p.2.2<p.1.1+1 := (isOpen_lt continuous_snd.snd (continuous_fst.fst.add continuous_const)).mem_nhds short
  have trNear : ∀ᶠ p : Marks in 𝓝 p₀, LinearIndependent ℝ (axes p) :=
    (axc.continuousAt (x:=p₀)) init.eventually
  have around := (crossed_good_hits_near_of_transverse hv hw cross T).and
    (trNear.and (o₁.and (o₂.and (o₃.and o₄))))
  apply (planes.and_eventually around).mono
  rintro p ⟨⟨G,ga,gl,gr,gb⟩,hits,tr,a₁,a₂,a₃,a₄⟩
  obtain ⟨v',hv',w',hw',cross'⟩ := hits G ga gl gr gb
  exact ⟨G,⟨a₁,a₂,a₃,a₄⟩,⟨ga,gl,gr,gb⟩,⟨v',hv',w',hw',cross'⟩,tr,
    simple_of_good_hits G a₁ (by linarith) ga gl,simple_of_good_hits G a₃ (by linarith) gr gb,
    private_loops_disjoint G a₁ a₂ a₃ a₄ ga gl gr gb hv' hw' cross' tr⟩

theorem event_private_cuts {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve)) (E : Event K) :
    ∃ i∈E.D.sites, E.b∈secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)),
        ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G := by
  obtain ⟨i,hi,event⟩ := mem_iUnion₂.mp E.event
  obtain ⟨al,li,ir,rL⟩ := E.D.order i hi
  obtain ⟨_,Lp,pb,bq,qR,Ra⟩ := E.times
  have data := event
  obtain ⟨_,v,hv,w,hw,cross⟩ := data
  exact ⟨i,hi,event,private_cuts_accumulate (nonplanar_of_knotted K knotted)
    al (li.trans ir) (rL.trans (Lp.trans pb)) ((bq.trans qR).trans Ra) hv hw cross
    (E.D.transverse i hi E.b event)⟩

theorem knotted_exposed_event_with_private_cuts {K : AnalyticKnot}
    (knotted : ¬IsUnknot (range K.curve)) (skip : Set ℝ) (small : skip.Countable) :
    ∃ E : Event K, E.a ∉ skip ∧ Exposed K E.a ∧ ∃ i∈E.D.sites,
      E.b∈secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R ∧
      ∃ᶠ p : Marks in 𝓝 ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b)),
        ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G := by
  obtain ⟨a,L,R,D,b,p,q,ha,avoid,support,aL,Lp,pb,bq,qR,Ra,ev,iso,yes,no,X⟩ :=
    knotted_has_ordinary_transition_at_exposed_anchor K knotted skip small
  let E : Event K := ⟨a,L,R,b,p,q,D,ha,⟨aL,Lp,pb,bq,qR,Ra⟩,ev,iso,yes,no,X⟩
  exact ⟨E,avoid,support,event_private_cuts knotted E⟩

end
end Trefoil.OneHole.Extraction
