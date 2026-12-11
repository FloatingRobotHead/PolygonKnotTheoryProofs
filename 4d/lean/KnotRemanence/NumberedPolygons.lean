module

public import KnotRemanence.AmbientMotionGluing
public import KnotRemanence.CrossingCoordinates
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

/-- Ambient equivalence of unparametrized spatial traces. -/
def TraceAmbientRelated (s t : Set Point3) : Prop :=
  ∃ H : AmbientIsotopy Point3, (H.homeomorph 1) '' s = t

theorem traceAmbientRelated_refl (s : Set Point3) : TraceAmbientRelated s s :=
  ⟨AmbientIsotopy.refl Point3,by simp [AmbientIsotopy.refl]⟩

theorem traceAmbientRelated_symm {s t : Set Point3} (h : TraceAmbientRelated s t) :
    TraceAmbientRelated t s := by
  obtain ⟨H,rfl⟩ := h
  refine ⟨H.symm,?_⟩
  change (H.homeomorph 1).symm '' ((H.homeomorph 1) '' s) = s
  rw [image_image]
  simp

theorem traceAmbientRelated_trans {s t u : Set Point3}
    (h : TraceAmbientRelated s t) (h' : TraceAmbientRelated t u) :
    TraceAmbientRelated s u := by
  obtain ⟨H,rfl⟩ := h
  obtain ⟨J,hJ⟩ := h'
  exact ⟨H.trans J,by rw [← hJ,image_image]; rfl⟩

theorem AmbientRelated.trace {X : Type*} {f g : X → Point3} (h : AmbientRelated f g) :
    TraceAmbientRelated (range f) (range g) := by
  obtain ⟨H,hH⟩ := h
  exact ⟨H,by rw [← range_comp]; exact congrArg range (funext hH)⟩

theorem CyclicPolygon.motionTraceAmbientRelated {I : Type*}
    [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    (P : CyclicPolygon I Point3) (p q : I → Point3)
    (h : AmbientRelated (P.withPoints p).realization (P.withPoints q).realization) :
    TraceAmbientRelated (P.withPoints p).trace (P.withPoints q).trace := by
  obtain ⟨H,hH⟩ := h
  refine ⟨H,?_⟩
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hp : y ∈ range (P.withPoints p).realization :=
      (P.withPoints p).realization_range.symm ▸ hy
    obtain ⟨x,rfl⟩ := hp
    have hq : H.homeomorph 1 ((P.withPoints p).realization x) ∈ range (P.withPoints q).realization :=
      ⟨x,(hH x).symm⟩
    exact (P.withPoints q).realization_range ▸ hq
  · intro hz
    have hq : z ∈ range (P.withPoints q).realization :=
      (P.withPoints q).realization_range.symm ▸ hz
    obtain ⟨x,rfl⟩ := hq
    have h := (P.withPoints p).realization_range ▸ mem_range_self
      (f := (P.withPoints p).realization) x
    exact ⟨_,h,hH x⟩

def numberedPolygon {n : ℕ} {E : Type*} (hn : 3 ≤ n) (p : Fin n → E) :
    CyclicPolygon (Fin n) E where
  point := p
  next := finRotate n
  connected i j := by
    letI : NeZero n := ⟨by omega⟩
    let k := j-i
    refine ⟨k.val,?_⟩
    have h := congrFun (finCycle_eq_finRotate_iterate (k := k)).symm i
    rw [h,finCycle_apply]
    dsimp only [k]
    abel
  at_least_three := by simpa using hn

theorem numberedPolygon_withPoints {n : ℕ} {E : Type*} (hn : 3 ≤ n)
    (p q : Fin n → E) : (numberedPolygon hn p).withPoints q = numberedPolygon hn q := rfl

theorem CyclicPolygon.eq_of_point_next_eq {I E : Type*} [Fintype I] {P Q : CyclicPolygon I E}
    (hp : P.point = Q.point) (hn : P.next = Q.next) : P = Q := by
  cases P
  cases Q
  dsimp at hp hn
  subst_vars
  rfl

/-- Reindex a polygon by an equivalence without changing its orientation or trace. -/
def CyclicPolygon.reindex {I J E : Type*} [Fintype I] [Fintype J]
    (P : CyclicPolygon I E) (e : J ≃ I) : CyclicPolygon J E where
  point := P.point ∘ e
  next := e.trans (P.next.trans e.symm)
  connected i j := by
    obtain ⟨k,hk⟩ := P.connected (e i) (e j)
    refine ⟨k,e.injective ?_⟩
    have h (k : ℕ) (i : J) : e (((e.trans (P.next.trans e.symm) : J ≃ J) : J → J)^[k] i) =
        ((P.next : I → I)^[k]) (e i) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
        rw [ih]
    exact (h k i).trans hk
  at_least_three := (Fintype.card_congr e).symm ▸ P.at_least_three

theorem CyclicPolygon.reindex_trace {I J E : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℝ E] (P : CyclicPolygon I E) (e : J ≃ I) :
    (P.reindex e).trace = P.trace := by
  ext z
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,by simpa [CyclicPolygon.reindex] using hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨e.symm i,by simpa [CyclicPolygon.reindex] using hi⟩

end
end KnotRemanence
