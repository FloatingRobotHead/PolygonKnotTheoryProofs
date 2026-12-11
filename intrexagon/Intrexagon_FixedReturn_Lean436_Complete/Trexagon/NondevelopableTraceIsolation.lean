import TrexagonCompat
import NondevelopableBoxContainment
import GoodPlaneExtraction

namespace Trefoil.Nondevelopable
open Set Filter Metric OneHole.Extraction
open scoped Topology
noncomputable section

theorem source_injective_on_short_interval (K : AnalyticKnot) {a b : ℝ}
    (short : b<a+1) : InjOn K.curve (Icc a b) := by
  intro s hs u hu eq
  rcases lt_trichotomy s u with lt|same|gt
  · exact False.elim (curve_distinct_short K lt (by linarith [hs.1,hu.2]) eq.symm)
  · exact same
  · exact False.elim (curve_distinct_short K gt (by linarith [hu.1,hs.2]) eq)

theorem source_isolation_room (K : AnalyticKnot) {a b j : ℝ}
    (short : b<a+1) (inside : j∈Icc a b) {V : Set ℝ}
    (openV : IsOpen V) (near : j∈V) :
    ∃ W : Set Space, IsOpen W ∧ K.curve j∈W ∧
      ∀ s∈Icc a b, K.curve s∈W → s∈V := by
  let remote := K.curve '' (Icc a b ∩ Vᶜ)
  have compact : IsCompact remote :=
    (isCompact_Icc.inter_right openV.isClosed_compl).image
      (K.analytic.contDiff (n:=1)).continuous
  refine ⟨remoteᶜ,compact.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨s,hs,eq⟩
    have sj := source_injective_on_short_interval K short hs.1 inside eq
    exact hs.2 (sj ▸ near)
  · intro s hs room
    by_contra outside
    exact room ⟨s,⟨hs,outside⟩,rfl⟩

theorem finite_source_trace_rooms (K : AnalyticKnot) {a b : ℝ}
    (short : b<a+1) {ι : Type*} [Finite ι] (site : ι → ℝ)
    (injective : Function.Injective site) (inside : ∀ i, site i∈Icc a b)
    (V : ι → Set ℝ) (openV : ∀ i, IsOpen (V i)) (near : ∀ i, site i∈V i)
    (O : ι → Set Space) (openO : ∀ i, IsOpen (O i))
    (centerO : ∀ i, K.curve (site i)∈O i) :
    ∃ W : ι → Set Space,
      (∀ i, IsOpen (W i) ∧ K.curve (site i)∈W i ∧ W i⊆O i) ∧
      Pairwise (fun i j => Disjoint (W i) (W j)) ∧
      ∀ i s, s∈Icc a b → K.curve s∈W i → s∈V i := by
  classical
  choose R Ro Rm trace using fun i =>
    source_isolation_room K short (inside i) (openV i) (near i)
  obtain ⟨U,Uo,separate⟩ := (Set.finite_range (fun i => K.curve (site i))).t2_separation
  let W (i : ι) := U (K.curve (site i)) ∩ R i ∩ O i
  refine ⟨W,?_,?_,?_⟩
  · intro i
    exact ⟨((Uo _).2.inter (Ro i)).inter (openO i),
      ⟨⟨(Uo _).1,Rm i⟩,centerO i⟩,inter_subset_right⟩
  · intro i j ne
    have centers : K.curve (site i)≠K.curve (site j) := by
      intro eq
      exact ne (injective (source_injective_on_short_interval K short (inside i) (inside j) eq))
    exact (separate (mem_range_self i) (mem_range_self j) centers).mono
      (fun _ h => h.1.1) (fun _ h => h.1.1)
  · intro i s hs room
    exact trace i s hs room.1.2

theorem source_longitudinal_injective (x y : ℝ → ℝ) {j p l : ℝ}
    (cx : ContDiff ℝ 1 x) (cy : ContDiff ℝ 1 y)
    (xj : x j=p) (yj : y j=0) (dyj : deriv y j=l) (ln : l≠0) :
    ∃ R : ℝ, 0<R ∧
      InjOn (fun s => x s+((1-deriv x j)/l)*y s) (ball j R) := by
  obtain ⟨e,eval,js,_,_,_⟩ := source_longitudinal_section x y cx cy xj yj dyj ln
  obtain ⟨R,pos,sub⟩ := Metric.mem_nhds_iff.mp (e.open_source.mem_nhds js)
  refine ⟨R,pos,?_⟩
  intro s hs u hu eq
  apply e.injOn (sub hs) (sub hu)
  simpa only [eval] using! eq

theorem graph_exhausts_solid_trace {f : ℝ → Space} (box : (ℝ × ℂ) ≃ₜ Space)
    (source : C(Time,ℝ)) (screen : C(Time,ℂ)) (I V : Set ℝ)
    (mark : ∀ v, box (v.val,screen v)=f (source v))
    (source_inside : ∀ v, source v∈I ∧ source v∈V)
    (screen_inside : ∀ v, ‖screen v‖≤1)
    (isolate : ∀ s∈I,
      f s∈box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) → s∈V)
    (station_inj : InjOn (fun s => (box.symm (f s)).1) V) :
    (f '' I) ∩ (box '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1)) =
      range (fun v : Time => box (v.val,screen v)) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨⟨s,si,rfl⟩,w,hw,eq⟩
    let v : Time := ⟨w.1,hw.1⟩
    have sv : s=source v := by
      apply station_inj (isolate s si ⟨w,hw,eq⟩) (source_inside v).2
      change (box.symm (f s)).1=(box.symm (f (source v))).1
      rw [←eq,Homeomorph.symm_apply_apply,←mark v,Homeomorph.symm_apply_apply]
    exact ⟨v,(mark v).trans (congrArg f sv).symm⟩
  · rintro ⟨v,rfl⟩
    refine ⟨⟨source v,(source_inside v).1,(mark v).symm⟩,
      ⟨(v.val,screen v),⟨v.property,?_⟩,rfl⟩⟩
    simpa using! screen_inside v

end
end Trefoil.Nondevelopable
