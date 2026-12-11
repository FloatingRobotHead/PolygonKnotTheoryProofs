import TrexagonCompat
import SmoothLocalCrossingBox
import MarkedChordEmbeddedMovie

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private end_strand_norm from MarkedChordEvent

structure MarkedCrossingChart.SmoothGeometry {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) : Prop where
  spatialSmooth : ∀ s, ContDiff ℝ 1 (C.box s) ∧ ContDiff ℝ 1 (C.box s).symm
  frontAffine : ∀ s x y v, ((C.box s).symm (edge x y v)).1=
    (1-v)*((C.box s).symm x).1+v*((C.box s).symm y).1
  globalAxis : ∀ (s z : ℝ), C.box s (z,0)=
    edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
      (C.v+C.shift s+C.radius*(1-2*z))
  widthAffine : ∀ (s z : ℝ) (y : ℂ) (u : ℝ), C.box s (z,u • y)=
    edge (C.box s (z,0)) (C.box s (z,y)) u
  linearNormal : ∃ linear : ℝ → ((ℝ × ℂ) ≃L[ℝ] Space),
    Continuous (fun p : ℝ × (ℝ × ℂ) => linear p.1 p.2) ∧
    Continuous (fun p : ℝ × Space => (linear p.1).symm p.2) ∧
    ∀ (s z : ℝ) (y : ℂ),
    C.box s (z,y)=C.box s (1/2,0)+
      linear s (z-1/2,meridianShear (2*C.height s*(1-2*z)) y)
  centralAffine : ∀ p q t, C.box E.b ((1-t) • p+t • q) =
    edge (C.box E.b p) (C.box E.b q) t
  centralDisjoint : Disjoint (C.box E.b '' cylinder)
    (K.curve '' E.D.retainedParams E.b ∪ spectatorEdges E.D C.i)
  centralRoom : C.box E.b '' cylinder ⊆ E.D.room C.i
  nearby : ∀ᶠ s in 𝓝 E.b,
    Disjoint (C.box s '' cylinder) (K.curve '' E.D.retainedParams s ∪ spectatorEdges E.D C.i) ∧
    (∀ z : Time, ∀ y : ℂ, ‖y‖≤1 →
      (C.box s (z.val,y)∈edge (K.curve E.a) (K.curve s) '' Icc 0 1 ↔
        y=crossingStrand (C.height s) z))

set_option maxHeartbeats 1600000 in

theorem marked_crossing_window_smooth_geometry {K : AnalyticKnot} (E : OneHole.CrossingWindow K)
    (F : Slide.SourceFan K E.a E.b) : ∃ C : MarkedCrossingChart E, C.SmoothGeometry := by
  classical
  let D := E.D
  obtain ⟨i,hi,event⟩ := mem_iUnion₂.mp E.event
  obtain ⟨hb,v,hv,w,hw,hit⟩ := event
  have ev : E.b∈secantEvents K E.a (D.cut i).1 (D.cut i).2 E.L E.R := ⟨hb,v,hv,w,hw,hit⟩
  let A := K.curve E.a
  let P := K.curve (D.cut i).1
  let Q := K.curve (D.cut i).2
  let X := edge P Q v
  let S := K.curve '' Icc E.a (D.cut i).1 ∪ K.curve '' Icc (D.cut i).2 E.R
  let W := D.room i ∩ Sᶜ
  have con : Continuous K.curve := (K.analytic.contDiff (n := 1)).continuous
  have ow : IsOpen W := (D.openRoom i).inter
    (((isCompact_Icc.image con).union (isCompact_Icc.image con)).isClosed.isOpen_compl)
  have Xin : X∈W := ⟨D.localEdge i hi ⟨v,Ioo_subset_Icc_self hv,rfl⟩,
    Set.disjoint_left.mp (D.clear i hi) ⟨v,hv,rfl⟩⟩
  obtain ⟨box,h,normal,z0,cf,ci,smooth,front,geom,model,central,⟨linear,linearForward,linearInverse,linearForm⟩,ρ,hρ,σ,g,sb,gb,axis,width,marks⟩ :=
    marked_local_chord_box_smooth_at_with_fixed_normal K hv hw hit (D.transverse i hi E.b ev) ow Xin
  have nA : A≠K.curve E.b := (Cap.distinct_anchor K E.anchor ⟨F.al.trans F.lb,F.br.trans F.ra⟩).symm
  have nP : P≠Q := by
    have e : Q-P≠0 := (D.transverse i hi E.b ev).ne_zero (1:Fin 3)
    exact fun eq => e (sub_eq_zero.mpr eq.symm)
  have other (x) (hx : x∈spectatorEdges D i) : x∉D.room i := by
    obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp hx
    obtain ⟨ji,jD⟩ := Finset.mem_erase.mp hj
    exact Set.disjoint_left.mp (D.apart jD hi ji) (D.localEdge j jD mem)
  have clear (s) (sR : s≤E.R) : Disjoint W (K.curve '' D.retainedParams s ∪ spectatorEdges D i) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨room,out⟩ (⟨y,hy,rfl⟩|m)
    · apply out
      rcases le_or_gt y (D.cut i).1 with lt|lt
      · exact Or.inl ⟨y,⟨hy.1.1,lt⟩,rfl⟩
      · exact Or.inr ⟨y,⟨le_of_not_gt (fun H => hy.2 i hi ⟨lt,H⟩),hy.1.2.trans sR⟩,rfl⟩
    · exact other x m room
  have nearR : ∀ᶠ s in 𝓝 E.b, s<E.R := eventually_lt_nhds (D.interiorTimes i hi ev).2
  have clearNear := nearR.mono (fun s hs => clear s hs.le)
  have flip {A B : Space} : edge A B '' Icc 0 1 ⊆ edge B A '' Icc 0 1 := by
    rintro _ ⟨t,ht,rfl⟩; exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by unfold edge; module⟩
  have trace : ∀ᶠ s in 𝓝 E.b, ∀ z : Time, ∀ y : ℂ, ‖y‖≤1 →
      (box s (z.val,y)∈D.family s ↔ y=0 ∨ y=crossingStrand (h s) z) := by
    filter_upwards [nearR,geom] with s sR loc
    intro z y hy
    let Y := box s (z.val,y)
    have room : Y∈W := loc.1 ⟨z.property,by simpa using! hy⟩
    have outside := Set.disjoint_left.mp (clear s sR.le) room
    have src : Y∉K.curve '' D.retainedParams s := fun m => outside (Or.inl m)
    have slots : Y∈D.segments ↔ Y∈cutEdge K (D.cut i) := by
      constructor
      · intro mem; obtain ⟨j,hj,jj⟩ := mem_iUnion₂.mp mem
        by_cases eq : j=i
        · simpa [eq] using! jj
        · exact (outside (Or.inr (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨eq,hj⟩,jj⟩))).elim
      · exact fun m => mem_iUnion₂.mpr ⟨i,hi,m⟩
    change ((Y∈K.curve '' D.retainedParams s ∨ Y∈edge (K.curve s) A '' Icc 0 1) ∨ Y∈D.segments) ↔ _
    rw [Subset.antisymm flip flip,slots]
    obtain ⟨first,second⟩ := loc.2 z y hy
    change Y∈cutEdge K (D.cut i) ↔ _ at first
    change Y∈edge A (K.curve s) '' Icc 0 1 ↔ _ at second
    tauto
  have free : Disjoint (box E.b '' cylinder)
      (K.curve '' D.retainedParams E.b ∪ spectatorEdges D i) := by
    apply (clear E.b (D.interiorTimes i hi ev).2.le).mono_left
    rintro _ ⟨x,hx,rfl⟩
    exact geom.self_of_nhds.1 hx
  have roomContain : box E.b '' cylinder ⊆ D.room i := by
    rintro _ ⟨x,hx,rfl⟩
    exact (geom.self_of_nhds.1 hx).1
  have nearby : ∀ᶠ s in 𝓝 E.b,
      Disjoint (box s '' cylinder) (K.curve '' D.retainedParams s ∪ spectatorEdges D i) ∧
      (∀ z : Time, ∀ y : ℂ, ‖y‖≤1 →
        (box s (z.val,y)∈edge (K.curve E.a) (K.curve s) '' Icc 0 1 ↔ y=crossingStrand (h s) z)) := by
    filter_upwards [geom,clearNear] with s loc disjoint
    refine ⟨disjoint.mono_left ?_,fun z y hy => (loc.2 z y hy).2⟩
    rintro _ ⟨x,hx,rfl⟩
    exact loc.1 hx
  refine ⟨⟨i,hi,v,w,hit,box,h,ρ,σ,g,hρ,⟨z0,sb,gb⟩,cf,ci,normal,?_,trace,model,marks,?_⟩,
    ⟨smooth,front,axis,width,⟨linear,linearForward,linearInverse,linearForm⟩,central,free,roomContain,nearby⟩⟩
  · filter_upwards [geom] with s loc
    intro z y hy
    exact (loc.1 ⟨z.property,by simpa using! hy⟩).1
  obtain ⟨Y,uniq,_⟩ := E.crossing
  have atX : X=Y := mem_singleton_iff.mp (uniq ▸ (show X∈D.segments ∩ edge A (K.curve E.b) '' Icc 0 1 from
    ⟨mem_iUnion₂.mpr ⟨i,hi,v,Ioo_subset_Icc_self hv,rfl⟩,w,Ioo_subset_Icc_self hw,hit.symm⟩))
  have only {x} (fixed : x∈D.segments) (moving : x∈edge A (K.curve E.b) '' Icc 0 1) : x=X :=
    (mem_singleton_iff.mp (uniq ▸ (show x∈D.segments ∩ edge A (K.curve E.b) '' Icc 0 1 from ⟨fixed,moving⟩))).trans atX.symm
  have ml := marks.self_of_nhds (1:Time)
  have mr := marks.self_of_nhds (0:Time)
  simp only [sb,gb,add_zero,div_one] at ml mr
  norm_num at ml mr
  have lo : v+ -ρ=v-ρ := by ring
  have low : w+ -ρ=w-ρ := by ring
  simp only [lo,low] at ml
  have sLow : v-ρ∈Ioo (0:ℝ) 1 := ⟨by linarith [ml.1.1],by linarith [ml.1.2]⟩
  have sHigh : v+ρ∈Ioo (0:ℝ) 1 := ⟨by linarith [mr.1.1],by linarith [mr.1.2]⟩
  have rLow : w-ρ∈Ioo (0:ℝ) 1 := ⟨by linarith [ml.2.1.1],by linarith [ml.2.1.2]⟩
  have rHigh : w+ρ∈Ioo (0:ℝ) 1 := ⟨by linarith [mr.2.1.1],by linarith [mr.2.1.2]⟩
  have ends (z : Time) (hz : z=0 ∨ z=1) : box E.b (z.val,crossingStrand (h E.b) z)∈W :=
    geom.self_of_nhds.1 ⟨z.property,by simpa using! end_strand_norm (h E.b) z hz⟩
  have lw : edge A (K.curve E.b) (w-ρ)∈W := ml.2.2.2 ▸ ends 1 (Or.inr rfl)
  have rw' : edge A (K.curve E.b) (w+ρ)∈W := mr.2.2.2 ▸ ends 0 (Or.inl rfl)
  have inSec {u} (hu : u∈Ioo (0:ℝ) 1) : edge P Q u∈W :=
    ⟨D.localEdge i hi ⟨u,Ioo_subset_Icc_self hu,rfl⟩,Set.disjoint_left.mp (D.clear i hi) ⟨u,hu,rfl⟩⟩
  have awaySec {u} (hu : u∈Icc (0:ℝ) 1) (uv : u≠v) : edge P Q u∉edge A (K.curve E.b) '' Icc 0 1 := by
    intro m; exact uv (chord_parameter_injective nP (only (mem_iUnion₂.mpr ⟨i,hi,u,hu,rfl⟩) m))
  have awayRet {u} (hu : u∈Icc (0:ℝ) 1) (uw : u≠w) : edge A (K.curve E.b) u∉edge P Q '' Icc 0 1 := by
    intro m; exact uw (chord_parameter_injective nA ((only (mem_iUnion₂.mpr ⟨i,hi,m⟩) ⟨u,hu,rfl⟩).trans hit))
  let T := spectatorEdges D i ∪ edge P Q '' (Icc 0 (v-ρ) ∪ Icc (v+ρ) 1)
  have compactT : IsCompact T := by
    apply IsCompact.union
    · apply (D.sites.erase i).finite_toSet.isCompact_biUnion
      intro j _; exact isCompact_Icc.image (by unfold edge; fun_prop)
    · exact (isCompact_Icc.union isCompact_Icc).image (by unfold edge; fun_prop)
  have missT : Disjoint T (edge A (K.curve E.b) '' Icc 0 1) := by
    apply Set.disjoint_left.mpr; rintro x (spect|⟨u,hu,rfl⟩) m
    · obtain ⟨j,hj,jj⟩ := mem_iUnion₂.mp spect
      have eq := only (mem_iUnion₂.mpr ⟨j,(Finset.mem_erase.mp hj).2,jj⟩) m
      exact other x spect (eq ▸ Xin.1)
    · rcases hu with l|r
      · exact awaySec ⟨l.1,l.2.trans sLow.2.le⟩ (by linarith [l.2]) m
      · exact awaySec ⟨sHigh.1.le.trans r.1,r.2⟩ (by linarith [r.1]) m
  let I (s : ℝ) := v+σ s-ρ
  let J (s : ℝ) := v+σ s+ρ
  let M (s : ℝ) := (w-ρ)/g s
  let N (s : ℝ) := (w+ρ)/g s
  have ig : g E.b≠0 := by rw [gb]; norm_num
  exact marked_exterior_from_fan A P Q con.continuousAt nA nP
    (fun s => K.curve '' D.retainedParams s) (spectatorEdges D i)
    sLow.1 (by linarith) sHigh.2 rLow.1 (by linarith) rHigh.2 I J M N
    ((continuousAt_const.add σ.continuous.continuousAt).sub continuousAt_const)
    ((continuousAt_const.add σ.continuous.continuousAt).add continuousAt_const)
    (continuousAt_const.div g.continuous.continuousAt ig) (continuousAt_const.div g.continuous.continuousAt ig)
    (by simp [I,sb]) (by simp [J,sb]) (by simp [M,gb]) (by simp [N,gb]) ow
    (inSec sLow) (inSec sHigh) lw rw' (awaySec (Ioo_subset_Icc_self sLow) (by linarith))
    (awaySec (Ioo_subset_Icc_self sHigh) (by linarith)) (awayRet (Ioo_subset_Icc_self rLow) (by linarith))
    (awayRet (Ioo_subset_Icc_self rHigh) (by linarith)) clearNear
    (D.marked_motion_fixing_segments E.anchor hb F T compactT missT)

theorem marked_crossing_chart_smooth_geometry {K : AnalyticKnot} (E : OneHole.Event K)
    (F : Slide.SourceFan K E.a E.b) : ∃ C : MarkedCrossingChart E.toCrossingWindow, C.SmoothGeometry :=
  marked_crossing_window_smooth_geometry E.toCrossingWindow F

theorem marked_crossing_chart_smooth {K : AnalyticKnot} (E : OneHole.Event K)
    (F : Slide.SourceFan K E.a E.b) :
    ∃ C : MarkedCrossingChart E.toCrossingWindow,
      ∀ s, ContDiff ℝ 1 (C.box s) ∧ ContDiff ℝ 1 (C.box s).symm := by
  obtain ⟨C,geometry⟩ := marked_crossing_chart_smooth_geometry E F
  exact ⟨C,geometry.spatialSmooth⟩

end
end Trefoil.Tangle
