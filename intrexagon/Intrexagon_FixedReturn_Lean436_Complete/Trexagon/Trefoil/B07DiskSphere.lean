import TrexagonCompat
import Trefoil.B07SpanConstruction
import PhysicalBandFlatten

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
noncomputable section

noncomputable def diskRectangle : Set Space := {x | x 2=0 ∧ x 1∈Icc (0:ℝ) 1 ∧ x 0∈Icc (-1:ℝ) 2}

structure MarkedDiskChart (S : Set Space) (B : Time × Time → Space) where
  chart : Space ≃ₜ Space
  knot : MapsTo chart S diskRectangle
  square : ∀ p, chart (B p)=flatBand p

private noncomputable def endRectangle (e : Bool) : Set Space :=
  {x | x∈diskRectangle ∧ (if e then x 0≤0 else 1≤x 0)}

private theorem closed_endRectangle (e : Bool) : IsClosed (endRectangle e) := by
  have c (i : Fin 3) : Continuous (fun x : Space => x i) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  have rect : IsClosed diskRectangle := (isClosed_eq (c 2) continuous_const).inter
    ((isClosed_Icc.preimage (c 1)).inter (isClosed_Icc.preimage (c 0)))
  cases e
  · exact rect.inter (isClosed_le continuous_const (c 0))
  · exact rect.inter (isClosed_le (c 0) continuous_const)

private theorem labelled_rectangle {S : Set Space} {B : Time × Time → Space}
    {A : Bool → CircleMap} {inside : Bool} (std : StandardBandSum S B A inside)
    (D : MarkedDiskChart S B) (e : Bool) :
    D.chart '' range (A e)⊆endRectangle e := by
  let F := D.chart
  have covers : F '' bandSmoothing B S⊆endRectangle true ∪ endRectangle false := by
    rintro _ ⟨x,⟨hx,off⟩|⟨p,hp,rfl⟩,rfl⟩
    · have rect := D.knot hx
      by_cases l : (F x) 0≤0
      · exact .inl ⟨rect,l⟩
      by_cases r : 1≤(F x) 0
      · exact .inr ⟨rect,r⟩
      let z : Time := ⟨(F x) 0,(not_le.mp l).le,(not_le.mp r).le⟩
      let u : Time := ⟨(F x) 1,rect.2.1⟩
      apply False.elim (off ⟨(z,u),F.injective ?_⟩)
      exact (D.square (z,u)).trans (by ext i; fin_cases i <;> first | rfl | exact rect.1.symm)
    · change D.chart (B p)∈_
      rw [D.square]
      have rect : flatBand p∈diskRectangle := ⟨rfl,p.2.property,by
        change -1≤p.1.val ∧ p.1.val≤2
        constructor <;> linarith [p.1.property.1,p.1.property.2]⟩
      rcases hp with h|h
      · exact .inl ⟨rect,le_of_eq (congrArg Subtype.val h)⟩
      · exact .inr ⟨rect,le_of_eq (congrArg Subtype.val h).symm⟩
  have comp (d : Bool) : F '' range (A d)⊆endRectangle true ∪ endRectangle false := by
    apply (image_mono (t:=bandSmoothing B S) ?_).trans covers
    rw [std.forward_surgery]
    cases d <;> first | exact subset_union_left | exact subset_union_right
  have separated : Disjoint (endRectangle true) (endRectangle false) := by
    apply disjoint_left.mpr
    rintro x ⟨_,l⟩ ⟨_,r⟩
    exact (not_le_of_gt (zero_lt_one : (0:ℝ)<1)) (le_trans r l)
  have connected := (isPreconnected_range (std.circles_embedded e).continuous).image F F.continuous.continuousOn
  have one := isPreconnected_iff_subset_of_disjoint_closed.mp connected _ _
    (closed_endRectangle true) (closed_endRectangle false) (comp e) (by rw [separated.inter_eq,inter_empty])
  let p : Time × Time := (MarkedCrossingChart.face e,0)
  have belongs : flatBand p∈F '' range (A e) :=
    ⟨B p,(std.short_sides e p).mpr rfl,D.square p⟩
  cases e
  · apply one.resolve_left
    intro l
    exact (not_le_of_gt (zero_lt_one : (0:ℝ)<1)) (l belongs).2
  · apply one.resolve_right
    intro r
    exact (not_le_of_gt (zero_lt_one : (0:ℝ)<1)) (r belongs).2

noncomputable def diskCenter (inside : Bool) : Space :=
  !₂[if inside then -(1/2:ℝ) else 3/2,1/2,(0:ℝ)]

private noncomputable def leftCut (u : Time) : ℝ := Real.sqrt (1-(u.val-1/2)^2)-1/2

private theorem cut_bounds (u : Time) : 0<leftCut u ∧ leftCut u<1 ∧
    (leftCut u+1/2)^2=1-(u.val-1/2)^2 := by
  have edge := mul_nonneg u.property.1 (sub_nonneg.mpr u.property.2)
  have rad : 0≤1-(u.val-1/2)^2 := by nlinarith
  have sqr := Real.sq_sqrt rad
  have root := Real.sqrt_nonneg (1-(u.val-1/2)^2)
  have large : 1/2<Real.sqrt (1-(u.val-1/2)^2) := by nlinarith
  have small : Real.sqrt (1-(u.val-1/2)^2)≤1 := by nlinarith [sq_nonneg (u.val-1/2)]
  unfold leftCut
  exact ⟨by linarith,by linarith,by simpa using! sqr⟩

noncomputable def diskCut (inside : Bool) (u : Time) : Time :=
  ⟨if inside then leftCut u else 1-leftCut u,by
    obtain ⟨lo,hi,_⟩ := cut_bounds u
    cases inside <;> simp only [Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith⟩

private theorem norm_square (v : Space) : ‖v‖^2=(v 0)^2+(v 1)^2+(v 2)^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),Fin.sum_univ_three]
  simp [Real.norm_eq_abs,sq_abs]

private theorem material_level (inside : Bool) (p : Time × Time) :
    flatBand p-diskCenter inside∈sphere 0 1 ↔ p.1=diskCut inside p.2 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq := norm_square (flatBand p-diskCenter inside)
  have bounds := cut_bounds p.2
  have nn := norm_nonneg (flatBand p-diskCenter inside)
  have z0 := p.1.property.1
  have z1 := p.1.property.2
  cases inside
  · change _ = ((p.1.val-3/2)^2+(p.2.val-1/2)^2+(0-0)^2) at hsq
    rw [Subtype.ext_iff]
    change _ ↔ p.1.val=1-leftCut p.2
    constructor
    · intro h
      have eq : (3/2-p.1.val)^2=(leftCut p.2+1/2)^2 := by nlinarith [bounds.2.2]
      have same := (sq_eq_sq₀ (show 0≤3/2-p.1.val by linarith) (by linarith [bounds.1])).mp eq
      linarith
    · intro h
      nlinarith [bounds.2.2]
  · change _ = ((p.1.val- -(1/2))^2+(p.2.val-1/2)^2+(0-0)^2) at hsq
    rw [Subtype.ext_iff]
    change _ ↔ p.1.val=leftCut p.2
    constructor
    · intro h
      have eq : (p.1.val+1/2)^2=(leftCut p.2+1/2)^2 := by nlinarith [bounds.2.2]
      have same := (sq_eq_sq₀ (show 0≤p.1.val+1/2 by linarith) (by linarith [bounds.1])).mp eq
      linarith
    · intro h
      nlinarith [bounds.2.2]

private theorem rectangle_side {x : Space} {e : Bool} (hx : x∈endRectangle e) (inside : Bool) :
    if e=inside then ‖x-diskCenter inside‖<1 else 1<‖x-diskCenter inside‖ := by
  obtain ⟨⟨flat,width,extent⟩,whereX⟩ := hx
  have h := norm_square (x-diskCenter inside)
  have hy := mul_nonneg width.1 (sub_nonneg.mpr width.2)
  have nn := norm_nonneg (x-diskCenter inside)
  cases inside <;> cases e
  all_goals simp only [Bool.false_eq_true,Bool.true_eq_false,if_false,if_true] at whereX ⊢
  · change _=(x 0-3/2)^2+(x 1-1/2)^2+(x 2-0)^2 at h
    nlinarith [mul_nonneg (sub_nonneg.mpr whereX) (sub_nonneg.mpr extent.2)]
  · change _=(x 0-3/2)^2+(x 1-1/2)^2+(x 2-0)^2 at h
    nlinarith [sq_nonneg (x 0),sq_nonneg (x 1-1/2)]
  · change _=(x 0- -(1/2))^2+(x 1-1/2)^2+(x 2-0)^2 at h
    nlinarith [sq_nonneg (x 0-1),sq_nonneg (x 1-1/2)]
  · change _=(x 0- -(1/2))^2+(x 1-1/2)^2+(x 2-0)^2 at h
    nlinarith [mul_nonneg (sub_nonneg.mpr extent.1) (sub_nonneg.mpr whereX)]

theorem span_from_disk_chart {S : Set Space} {B : Time × Time → Space}
    {A : Bool → CircleMap} {inside : Bool} (std : StandardBandSum S B A inside)
    (D : MarkedDiskChart S B) :
    let W := D.chart.trans (Homeomorph.subRight (diskCenter inside))
    (∀ e, range (A e)⊆side W 1 inside e) ∧
    ∃ P : Span B W 1, ∀ u, P.arc u=(diskCut inside u,u) := by
  let W := D.chart.trans (Homeomorph.subRight (diskCenter inside))
  have labels (e : Bool) : range (A e)⊆side W 1 inside e := by
    intro x hx
    have h := rectangle_side (labelled_rectangle std D e (mem_image_of_mem D.chart hx)) inside
    by_cases same : e=inside
    · rw [if_pos same] at h
      simpa only [side,if_pos same,mem_preimage,mem_ball_zero_iff] using! h
    · rw [if_neg same] at h
      simpa only [side,if_neg same,mem_preimage,mem_compl_iff,mem_closedBall_zero_iff,not_le] using! h
  have ccut : Continuous (diskCut inside) := by
    apply Continuous.subtype_mk
    cases inside <;> dsimp [diskCut,leftCut] <;> fun_prop
  let arc : C(Time,Time × Time) := ⟨fun u => (diskCut inside u,u),ccut.prodMk continuous_id⟩
  have embedding : IsEmbedding arc :=
    (arc.continuous.isClosedEmbedding (fun _ _ eq => congrArg Prod.snd eq)).isEmbedding
  refine ⟨labels,⟨arc,embedding,rfl,rfl,?_,?_⟩,fun _ => rfl⟩
  · intro u u0 u1
    exact ⟨lt_of_le_of_ne u.property.1 (fun h => u0 (Subtype.ext h.symm)),
      lt_of_le_of_ne u.property.2 (fun h => u1 (Subtype.ext h))⟩
  · intro p
    change D.chart (B p)-diskCenter inside∈sphere 0 1 ↔ p∈range arc
    rw [D.square,material_level]
    exact ⟨fun h => ⟨p.2,Prod.ext h.symm rfl⟩,
      fun ⟨u,eq⟩ => by rcases p with ⟨z,v⟩; cases eq; rfl⟩

theorem b07_of_marked_disk_charts
    (disks : ∀ (J : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (A : Bool → CircleMap) (inside : Bool),
      StandardBandSum S (J ∘ coord) A inside → RailNeighborhood S J →
      Nonempty (MarkedDiskChart S (J ∘ coord))) : B07SpanSupply := by
  intro J S A inside std near
  obtain ⟨D⟩ := disks J S A inside std near
  obtain ⟨sides,P,_⟩ := span_from_disk_chart std D
  exact ⟨_,1,sides,⟨P⟩⟩

end
end TrexagonTransfer
