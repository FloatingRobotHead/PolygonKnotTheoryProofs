import TrexagonCompat
import PhysicalWallTransition
import ClosedArcClearance

namespace Trefoil.PhysicalWall
open Set Filter Metric OneHole
open scoped Topology
open private sampleClosedArc sample_cont sample_range from ClosedArcClearance

noncomputable def privateArc (K : AnalyticKnot) (t : ℝ) (p : ℝ × ℝ) :=
  (fun x : Space => x - K.curve t) '' closedArc K p.1 p.2

private theorem privateArc_near (K : AnalyticKnot) (t : ℝ) (p : ℝ × ℝ) (hp : p.1<p.2)
    {S : Set Space} (hS : privateArc K t p ⊆ S) {eps : ℝ} (ep : 0<eps) :
    ∀ᶠ q in 𝓝 p, privateArc K t q ⊆ cthickening eps S := by
  let bad (i : Bool) : Set ((ℝ × ℝ) × Time) :=
    {v | sampleClosedArc K v.1 i v.2 - K.curve t ∉ thickening eps S}
  have closed (i : Bool) : IsClosed (bad i) :=
    isOpen_thickening.isClosed_compl.preimage ((sample_cont K i).sub continuous_const)
  have atp (i : Bool) : p ∈ (Prod.fst '' bad i)ᶜ := by
    rintro ⟨⟨q,v⟩,h,rfl⟩
    apply h
    apply self_subset_thickening ep S
    apply hS
    refine ⟨_,?_,rfl⟩
    rw [sample_range K _ _ hp]; exact ⟨i,v,rfl⟩
  have stable (i : Bool) := ((isClosedMap_fst_of_compactSpace _ (closed i)).isOpen_compl).mem_nhds (atp i)
  have all := Filter.eventually_all.mpr stable
  have ord : IsOpen {q : ℝ × ℝ | q.1 < q.2} := isOpen_lt continuous_fst continuous_snd
  filter_upwards [all,ord.mem_nhds hp] with q h orq
  rintro _ ⟨x,hx,rfl⟩
  rw [sample_range K _ _ orq] at hx
  obtain ⟨i,v,rfl⟩ := hx
  apply thickening_subset_cthickening
  by_contra out
  exact h i ⟨(q,v),out,rfl⟩

private theorem left_samples (K : AnalyticKnot) {a t u p : ℝ} (at' : a<t)
    (hu : u∈Ioo (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1)
    (hit : source K a t u=p • axis K a t) :
    privateArc K t ((1-u)*t+u*a,t) ⊆ leftLoop (source K a t) (axis K a t) u p := by
  let s := (1-u)*t+u*a
  have st : s<t := by dsimp [s]; nlinarith [mul_pos hu.1 (sub_pos.mpr at')]
  rintro _ ⟨x,hx,rfl⟩
  rw [sample_range K _ _ st] at hx
  obtain ⟨i,v,rfl⟩ := hx
  have hv := v.property
  cases i
  · apply Or.inl
    refine ⟨(1-(v:ℝ))*u,⟨mul_nonneg (sub_nonneg.mpr hv.2) hu.1.le,?_⟩,?_⟩
    · nlinarith [mul_nonneg hv.1 hu.1.le]
    · dsimp only [sampleClosedArc,source,s]; congr 2 <;> ring
  · apply Or.inr
    refine ⟨(v:ℝ)*p,⟨mul_nonneg hv.1 hp.1,?_⟩,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) hp.1]
    · change ((v:ℝ)*p) • axis K a t=edge (K.curve t) (K.curve s) v-K.curve t
      rw [mul_smul,←hit]
      change _ • (K.curve s-K.curve t)=_
      unfold edge; module

private theorem right_samples (K : AnalyticKnot) {a t u p : ℝ} (at' : a<t)
    (hu : u∈Ioo (0:ℝ) 1) (hp : p∈Icc (0:ℝ) 1)
    (hit : source K a t u=p • axis K a t) :
    privateArc K t (a,(1-u)*t+u*a) ⊆ rightLoop (source K a t) (axis K a t) u p := by
  let s := (1-u)*t+u*a
  have as' : a<s := by dsimp [s]; nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr at')]
  rintro _ ⟨x,hx,rfl⟩
  rw [sample_range K _ _ as'] at hx
  obtain ⟨i,v,rfl⟩ := hx
  have hv := v.property
  cases i
  · apply Or.inl
    refine ⟨1-v+v*u,⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hu.2.le)]
    · nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hu.2.le)]
    · dsimp only [sampleClosedArc,source,s]; congr 2 <;> ring
  · apply Or.inr
    refine ⟨(1-(v:ℝ))*p+v,⟨?_,?_⟩,?_⟩
    · nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hp.2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hp.2)]
    · change ((1-(v:ℝ))*p+v) • axis K a t=edge (K.curve s) (K.curve a) v-K.curve t
      rw [add_smul,mul_smul,←hit]
      change _ • (K.curve s-K.curve t)+_ • (K.curve a-K.curve t)=_
      unfold edge; module

theorem nearby_private_wall (K : AnalyticKnot) {a t u p : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (ex : Exposed K a)
    (aligned : Aligned (source K a t) (axis K a t)) (hu : u∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hit : source K a t u=p • axis K a t) :
    let s := (1-u)*t+u*a
    ∃ eps>0, ∀ᶠ z : (ℝ×ℝ)×(ℝ×ℝ) in 𝓝 ((s,t),(a,s)),
      Disjoint (sweep (K.curve z.1.2-K.curve t) (privateArc K t z.1))
               (cthickening eps (sites K a t (Ioc p 1))) ∧
      Disjoint (sweep (K.curve z.1.2-K.curve t) (cthickening eps (sites K a t (Ico 0 p))))
               (privateArc K t z.2) := by
  dsimp only
  let s := (1-u)*t+u*a
  have st : s<t := by dsimp [s]; nlinarith [mul_pos hu.1 (sub_pos.mpr ht.1)]
  have as' : a<s := by dsimp [s]; nlinarith [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr ht.1)]
  obtain ⟨eps,ep,wall⟩ := protected_spectators K ha ht ex aligned (Ioo_subset_Icc_self hu)
    (Ioo_subset_Icc_self hp) hit
  have left := privateArc_near K t (s,t) st (left_samples K ht.1 hu (Ioo_subset_Icc_self hp) hit) ep
  have right := privateArc_near K t (a,s) as' (right_samples K ht.1 hu (Ioo_subset_Icc_self hp) hit) ep
  have ck := (K.analytic.contDiff (n:=1)).continuous
  have hc : Continuous (fun z : (ℝ×ℝ)×(ℝ×ℝ) => ‖K.curve z.1.2-K.curve t‖) :=
    ((ck.comp continuous_fst.snd).sub continuous_const).norm
  have small : ‖K.curve t-K.curve t‖<eps := by simpa using! ep
  refine ⟨eps,ep,?_⟩
  filter_upwards [continuousAt_fst.eventually left,continuousAt_snd.eventually right,
    hc.continuousAt.eventually_lt continuousAt_const small] with z hl hr hz
  obtain ⟨one,two⟩ := wall (K.curve z.1.2-K.curve t) hz.le
  refine ⟨one.mono_left ?_,two.mono_right hr⟩
  rintro _ ⟨k,hk,v,hv,rfl⟩; exact ⟨k,hk,v,hl hv,rfl⟩

end Trefoil.PhysicalWall
