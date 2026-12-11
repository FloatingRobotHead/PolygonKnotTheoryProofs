import TrexagonCompat
import NondevelopableClearance
import RulingWallFrame
import PhysicalEventApproximation
import ClosedArcClearance
import Mathlib.Data.Finset.Sort

namespace Trefoil.Nondevelopable
open Set Metric Filter OneHole OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
open private sampleClosedArc sample_cont sample_range from ClosedArcClearance
noncomputable section

structure WallData (K : AnalyticKnot) (a d : ℝ) extends RulingFrame K a d where
  anchor : a ∈ Ico (0:ℝ) 1
  turn : d<a+1
  x : ℝ → ℝ
  speed : ℝ → ℝ
  frac : ∀ s ∈ physicalSites K a d, x s ∈ Ioo 0 1
  hit : ∀ s ∈ physicalSites K a d, K.curve s=edge (K.curve a) (K.curve d) (x s)
  nonzero : ∀ s ∈ physicalSites K a d, speed s≠0
  tangent : ∀ s ∈ physicalSites K a d, TangentAt K (K.curve d-K.curve a) U W s (x s) (speed s)
  anchorSpeed : ℝ
  endSpeed : ℝ
  anchorNonzero : anchorSpeed≠0
  endNonzero : endSpeed≠0
  anchorTangent : TangentAt K (K.curve d-K.curve a) U W a 0 anchorSpeed
  endTangent : TangentAt K (K.curve d-K.curve a) U W d 1 endSpeed

namespace WallData
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem position_injective : InjOn F.x (physicalSites K a d) := by
  intro i hi j hj eq
  have e := (F.hit i hi).trans (eq ▸ (F.hit j hj).symm)
  rcases lt_trichotomy i j with lt|same|gt
  · exact False.elim (distinct_in_turn K F.anchor hi.1.1.le lt (hj.1.2.trans F.turn) e.symm)
  · exact same
  · exact False.elim (distinct_in_turn K F.anchor hj.1.1.le gt (hi.1.2.trans F.turn) e)

theorem enumerate_sites : ∃ (n : ℕ) (site : Fin n → ℝ),
    range site=physicalSites K a d ∧ StrictMono (F.x ∘ site) := by
  classical
  let S := physicalSites K a d
  let Z := ((finite_physicalSites K a d).image F.x).toFinset
  have coe : (Z : Set ℝ)=F.x '' S := Set.Finite.coe_toFinset _
  let f := Z.orderEmbOfFin rfl
  have mem (j : Fin Z.card) : f j ∈ F.x '' S := by rw [←coe]; exact Z.orderEmbOfFin_mem rfl j
  choose site inside coord using mem
  refine ⟨Z.card,site,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨j,rfl⟩; exact inside j
    · intro s hs
      have hit : F.x s∈range f := by rw [Finset.range_orderEmbOfFin,coe]; exact mem_image_of_mem _ hs
      obtain ⟨j,hj⟩ := hit
      exact ⟨j,F.position_injective (inside j) hs ((coord j).trans hj)⟩
  · intro i j lt; change F.x (site i)<F.x (site j)
    rw [coord,coord]; exact f.strictMono lt

noncomputable def color (s : ℝ) : Bool := decide (F.speed s*F.endSpeed<0)

theorem same_color_product {i j : ℝ} (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (same : F.color i=F.color j) : 0<F.speed i*F.speed j := by
  have eq : (F.speed i*F.endSpeed<0) ↔ (F.speed j*F.endSpeed<0) := by simpa [color] using! same
  rcases lt_or_gt_of_ne (F.nonzero i hi) with ni|pi <;>
    rcases lt_or_gt_of_ne (F.nonzero j hj) with nj|pj
  · exact mul_pos_of_neg_of_neg ni nj
  · rcases lt_or_gt_of_ne F.endNonzero with n|p
    · exact False.elim ((not_lt_of_ge (mul_pos_of_neg_of_neg ni n).le) (eq.mpr (mul_neg_of_pos_of_neg pj n)))
    · exact False.elim ((not_lt_of_ge (mul_pos pj p).le) (eq.mp (mul_neg_of_neg_of_pos ni p)))
  · rcases lt_or_gt_of_ne F.endNonzero with n|p
    · exact False.elim ((not_lt_of_ge (mul_pos_of_neg_of_neg nj n).le) (eq.mp (mul_neg_of_pos_of_neg pi n)))
    · exact False.elim ((not_lt_of_ge (mul_pos pi p).le) (eq.mpr (mul_neg_of_neg_of_pos nj p)))
  · exact mul_pos pi pj

theorem source_order {i j : ℝ} (hi : i∈physicalSites K a d) (hj : j∈physicalSites K a d)
    (same : F.color i=F.color j) (lt : F.x i<F.x j) (free : ¬HasTrefoilHexagon K) : i<j := by
  rcases lt_trichotomy i j with good|eq|bad
  · exact good
  · exact False.elim (lt.ne (congrArg F.x eq))
  · obtain ⟨vi,di⟩ := F.tangent i hi
    obtain ⟨vj,dj⟩ := F.tangent j hj
    obtain ⟨vd,dd⟩ := F.endTangent
    exact False.elim (free (same_sign_inversion_gives_hexagon K hj.1.1 bad hi.1.2 F.turn
      (F.frac i hi).1 lt (F.frac j hj).2 (F.hit j hj) (F.hit i hi) F.U F.W F.independent
      (F.same_color_product hj hi same.symm) F.endNonzero dj di (by simpa using! dd)))

noncomputable def later (i : ℝ) : Set ℝ := {j ∈ physicalSites K a d | F.color j=F.color i ∧ F.x i<F.x j}

theorem later_clear {i : ℝ} (hi : i∈physicalSites K a d) (free : ¬HasTrefoilHexagon K) :
    Disjoint (AlignedCut.sweep (K.curve a) (closedArc K a i)) (K.curve '' F.later i) := by
  apply disjoint_left.mpr
  rintro _ swept ⟨j,⟨hj,color,late⟩,rfl⟩
  have pos {s : ℝ} (hs : s∈physicalSites K a d) :
      K.curve s=K.curve a+F.x s • (K.curve d-K.curve a) := by rw [F.hit s hs]; unfold edge; module
  exact later_same_sign_misses_sweep K F.anchor hi.1.1 (F.source_order hi hj color.symm late free)
    (hj.1.2.trans F.turn) (F.frac i hi).1 late _ _ _ F.independent (pos hi) (pos hj)
    (F.same_color_product hi hj color.symm) F.anchorNonzero (F.tangent i hi) (F.tangent j hj) F.anchorTangent free swept

theorem nearby_later_clearance {i : ℝ} (hi : i∈physicalSites K a d) (free : ¬HasTrefoilHexagon K) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ z : ℝ×ℝ in 𝓝 (a,i),
      Disjoint (AlignedCut.sweep (K.curve z.1) (closedArc K z.1 z.2))
        (cthickening ε (K.curve '' F.later i)) := by
  let sites := K.curve '' F.later i
  have fin : sites.Finite := ((finite_physicalSites K a d).subset (fun _ (h : _ ∈ F.later i) => h.1)).image K.curve
  let smp (j : Bool) (z : (ℝ×ℝ) × (Time×Time)) :=
    (1-z.2.1.val) • K.curve z.1.1+z.2.1.val • sampleClosedArc K z.1 j z.2.2
  have cc (j) : Continuous (smp j) := by
    have c := (K.analytic.contDiff (n:=1)).continuous
    have v : Continuous (fun z : (ℝ×ℝ) × (Time×Time) =>
        sampleClosedArc K z.1 j z.2.2) :=
      (sample_cont K j).comp (continuous_fst.prodMk continuous_snd.snd)
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd.fst)).smul
      (c.comp continuous_fst.fst)).add ((continuous_subtype_val.comp continuous_snd.fst).smul v)
  let E (j : Bool) : Set Space := range (fun u : Time×Time => smp j ((a,i),u))
  have compactE (j) : IsCompact (E j) := isCompact_range ((cc j).comp (continuous_const.prodMk continuous_id))
  have apart (j) : Disjoint (E j) sites := by
    apply (F.later_clear hi free).mono_left
    rintro _ ⟨u,rfl⟩
    refine ⟨_,u.1.property,_,?_,rfl⟩
    rw [sample_range K _ _ hi.1.1]; exact ⟨j,u.2,rfl⟩
  choose r pos separate using fun j => (apart j).exists_cthickenings (compactE j) fin.isClosed
  let ε := min (r false) (r true)
  have ep : 0<ε := lt_min (pos false) (pos true)
  have bound (j) : ε≤r j := by cases j <;> first | exact min_le_left .. | exact min_le_right ..
  let bad (j : Bool) : Set ((ℝ×ℝ) × (Time×Time)) := {z | smp j z ∈ cthickening ε sites}
  have closed (j) : IsClosed (bad j) := isClosed_cthickening.preimage (cc j)
  have avoid (j) : (a,i) ∈ (Prod.fst '' bad j)ᶜ := by
    rintro ⟨⟨q,u⟩,yes,rfl⟩
    exact disjoint_left.mp (separate j)
      (self_subset_cthickening (E j) (mem_range_self u))
      ((cthickening_mono (bound j) sites) yes)
  have near (j) := ((isClosedMap_fst_of_compactSpace _ (closed j)).isOpen_compl).mem_nhds (avoid j)
  have ord : IsOpen {q : ℝ×ℝ | q.1<q.2} := isOpen_lt continuous_fst continuous_snd
  refine ⟨ε,ep,?_⟩
  filter_upwards [Filter.eventually_all.mpr near,ord.mem_nhds hi.1.1] with q safe ordered
  apply disjoint_left.mpr
  rintro _ ⟨v,hv,y,hy,rfl⟩ yes
  rw [sample_range K _ _ ordered] at hy
  obtain ⟨j,u,rfl⟩ := hy
  exact safe j ⟨(q,(⟨v,hv⟩,u)),yes,rfl⟩

end WallData
end
end Trefoil.Nondevelopable
