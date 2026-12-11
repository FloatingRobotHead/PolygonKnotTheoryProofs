import TrexagonCompat
import RailIntervalCrossing

namespace Trefoil.Tangle.BandTrim
open Set Metric Topology
open private push_inward from RailIntervalCrossing
noncomputable section
local instance : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩

theorem ordered_cut {g : Time → ℝ} (cg : Continuous g) {r : ℝ}
    (start : g 0 < r) (finish : r < g 1)
    (noReturn : ∀ s t : Time, s < t → r < g s → ¬ g t < r) :
    ∃ c : Time, g c = r ∧ (∀ t < c, g t ≤ r) ∧ ∀ t > c, r ≤ g t := by
  let A := {t : Time | g t < r}
  have sub : closure A ⊆ {t | g t ≤ r} :=
    closure_minimal (fun t (h : t ∈ A) => (show g t < r from h).le) (isClosed_le cg continuous_const)
  obtain ⟨c,hc,maxC⟩ := isClosed_closure.isCompact.exists_isMaxOn
    (show (closure A).Nonempty from ⟨0,subset_closure start⟩)
    (continuous_id.continuousOn : ContinuousOn id (closure A))
  have bound {t : Time} (ht : t ∈ A) : t ≤ c := maxC (subset_closure ht)
  have level : g c = r := by
    apply le_antisymm (sub hc)
    by_contra! less
    obtain ⟨z,cz,zr⟩ := exists_between less
    obtain ⟨t,ht,atZ⟩ := intermediate_value_Icc (show c ≤ (1:Time) from le_top)
      cg.continuousOn ⟨cz.le,(zr.trans finish).le⟩
    have tc : t = c := le_antisymm (bound (show g t < r from atZ.trans_lt zr)) ht.1
    exact cz.ne (tc ▸ atZ)
  refine ⟨c,level,?_,?_⟩
  · intro t tc
    apply le_of_not_gt
    intro above
    obtain ⟨v,tv,inside⟩ := (_root_.mem_closure_iff.mp hc) (Ioi t) isOpen_Ioi tc
    exact noReturn t v tv above inside
  · intro t ct
    exact le_of_not_gt fun lt => (not_le_of_gt ct) (bound lt)

theorem single_crossing_without_return (f : Time → Space) (ef : IsEmbedding f)
    {I O : Set Space} (ci : IsCompact I) (co : IsCompact O) {r : ℝ} (rp : 0 < r)
    (inner : ∀ x ∈ I, ‖x‖ < r) (outer : ∀ x ∈ O, r < ‖x‖)
    (start : ‖f 0‖ < r) (finish : r < ‖f 1‖)
    (noReturn : ∀ s t : Time, s < t → r < ‖f s‖ → ¬ ‖f t‖ < r) :
    ∃ (V : Space ≃ₜ Space) (c : Time),
      (∀ x ∈ I, ‖V x‖ < r) ∧ (∀ x ∈ O, r < ‖V x‖) ∧
      ∀ t, ‖V (f t)‖ = r ↔ t = c := by
  obtain ⟨c,hc,before,after⟩ := ordered_cut ef.continuous.norm start finish noReturn
  let fixedOut := O ∪ f '' Ici c
  obtain ⟨H,fix,down,strict⟩ := push_inward
    (show IsClosed fixedOut from (co.union (isClosed_Ici.isCompact.image ef.continuous)).isClosed)
    ⟨f c,Or.inr ⟨c,show c ≤ c from le_rfl,rfl⟩⟩
  have suffix (t) (ht : c ≤ t) : H (f t) = f t := fix (Or.inr ⟨t,ht,rfl⟩)
  have hi (x) (hx : x ∈ I) : ‖H x‖ < r := (down x).trans_lt (inner _ hx)
  have ho (x) (hx : x ∈ O) : r < ‖H x‖ := by
    rw [show H x = x from fix (Or.inl hx)]
    exact outer _ hx
  have early (t) (tc : t < c) : ‖H (f t)‖ < r := by
    rcases (before t tc).lt_or_eq with lt|eq
    · exact (down _).trans_lt lt
    · have off : f t ∉ fixedOut := by
        rintro (out|⟨u,cu,h⟩)
        · exact (outer _ out).ne' eq
        · exact (not_le_of_gt tc) (ef.injective h ▸ cu)
      exact (strict _ off (eq.symm ▸ rp)).trans_eq eq
  let fixedIn := H '' (I ∪ f '' Iic c)
  obtain ⟨G,stay,contract,shrink⟩ := push_inward
    (show IsClosed fixedIn from ((ci.union (isClosed_Iic.isCompact.image ef.continuous)).image H.continuous).isClosed)
    ⟨H (f c),mem_image_of_mem H (Or.inr ⟨c,show c ≤ c from le_rfl,rfl⟩)⟩
  have fixedInv {y : Space} (hy : y ∈ fixedIn) : G.symm y = y := by
    exact G.injective ((G.apply_symm_apply y).trans (stay hy).symm)
  have up (y : Space) : ‖y‖ ≤ ‖G.symm y‖ := by simpa using! contract (G.symm y)
  have grow (y : Space) (off : y ∉ fixedIn) (pos : 0 < ‖y‖) : ‖y‖ < ‖G.symm y‖ := by
    have invOff : G.symm y ∉ fixedIn := fun h => off (((G.apply_symm_apply y).symm.trans (stay h)) ▸ h)
    simpa using! shrink _ invOff (pos.trans_le (up _))
  refine ⟨H.trans G.symm,c,?_,?_,?_⟩
  · intro x hx
    change ‖G.symm (H x)‖ < r
    rw [fixedInv (mem_image_of_mem H (Or.inl hx))]
    exact hi _ hx
  · intro x hx
    exact (ho _ hx).trans_le (up _)
  · intro t
    change ‖G.symm (H (f t))‖ = r ↔ t = c
    rcases lt_trichotomy t c with tc|eq|ct
    · rw [fixedInv (mem_image_of_mem H (Or.inr ⟨t,tc.le,rfl⟩))]
      exact iff_of_false (early t tc).ne tc.ne
    · subst t
      rw [fixedInv (mem_image_of_mem H (Or.inr ⟨c,show c ≤ c from le_rfl,rfl⟩)),suffix _ le_rfl,hc]
      simp
    · have fixedSuffix := suffix t ct.le
      have lower : r ≤ ‖H (f t)‖ := fixedSuffix.symm ▸ after t ct
      apply iff_of_false _ ct.ne'
      rcases lower.lt_or_eq with lt|eq
      · exact (lt.trans_le (up _)).ne'
      · have off : H (f t) ∉ fixedIn := by
          rintro ⟨x,innerX|⟨u,uc,rfl⟩,same⟩
          · exact (hi x innerX).ne (congrArg norm same |>.trans eq.symm)
          · exact (not_le_of_gt ct) (ef.injective (H.injective same) ▸ uc)
        exact (eq.trans_lt (grow _ off (eq ▸ rp))).ne'

end
end Trefoil.Tangle.BandTrim
