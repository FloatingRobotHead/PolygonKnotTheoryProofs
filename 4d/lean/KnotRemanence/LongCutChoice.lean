module

public import KnotRemanence.LongCutGauss
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

theorem exists_positive_below_finset (S : Finset ℝ) (hS : ∀ s ∈ S, 0 < s) :
    ∃ b > (0:ℝ), ∀ s ∈ S, b < s := by
  let T := insert 1 S
  have hn : T.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let m := T.min' hn
  have hm : 0 < m := by
    obtain h | h := Finset.mem_insert.mp (Finset.min'_mem T hn)
    · change m = 1 at h
      rw [h]
      norm_num
    · exact hS m h
  refine ⟨m/2,by linarith,fun s hs => ?_⟩
  exact (by linarith : m/2 < m).trans_le (Finset.min'_le T _ (Finset.mem_insert_of_mem hs))

/-- Return the shifted traversal parameter to the original period. -/
def cutWrap (c s : ℝ) : ℝ := if 1 ≤ c+s then c+s-1 else c+s

theorem cutWrap_mem {c s : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1) :
    cutWrap c s ∈ Ico (0:ℝ) 1 := by
  rcases hc with ⟨hc₀,hc₁⟩
  rcases hs with ⟨hs₀,hs₁⟩
  unfold cutWrap
  split <;> constructor <;> linarith

theorem cutWrap_injectiveOn {c : ℝ} :
    InjOn (cutWrap c) (Ioo (0:ℝ) 1) := by
  intro s hs t ht h
  rcases hs with ⟨hs₀,hs₁⟩
  rcases ht with ⟨ht₀,ht₁⟩
  unfold cutWrap at h
  by_cases ha : 1 ≤ c+s <;> by_cases hb : 1 ≤ c+t <;>
    simp only [ha,hb,ite_true,ite_false] at h <;> linarith

theorem cutWrap_ne_cut {c s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : cutWrap c s ≠ c := by
  rcases hs with ⟨hs₀,hs₁⟩
  unfold cutWrap
  split <;> linarith

theorem cutWrap_periodic {p : ℝ → PullSpace} (hp : Function.Periodic p 1) (c s : ℝ) :
    p (cutWrap c s) = p (c+s) := by
  unfold cutWrap
  split
  · have h := hp (c+s-1)
    rw [sub_add_cancel] at h
    exact h.symm
  · rfl

/-- A crossing-free cut can be selected in the initial flat part, before
all recorded crossings. A sufficiently small reciprocal radius puts
every recorded crossing strictly inside the compact part of the long knot. -/
theorem exists_flatCut_before_crossings (p : ℝ → PullSpace) (hp : Continuous p)
    (hper : Function.Periodic p 1) (hi : InjOn p (Ico (0:ℝ) 1))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1)
    (hflat : ∀ t ∈ Icc (0:ℝ) η, p t = pullPoint t 0 0)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Ioo (0:ℝ) 1)
    (hexact : ∀ t ∈ Ico (0:ℝ) 1, ∀ u ∈ Ico (0:ℝ) 1,
      t ≠ u → pullProjection (p t) = pullProjection (p u) → t ∈ S) :
    ∃ (c : ℝ) (A : FlatCutCurve), c ∈ Ioo 0 η ∧
      (∀ t, A.curve t = p (c+t)-p c) ∧
      ∀ t ∈ S, t-c ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹) ∧ p (c+(t-c)) = p t := by
  obtain ⟨c,hc,hs⟩ := exists_positive_below_finset (insert η S) (fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hη
    · exact (hS t ht).1)
  have hcη : c < η := hs η (Finset.mem_insert_self _ _)
  have hci : c ∈ Ioo (0:ℝ) 1 := ⟨hc,hcη.trans_le hη'⟩
  have hpc := hflat c ⟨hc.le,hcη.le⟩
  let M := insert c (insert (η-c) ((S.image (fun t => t-c)) ∪ (S.image (fun t => 1-(t-c)))))
  have hM : ∀ t ∈ M, 0 < t := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hc
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact sub_pos.mpr hcη
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp ht
      exact sub_pos.mpr (hs s (Finset.mem_insert_of_mem hs'))
    · obtain ⟨s,hs',rfl⟩ := Finset.mem_image.mp ht
      linarith [(hS s hs').2]
  obtain ⟨δ,hδ,hd⟩ := exists_positive_below_finset M hM
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2:ℝ) δ⁻¹)
  let R : ℝ := n
  have hR : 2 < R := (le_max_left _ _).trans_lt hn
  have hRδ : R⁻¹ < δ := by
    have hi := (inv_lt_inv₀ (show 0 < R by linarith) (inv_pos.mpr hδ)).mpr ((le_max_right _ _).trans_lt hn)
    simpa only [inv_inv] using hi
  have hl : R⁻¹ < η-c := hRδ.trans (hd _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hr : R⁻¹ < c := hRδ.trans (hd _ (Finset.mem_insert_self _ _))
  have hoff (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      pullProjection (p (c+t)) ≠ pullProjection (p c) := by
    intro he
    have hw := cutWrap_periodic hper c t
    have hbad := hexact c (Ioo_subset_Ico_self hci) (cutWrap c t) (cutWrap_mem hci ht)
      (cutWrap_ne_cut ht).symm (by rw [hw,he])
    exact (lt_irrefl c) (hs c (Finset.mem_insert_of_mem hbad))
  let A : FlatCutCurve := {
    curve := fun t => p (c+t)-p c
    continuousOn := (((hp.comp (continuous_const.add continuous_id)).sub continuous_const)).continuousOn
    injectiveOn := by
      intro s hs t ht h
      have h' := sub_left_inj.mp h
      rw [← cutWrap_periodic hper c s,← cutWrap_periodic hper c t] at h'
      exact cutWrap_injectiveOn hs ht (hi (cutWrap_mem hci hs) (cutWrap_mem hci ht) h')
    radius := R
    radius_gt := hR
    start := by
      intro t ht
      rw [hflat _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,hpc]
      funext i
      fin_cases i
      · change c+t-c = t
        ring
      · exact sub_self _
      · exact sub_self _
    finish := by
      intro t ht
      have hp' : p (c+t) = p (c+t-1) := by
        have he := hper (c+t-1)
        rwa [sub_add_cancel] at he
      rw [hp',hflat _ ⟨by linarith [ht.1],by linarith [ht.2]⟩,hpc]
      funext i
      fin_cases i
      · change c+t-1-c = t-1
        ring
      · exact sub_self _
      · exact sub_self _
    offCut := by
      intro t ht
      by_contra! he
      change (p (c+t) 0-p c 0)^2+(p (c+t) 1-p c 1)^2 ≤ 0 at he
      have he₀ : p (c+t) 0 = p c 0 := by nlinarith [sq_nonneg (p (c+t) 1-p c 1)]
      have he₁ : p (c+t) 1 = p c 1 := by nlinarith [sq_nonneg (p (c+t) 0-p c 0)]
      exact hoff t ht (Prod.ext he₀ he₁) }
  refine ⟨c,A,⟨hc,hcη⟩,fun _ => rfl,fun t ht => ⟨⟨?_,?_⟩,?_⟩⟩
  · exact hRδ.trans (hd _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ ht))))))
  · have hh : R⁻¹ < 1-(t-c) := hRδ.trans (hd _ (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ ht))))))
    show t-c < 1-R⁻¹
    linarith
  · congr 1
    ring

end
end KnotRemanence
