module

public import KnotRemanence.LongCutChoice
public import KnotRemanence.LongCutCompactIsotopy

@[expose] public section
namespace KnotRemanence
open Set Topology OnePoint
noncomputable section

theorem periodic_cut_image {Y : Type*} (p : ℝ → Y)
    (hper : Function.Periodic p 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :
    (fun t => p (c+t)) '' Icc (0:ℝ) 1 = p '' Icc (0:ℝ) 1 := by
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases h : c+t ≤ 1
    · exact ⟨c+t,⟨add_nonneg hc.1 ht.1,h⟩,rfl⟩
    · have hp := hper (c+t-1)
      rw [sub_add_cancel] at hp
      exact ⟨c+t-1,⟨by linarith,by linarith [hc.2,ht.2]⟩,hp.symm⟩
  · rintro ⟨t,ht,rfl⟩
    by_cases h : c ≤ t
    · refine ⟨t-c,⟨sub_nonneg.mpr h,by linarith [ht.2,hc.1]⟩,?_⟩
      congr 1
      ring
    · refine ⟨t-c+1,⟨by linarith [ht.1,hc.2],by linarith⟩,?_⟩
      have he : c+(t-c+1) = t+1 := by ring
      change p (c+(t-c+1)) = p t
      rw [he,hper t]

/-- Closing the long cut recovers the original periodic trace in the
one-point compactification, before the translation that centered the cut. -/
theorem periodic_flatCut_closure_ambient (p : ℝ → PullSpace)
    (hper : Function.Periodic p 1) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (A : FlatCutCurve) (hA : ∀ t, A.curve t = p (c+t)-p c) (C : ℝ) :
    ∃ H : AmbientIsotopy (OnePoint PullSpace),
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (p '' Icc 0 1) =
        insert ∞ (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  obtain ⟨H,hH⟩ := A.closure_ambient C
  let T := (cutTranslation (-p c)).onePoint
  have hT : T.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (p '' Icc 0 1) =
      ((↑) : PullSpace → OnePoint PullSpace) '' (A.curve '' Icc 0 1) := by
    have hEq (x : PullSpace) :
        T.homeomorph 1 (x : OnePoint PullSpace) = (x-p c : PullSpace) := by
      change ((x+((1:unitInterval):ℝ) • (-p c) : PullSpace) : OnePoint PullSpace) =
        (x-p c : PullSpace)
      simp [sub_eq_add_neg]
    have htrace : A.curve '' Icc 0 1 = (fun x => x-p c) '' (p '' Icc 0 1) := by
      have hfun : A.curve = (fun t => p (c+t)-p c) := funext hA
      rw [hfun,← image_image (fun x => x-p c) (fun t => p (c+t)) (Icc 0 1),
        periodic_cut_image p hper hc]
    rw [htrace, image_image (T.homeomorph 1) ((↑) : PullSpace → OnePoint PullSpace)]
    rw [image_image ((↑) : PullSpace → OnePoint PullSpace) (fun x => x-p c)]
    exact image_congr (fun x _ => hEq x)
  refine ⟨T.trans H,?_⟩
  change (fun x => H.homeomorph 1 (T.homeomorph 1 x)) '' _ = _
  rw [← image_image (H.homeomorph 1) (T.homeomorph 1),hT,hH]

/-- Geometric cut theorem for a normalized periodic diagram with a flat
initial edge and a complete finite list of crossing visits. It produces
straight tails, an actual closure isotopy, and middle parameters for all
the crossings to which the sign theorem applies. -/
theorem periodic_diagram_long_cut (p : ℝ → PullSpace) (hp : Continuous p)
    (hper : Function.Periodic p 1) (hinj : InjOn p (Ico (0:ℝ) 1))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1)
    (hflat : ∀ t ∈ Icc (0:ℝ) η, p t = pullPoint t 0 0)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Ioo (0:ℝ) 1)
    (hexact : ∀ t ∈ Ico (0:ℝ) 1, ∀ u ∈ Ico (0:ℝ) 1,
      t ≠ u → pullProjection (p t) = pullProjection (p u) → t ∈ S) :
    ∃ (c C : ℝ) (A : FlatCutCurve) (H : AmbientIsotopy (OnePoint PullSpace)),
      c ∈ Ioo 0 η ∧ (∀ t, A.curve t = p (c+t)-p c) ∧
      (∀ t ∈ S, t-c ∈ Ioo A.radius⁻¹ (1-A.radius⁻¹)) ∧
      (∀ t ∈ Ioo (0:ℝ) 1, (A.curve t) 2^2 ≤ C^2 * cutPlaneSquare (A.curve t)) ∧
      IsEmbedding (A.long C) ∧ (∀ t ≤ -A.radius, A.long C t = pullPoint t 0 0) ∧
      (∀ t ≥ A.radius, A.long C t = pullPoint t 0 0) ∧
      H.homeomorph 1 '' ((↑) : PullSpace → OnePoint PullSpace) '' (p '' Icc 0 1) =
        insert ∞ (((↑) : PullSpace → OnePoint PullSpace) '' range (A.long C)) := by
  obtain ⟨c,A,hc,hA,hmid⟩ := exists_flatCut_before_crossings p hp hper hinj η hη hη' hflat S hS hexact
  obtain ⟨C,hcone⟩ := A.exists_cone
  obtain ⟨H,hH⟩ := periodic_flatCut_closure_ambient p hper
    (show c ∈ Icc 0 1 from ⟨hc.1.le,hc.2.le.trans hη'⟩) A hA C
  exact ⟨c,C,A,H,hc,hA,fun t ht => (hmid t ht).1,hcone,A.long_embedding C,
    A.long_left_tail C,A.long_right_tail C,hH⟩

end
end KnotRemanence
