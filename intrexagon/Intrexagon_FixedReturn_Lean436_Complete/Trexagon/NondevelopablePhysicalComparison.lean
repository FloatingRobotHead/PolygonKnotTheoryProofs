import TrexagonCompat
import NondevelopableUniformComparison

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

theorem physical_resolution_cube (ab : a<d) :
    ∃ (n : ℕ) (site : Fin n → ℝ) (resolution : (Fin n → Bool) → Set Space) (δ : ℝ),
      range site=physicalSites K a d ∧ StrictMono (F.x ∘ site) ∧ 0<δ ∧
      ∀ h : ℝ, |h|<δ → h≠0 →
        AmbientIsotopic (shortcut K a (d+h)) (resolution (fun _ => decide (0<h))) := by
  classical
  let r := (a+1-d)/4
  have rp : 0<r := by dsimp [r]; linarith [F.turn]
  let L := a-r
  let U := d+r
  have lower : L<a := by dsimp [L]; linarith
  have upper : d<U := by dsimp [U]; linarith
  have short : U<L+1 := by dsimp [L,U,r]; linarith [F.turn]
  obtain ⟨B⟩ := F.simultaneous_boxes short
    (fun j hj => ⟨lower.trans hj.1.1,hj.1.2.trans upper⟩)
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => mem_univ _)
  obtain ⟨E⟩ := F.ordered_sites
  let site (i : Fin E.m) : ℝ := (E.returned i).val
  let resolution (bits : Fin E.m → Bool) : Set Space :=
    B.resolution E (fun j => bits (E.returned.symm j))
  have covers : range site=physicalSites K a d := by
    apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact (E.returned i).property
    · intro j hj
      refine ⟨E.returned.symm ⟨j,hj⟩,?_⟩
      simp [site]
  have near := B.uniform_shortcut_comparison E ab short lower.le upper
  obtain ⟨δ,pos,near⟩ := Metric.mem_nhdsWithin_iff.mp near
  refine ⟨E.m,site,resolution,δ,covers,E.return_order,pos,?_⟩
  intro h small nonzero
  apply near
  refine ⟨?_,?_⟩
  · simpa [Real.dist_eq] using! small
  · simpa using! nonzero

theorem arbitrarily_close_physical_corners (ab : a<d) :
    ∃ (n : ℕ) (site : Fin n → ℝ) (resolution : (Fin n → Bool) → Set Space),
      range site=physicalSites K a d ∧ StrictMono (F.x ∘ site) ∧
      ∀ η : ℝ, 0<η → ∃ l r : ℝ,
        d-η<l ∧ l<d ∧ d<r ∧ r<d+η ∧
        AmbientIsotopic (shortcut K a l) (resolution (fun _ => false)) ∧
        AmbientIsotopic (shortcut K a r) (resolution (fun _ => true)) := by
  obtain ⟨n,site,resolution,δ,covers,ordered,pos,near⟩ := F.physical_resolution_cube ab
  refine ⟨n,site,resolution,covers,ordered,?_⟩
  intro η positive
  let h := min δ η/2
  have hp : 0<h := by dsimp [h]; exact half_pos (lt_min pos positive)
  have hd : h<δ := by have b := min_le_left δ η; dsimp [h]; linarith
  have he : h<η := by have b := min_le_right δ η; dsimp [h]; linarith
  have before := near (-h) (by simpa [abs_neg,abs_of_pos hp] using! hd) (neg_ne_zero.mpr hp.ne')
  have after := near h (by simpa [abs_of_pos hp] using! hd) hp.ne'
  refine ⟨d-h,d+h,by linarith,by linarith,by linarith,by linarith,?_,?_⟩
  · simpa [sub_eq_add_neg,show ¬0 < -h by linarith] using! before
  · simpa [hp] using! after

end
end Trefoil.Nondevelopable.WallData
