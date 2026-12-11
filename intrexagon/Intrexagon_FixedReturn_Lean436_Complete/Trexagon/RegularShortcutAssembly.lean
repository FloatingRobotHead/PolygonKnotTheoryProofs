import TrexagonCompat
import RegularFiniteMovies
import RegularCurvedExterior

namespace Trefoil.RegularResolution
open Set
open scoped Topology
noncomputable section

noncomputable def closedCylinder (box : (ℝ × ℂ) ≃ₜ Space) : Set Space :=
  {x | (box.symm x).1∈Icc (0:ℝ) 1 ∧ ‖(box.symm x).2‖≤1}

theorem GraphMovie.traces_in_closedCylinder (M : GraphMovie) :
    M.before∪M.after⊆closedCylinder M.box := by
  have one (u : Time) (f : Time → ℂ) (small : ∀ z, ‖f z‖≤1) :
      graphStrand M.box f⊆closedCylinder M.box := by
    rintro x ⟨z,rfl⟩
    change (M.box.symm (M.box (z.val,f z))).1∈Icc (0:ℝ) 1 ∧
      ‖(M.box.symm (M.box (z.val,f z))).2‖≤1
    rw [Homeomorph.symm_apply_apply]
    exact ⟨z.property,small z⟩
  rintro x ((h|h)|(h|h))
  · exact one 0 (fun z => M.p (0,z)) (fun z => (M.inside (0,z)).1.le) h
  · exact one 0 (fun z => M.q (0,z)) (fun z => (M.inside (0,z)).2.le) h
  · exact one 1 (fun z => M.p (1,z)) (fun z => (M.inside (1,z)).1.le) h
  · exact one 1 (fun z => M.q (1,z)) (fun z => (M.inside (1,z)).2.le) h

theorem cylinderExterior_of_not_closed {box : (ℝ × ℂ) ≃ₜ Space} {x : Space}
    (h : x∉closedCylinder box) : x∈cylinderExterior box := by
  by_contra off
  change ¬((box.symm x).1≤0 ∨ 1≤(box.symm x).1 ∨ 1≤‖(box.symm x).2‖) at off
  push_neg at off
  exact h ⟨⟨off.1.le,off.2.1.le⟩,off.2.2.le⟩

theorem graphStrand_eq_chord_interval (box : (ℝ × ℂ) ≃ₜ Space)
    (q : Time → ℂ) (A D : Space) {l r : ℝ} (gap : l<r)
    (point : ∀ z : Time, box (z.val,q z)=edge A D (l+(r-l)*z.val)) :
    graphStrand box q=edge A D '' Icc l r := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨l+(r-l)*z.val,⟨?_,?_⟩,(point z).symm⟩ <;>
      nlinarith [z.property.1,z.property.2]
  · rintro ⟨u,hu,rfl⟩
    let z : Time := ⟨(u-l)/(r-l),div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr gap.le),
      (div_le_one (sub_pos.mpr gap)).mpr (by linarith [hu.2])⟩
    refine ⟨z,?_⟩
    change box (z.val,q z)=edge A D u
    rw [point]
    apply congrArg (edge A D)
    dsimp [z]
    field_simp [(sub_pos.mpr gap).ne'] <;> ring

theorem chord_interval_decomposition {n : ℕ} (A D : Space) (cuts : Fin n → ℝ × ℝ)
    (inside : ∀ j, 0≤(cuts j).1 ∧ (cuts j).2≤1) :
    edge A D '' Icc (0:ℝ) 1=
      edge A D '' curvedRetainedParams 0 cuts 1 ∪
        ⋃ j, edge A D '' Icc (cuts j).1 (cuts j).2 := by
  classical
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    by_cases kept : ∀ j, u∉Ioo (cuts j).1 (cuts j).2
    · exact Or.inl ⟨u,⟨hu,kept⟩,rfl⟩
    · push_neg at kept
      obtain ⟨j,hj⟩ := kept
      exact Or.inr (mem_iUnion.mpr ⟨j,u,Ioo_subset_Icc_self hj,rfl⟩)
  · rintro (⟨u,hu,rfl⟩|hx)
    · exact ⟨u,hu.1,rfl⟩
    · obtain ⟨j,u,hu,rfl⟩ := mem_iUnion.mp hx
      exact ⟨u,⟨(inside j).1.trans hu.1,hu.2.trans (inside j).2⟩,rfl⟩

private theorem edge_image_reversed (A D : Space) :
    edge D A '' Icc (0:ℝ) 1=edge A D '' Icc (0:ℝ) 1 := by
  have flip (A D : Space) (u : ℝ) : edge A D (1-u)=edge D A u := by
    unfold edge
    module
  ext x
  constructor <;> rintro ⟨u,hu,rfl⟩ <;>
    exact ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,flip _ _ u⟩

theorem actual_shortcuts_of_graph_movies {n : ℕ} (K : AnalyticKnot) (a l r : ℝ)
    (cuts fractions : Fin n → ℝ × ℝ)
    (sourceBounds : ∀ j, a≤(cuts j).1 ∧ (cuts j).2≤min l r)
    (fractionBounds : ∀ j, 0≤(fractions j).1 ∧
      (fractions j).1<(fractions j).2 ∧ (fractions j).2≤1)
    (H : Time → Space ≃ₜ Space)
    (forward : Continuous (fun v : Time × Space => H v.1 v.2))
    (inverse : Continuous (fun v : Time × Space => (H v.1).symm v.2))
    (initial : ∀ x, H 0 x=x)
    (source : H 1 '' (K.curve '' curvedRetainedParams a cuts l)=
      K.curve '' curvedRetainedParams a cuts r)
    (chord : ∀ f∈Icc (0:ℝ) 1,
      H 1 (edge (K.curve a) (K.curve l) f)=edge (K.curve a) (K.curve r) f)
    (M : Fin n → GraphMovie)
    (sourceBefore : ∀ j, graphStrand (M j).box (fun z => (M j).p (0,z))=
      K.curve '' Icc (cuts j).1 (cuts j).2)
    (sourceAfter : ∀ j, graphStrand (M j).box (fun z => (M j).p (1,z))=
      (H 1).symm '' (K.curve '' Icc (cuts j).1 (cuts j).2))
    (returnPoint : ∀ j (u : Time), u=0 ∨ u=1 → ∀ z : Time,
      (M j).box (z.val,(M j).q (u,z))=edge (K.curve a) (K.curve l)
        ((fractions j).1+((fractions j).2-(fractions j).1)*z.val))
    (sourceOutside : ∀ j, K.curve '' curvedRetainedParams a cuts l⊆cylinderExterior (M j).box)
    (returnOutside : ∀ j, edge (K.curve a) (K.curve l) '' curvedRetainedParams 0 fractions 1⊆
      cylinderExterior (M j).box)
    (apart : ∀ j k, j≠k → Disjoint (closedCylinder (M j).box) (closedCylinder (M k).box)) :
    AmbientIsotopic (shortcut K a l) (shortcut K a r) := by
  let S := K.curve '' curvedRetainedParams a cuts l
  let R := edge (K.curve a) (K.curve l) '' curvedRetainedParams 0 fractions 1
  let exterior := S∪R
  have raw (j : Fin n) (u : Time) (hu : u=0 ∨ u=1) :
      graphStrand (M j).box (fun z => (M j).q (u,z))=
        edge (K.curve a) (K.curve l) '' Icc (fractions j).1 (fractions j).2 :=
    graphStrand_eq_chord_interval _ _ _ _ (fractionBounds j).2.1 (returnPoint j u hu)
  have before : shortcut K a l=exterior∪⋃j,(M j).before := by
    rw [shortcut,edge_image_reversed,curved_source_decomposition K a l cuts
      (fun j => ⟨(sourceBounds j).1,(sourceBounds j).2.trans (min_le_left ..)⟩),
      chord_interval_decomposition _ _ fractions
        (fun j => ⟨(fractionBounds j).1,(fractionBounds j).2.2⟩)]
    simp only [GraphMovie.before,sourceBefore,raw _ 0 (Or.inl rfl),iUnion_union_distrib]
    dsimp [exterior,S,R]
    ac_rfl
  have invSource : (H 1).symm '' (K.curve '' curvedRetainedParams a cuts r)=S := by
    rw [←source,image_image]
    simp [S]
  have invChord : (H 1).symm '' (edge (K.curve a) (K.curve r) '' Icc (0:ℝ) 1)=
      edge (K.curve a) (K.curve l) '' Icc (0:ℝ) 1 := by
    rw [image_image]
    apply image_congr
    intro f hf
    rw [←chord f hf,Homeomorph.symm_apply_apply]
  have after : (H 1).symm '' shortcut K a r=exterior∪⋃j,(M j).after := by
    rw [shortcut,edge_image_reversed,image_union,invChord,
      curved_source_decomposition K a r cuts
        (fun j => ⟨(sourceBounds j).1,(sourceBounds j).2.trans (min_le_right ..)⟩),
      image_union,invSource,image_iUnion,
      chord_interval_decomposition _ _ fractions
        (fun j => ⟨(fractionBounds j).1,(fractionBounds j).2.2⟩)]
    simp only [GraphMovie.after,sourceAfter,raw _ 1 (Or.inr rfl),iUnion_union_distrib]
    dsimp [exterior,R]
    ac_rfl
  have motions := finite_graph_movies Finset.univ M exterior
    (fun j _ x hx => by
      rcases hx with hx|hx
      · exact sourceOutside j hx
      · exact returnOutside j hx)
    (fun j _ k _ ne x hx => cylinderExterior_of_not_closed (by
      intro member
      exact Set.disjoint_left.mp (apart j k ne) member ((M k).traces_in_closedCylinder hx)))
  have normalized : AmbientIsotopic (shortcut K a l) ((H 1).symm '' shortcut K a r) := by
    simpa only [Finset.mem_univ,iUnion_true,←before,←after] using! motions.forget
  have restore : AmbientIsotopic ((H 1).symm '' shortcut K a r) (shortcut K a r) :=
    ⟨H,forward,inverse,initial,by rw [image_image]; simp⟩
  exact normalized.trans restore

end
end Trefoil.RegularResolution
