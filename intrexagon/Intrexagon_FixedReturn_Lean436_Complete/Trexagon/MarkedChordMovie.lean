import TrexagonCompat
import MarkedChordLoss
import AlternateWallParametrization

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K} (C : MarkedCrossingChart E)

noncomputable def cutTime (u : ℝ) := (E.D.cut C.i).1+u*((E.D.cut C.i).2-(E.D.cut C.i).1)

noncomputable def fixedMark (s : ℝ) (z : Time) := C.v+C.shift s+C.radius*(1-2*(z:ℝ))
noncomputable def movingMark (s : ℝ) (z : Time) := (C.w+C.radius*(1-2*(z:ℝ)))/C.scale s

theorem cutTime_strict : StrictMono C.cutTime := by
  intro x y h
  have o := E.D.order C.i C.site
  exact add_lt_add_right (mul_lt_mul_of_pos_right h (sub_pos.mpr (o.2.1.trans o.2.2.1))) _

theorem cutTime_point {u : ℝ} (hu : u∈Icc (0:ℝ) 1) :
    E.D.editedSource (C.cutTime u)=edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) u := by
  have o := E.D.order C.i C.site
  have nz := (sub_pos.mpr (o.2.1.trans o.2.2.1)).ne'
  have bounds : C.cutTime u∈Icc (E.D.cut C.i).1 (E.D.cut C.i).2 := by
    have le := C.cutTime_strict.monotone
    have a := le hu.1
    have b := le hu.2
    simp [cutTime] at a b
    dsimp [cutTime]; constructor <;> linarith
  rw [E.D.editedSource_cut C.site bounds]
  congr 1; dsimp [cutTime]; field_simp [nz] <;> ring

theorem cutTime_inside {s u : ℝ} (hs : E.L≤s) (hu : u∈Icc (0:ℝ) 1) :
    C.cutTime u∈Ioo E.a s := by
  obtain ⟨a,lo,up,last⟩ := E.D.order C.i C.site
  have l := C.cutTime_strict.monotone hu.1
  have r := C.cutTime_strict.monotone hu.2
  simp [cutTime] at l r
  dsimp [cutTime]; constructor <;> linarith

theorem source_return_incidence_through_event :
    ∀ᶠ s in 𝓝 E.b, ∀ t∈Icc E.a s, ∀ u∈Icc (0:ℝ) 1,
      E.D.editedSource t=edge (K.curve E.a) (K.curve s) u →
        (t=E.a ∧ u=0) ∨ (t=s ∧ u=1) ∨
        (s=E.b ∧ t∈Ioo (C.cutTime (C.fixedMark s 1)) (C.cutTime (C.fixedMark s 0)) ∧
          u∈Ioo (C.movingMark s 1) (C.movingMark s 0)) := by
  obtain ⟨aL,Lp,pb,bq,qR,Ra⟩ := E.times
  have near : ∀ᶠ s in 𝓝 E.b, s∈Ioo E.p E.q := isOpen_Ioo.mem_nhds ⟨pb,bq⟩
  filter_upwards [near] with s hs
  have inLR : s∈Icc E.L E.R := ⟨(Lp.trans hs.1).le,(hs.2.trans qR).le⟩
  have as := aL.trans (Lp.trans hs.1)
  intro t ht u hu eq
  by_cases event : s=E.b
  · subst s
    have endpoints := E.D.editedSource_endpoints inLR
    have inj := E.D.editedSource_injOn E.anchor Ra inLR
    have chordInj := chord_parameter_injective (Cap.distinct_anchor K E.anchor ⟨as,inLR.2.trans_lt Ra⟩).symm
    rcases hu.1.eq_or_lt with z|up
    · subst u; left
      exact ⟨inj ht (left_mem_Icc.mpr as.le) (by simpa [edge,endpoints.1] using! eq),rfl⟩
    rcases hu.2.eq_or_lt with z|ur
    · subst u; right; left
      exact ⟨inj ht (right_mem_Icc.mpr as.le) (by simpa [edge,endpoints.2] using! eq),rfl⟩
    have tat : t∈Ioo E.a E.b := by
      refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
      · intro z; subst t; have h : (0:ℝ)=u := chordInj (by simpa [edge,endpoints.1] using! eq)
        exact up.ne h
      · intro z; subst t; have h : (1:ℝ)=u := chordInj (by simpa [edge,endpoints.2] using! eq)
        exact ur.ne' h
    have onSec : E.D.editedSource t∈E.D.segments := by
      by_cases inside : ∃ j∈E.D.sites, t∈Ioo (E.D.cut j).1 (E.D.cut j).2
      · obtain ⟨j,hj,tt⟩ := inside
        rw [E.D.editedSource_cut hj (Ioo_subset_Icc_self tt)]
        have pos := sub_pos.mpr (tt.1.trans tt.2)
        exact mem_iUnion₂.mpr ⟨j,hj,_,⟨div_nonneg (sub_nonneg.mpr tt.1.le) pos.le,
          (div_le_one pos).mpr (sub_le_sub_right tt.2.le _)⟩,rfl⟩
      · push_neg at inside
        rw [E.D.editedSource_retained inside] at eq
        obtain ⟨j,hj,jj⟩ := E.D.retained E.b inLR t tat u ⟨up,ur⟩ eq
        exact (inside j hj jj).elim
    let mid : Time := ⟨1/2,by constructor <;> norm_num⟩
    have m := C.marks.self_of_nhds mid
    have hv : C.v∈Ioo (0:ℝ) 1 := by simpa [mid,C.atEvent.2.1] using! m.1
    have hw : C.w∈Ioo (0:ℝ) 1 := by simpa [mid,C.atEvent.2.2] using! m.2.1
    obtain ⟨Y,unique,_⟩ := E.crossing
    have Yt : E.D.editedSource t=Y := mem_singleton_iff.mp (unique ▸ (show _∈E.D.segments ∩ _ from ⟨onSec,u,hu,eq.symm⟩))
    have Yx : edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) C.v=Y :=
      mem_singleton_iff.mp (unique ▸ (show _∈E.D.segments ∩ _ from
        ⟨mem_iUnion₂.mpr ⟨C.i,C.site,C.v,Ioo_subset_Icc_self hv,rfl⟩,C.w,Ioo_subset_Icc_self hw,C.crossing.symm⟩))
    have tc : t=C.cutTime C.v := inj ht (Ioo_subset_Icc_self (C.cutTime_inside inLR.1 (Ioo_subset_Icc_self hv)))
      ((Yt.trans Yx.symm).trans (C.cutTime_point (Ioo_subset_Icc_self hv)).symm)
    have uc : u=C.w := chordInj ((eq.symm.trans (Yt.trans Yx.symm)).trans C.crossing)
    refine Or.inr (Or.inr ⟨rfl,?_,?_⟩)
    · rw [tc]; apply And.intro <;> apply C.cutTime_strict <;> norm_num [fixedMark,C.atEvent.2.1] <;> linarith [C.positive]
    · rw [uc]; norm_num [movingMark,C.atEvent.2.2] <;> linarith [C.positive]
  · have flip : edge (K.curve E.a) (K.curve s) u=edge (K.curve s) (K.curve E.a) (1-u) := by unfold edge; module
    rcases (E.D.edited_return_incidence E.anchor Ra inLR as (fun m => event ((E.isolated s hs).1 m)) ht
      (show 1-u∈Icc (0:ℝ) 1 from ⟨by linarith [hu.2],by linarith [hu.1]⟩)).1 (eq.trans flip) with e|e
    · exact Or.inl ⟨e.1,by linarith [e.2]⟩
    · exact Or.inr (Or.inl ⟨e.1,by linarith [e.2]⟩)

end
end Trefoil.Tangle.MarkedCrossingChart
