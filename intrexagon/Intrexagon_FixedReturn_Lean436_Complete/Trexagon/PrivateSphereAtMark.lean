import TrexagonCompat
import ChordMarkTranslation
import SplitBandPrivateRoundSphere

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
noncomputable section

theorem PrivateCut.sphere_crossing_prescribed_return_mark {K : AnalyticKnot}
    {a l r b : ℝ} {C : GoodCut K} (cut : PrivateCut K a l r b C)
    (noHexagon : ¬HasTrefoilHexagon K) {d : ℝ} (hd : d∈Ioo (0:ℝ) 1) :
    ∃ (G : Space ≃ₜ Space) (r₀ c δ : ℝ), 0<r₀ ∧ c∈Ioo (0:ℝ) 1 ∧ 0<δ ∧
      MapsTo G (closedArc K a l) (ball 0 r₀) ∧
      MapsTo G (closedArc K r b) (closedBall 0 r₀)ᶜ ∧
      (G ⁻¹' sphere 0 r₀) ∩ (edge (K.curve a) (K.curve b) '' Icc 0 1)=
        {edge (K.curve a) (K.curve b) d} ∧
      (∀ y∈ball (edge (K.curve a) (K.curve b) d) δ,
        G y=y-edge (K.curve a) (K.curve b) d+c • (K.curve b-K.curve a)) := by
  obtain ⟨F,r₀,x,δ,positive,δpos,first,second,single,patch⟩ :=
    cut.sphere_crossing_original_return_locally_round noHexagon
  let A := K.curve a
  let B := K.curve b
  let S := closedArc K a l
  let T := closedArc K r b
  let Q := edge A B d
  have Ain : A∈S := Or.inl ⟨a,⟨le_rfl,cut.order.1.le⟩,rfl⟩
  have Bin : B∈T := Or.inl ⟨b,⟨cut.order.2.2.1.le,le_rfl⟩,rfl⟩
  have ab : A≠B := (curve_distinct_short K
    (cut.order.1.trans (cut.order.2.1.trans cut.order.2.2.1)) cut.order.2.2.2).symm
  have onSphere : x∈sphere (0:Space) r₀ :=
    (show x∈sphere (0:Space) r₀ ∩ F '' (edge A B '' Icc 0 1) by rw [single]; exact mem_singleton x).1
  have imageMember : x∈F '' (edge A B '' Icc 0 1) :=
    (show x∈sphere (0:Space) r₀ ∩ F '' (edge A B '' Icc 0 1) by rw [single]; exact mem_singleton x).2
  have atCenter : F (A+x)=x := by
    have e := patch (A+x) (mem_ball_self δpos)
    change F (A+x)=A+x-A at e
    simpa only [show A+x-A=x by abel] using! e
  obtain ⟨y,⟨c,hc,point⟩,imageEq⟩ := imageMember
  have position : edge A B c=A+x := point.trans (F.injective (imageEq.trans atCenter.symm))
  have cl : 0<c := by
    apply lt_of_le_of_ne hc.1
    intro zero
    have atA : F A=x := by
      have loc := position
      rw [←zero] at loc
      simpa [edge,←loc] using! atCenter
    have inside : x∈ball (0:Space) r₀ := atA ▸ first Ain
    have equal : dist x 0=r₀ := onSphere
    exact (ne_of_lt inside) equal
  have cu : c<1 := by
    apply lt_of_le_of_ne hc.2
    intro one
    have atB : F B=x := by
      have loc := position
      rw [one] at loc
      simpa [edge,←loc] using! atCenter
    exact second Bin (atB.symm ▸ sphere_subset_closedBall onSphere)
  have cn : c∈Ioo (0:ℝ) 1 := ⟨cl,cu⟩
  have axis : x=c • (B-A) := by
    have shifted := congrArg (fun z : Space => z-A) position
    calc
      x = A+x-A := by abel
      _ = edge A B c-A := shifted.symm
      _ = c • (B-A) := by unfold edge; module
  have coreClear : Disjoint (edge A B '' Icc (min c d) (max c d)) (S ∪ T) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ (left|right)
    · have up : 0<u := (lt_min cl hd.1).trans_le hu.1
      exact up.ne' ((cut.core_line_meets_ends u).1 left)
    · have low : u<1 := hu.2.trans_lt (max_lt cu hd.2)
      exact low.ne ((cut.core_line_meets_ends u).2 right)
  have closed : IsClosed (S ∪ T) :=
    (compact_source_loop K a l).isClosed.union (compact_source_loop K r b).isClosed
  obtain ⟨J,η,ηpos,fixed,whole,translate,inverse⟩ :=
    Tangle.chord_mark_slide_on_clear_subarc ab closed (Or.inl Ain) (Or.inr Bin) coreClear
  let G := J.symm.trans F
  have fixedInverse {y : Space} (hy : y∈S ∪ T) : J.symm y=y := by
    exact (congrArg J.symm (fixed y hy)).symm.trans (J.symm_apply_apply y)
  have inverseChord : J.symm '' (edge A B '' Icc (0:ℝ) 1)=edge A B '' Icc (0:ℝ) 1 := by
    calc
      _ = J.symm '' (J '' (edge A B '' Icc (0:ℝ) 1)) := by rw [whole]
      _ = edge A B '' Icc (0:ℝ) 1 := by simp only [image_image,Homeomorph.symm_apply_apply,image_id']
  have sameChord : G '' (edge A B '' Icc (0:ℝ) 1)=F '' (edge A B '' Icc (0:ℝ) 1) := by
    change (F ∘ J.symm) '' _=_
    rw [image_comp,inverseChord]
  have atMark : G Q=x := by
    change F (J.symm Q)=x
    have e := inverse Q (mem_ball_self ηpos)
    change J.symm Q=Q+(edge A B c-Q) at e
    rw [e,show Q+(edge A B c-Q)=edge A B c by abel,position,atCenter]
  refine ⟨G,r₀,c,min η δ,positive,cn,lt_min ηpos δpos,?_,?_,?_,?_⟩
  · intro y hy
    change F (J.symm y)∈_
    rw [fixedInverse (Or.inl hy)]
    exact first hy
  · intro y hy
    change F (J.symm y)∉_
    rw [fixedInverse (Or.inr hy)]
    exact second hy
  · ext z
    constructor
    · rintro ⟨sphere,member⟩
      have here : G z∈Metric.sphere (0:Space) r₀ ∩ F '' (edge A B '' Icc 0 1) :=
        ⟨sphere,sameChord ▸ mem_image_of_mem G member⟩
      rw [single] at here
      exact G.injective ((mem_singleton_iff.mp here).trans atMark.symm)
    · rintro rfl
      exact ⟨by change G Q∈Metric.sphere (0:Space) r₀; rw [atMark]; exact onSphere,
        d,Ioo_subset_Icc_self hd,rfl⟩
  · intro y hy
    change dist y Q<min η δ at hy
    have nearη : y∈ball Q η := (hy.trans_le (min_le_left ..) : dist y Q<η)
    have move := inverse y nearη
    have nearδ : J.symm y∈ball (A+x) δ := by
      rw [move,←position]
      change dist (y+(edge A B c-Q)) (edge A B c)<δ
      rw [dist_eq_norm,show y+(edge A B c-Q)-edge A B c=y-Q by abel,←dist_eq_norm]
      exact hy.trans_le (min_le_right ..)
    change F (J.symm y)=_
    rw [patch _ nearδ,move,position,axis]
    abel

end
end Trefoil.OneHole.Extraction
