import TrexagonCompat
import NondevelopableSites
import PrivateCutExtraction

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private finite_physicalSites from PhysicalEventApproximation
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)
include F

theorem transverse {i : ℝ} (hi : i∈physicalSites K a d) : transverseHit K a d i := by
  intro x y z eq
  obtain ⟨vi,di⟩ := F.tangent i hi
  obtain ⟨vd,dt⟩ := F.endTangent
  simp only [one_smul] at dt
  rw [dt,di] at eq
  let X := K.curve d-K.curve a
  have e : (x*vd+y*vi+z) • X+(x*F.endSpeed+y*F.speed i) • F.U+
      (x*F.endSpeed+y*F.speed i*F.x i) • F.W=0 := by
    calc _ = x • (vd • X+F.endSpeed • (F.U+F.W))+
               y • (vi • X+F.speed i • (F.U+F.x i • F.W))+z • X := by module
         _ = 0 := eq
  have kill := Fintype.linearIndependent_iff.mp F.independent
    ![x*vd+y*vi+z,x*F.endSpeed+y*F.speed i,x*F.endSpeed+y*F.speed i*F.x i]
    (by simpa only [Fin.sum_univ_three] using! e)
  have e0 : x*vd+y*vi+z=0 := kill 0
  have e1 : x*F.endSpeed+y*F.speed i=0 := kill 1
  have e2 : x*F.endSpeed+y*F.speed i*F.x i=0 := kill 2
  have vanish : y*F.speed i*(1-F.x i)=0 := by linear_combination e1-e2
  have y0 := (mul_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_right
    (sub_ne_zero.mpr (F.frac i hi).2.ne'))).resolve_right (F.nonzero i hi)
  rw [y0,zero_mul,add_zero] at e1
  have x0 := (mul_eq_zero.mp e1).resolve_right F.endNonzero
  exact ⟨x0,y0,by simpa [x0,y0] using! e0⟩

theorem private_marks {i : ℝ} (hi : i∈physicalSites K a d) (np : ¬LiesInPlane K) :
    ∃ᶠ z : Marks in 𝓝 ((a,i),(i,d)), ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G := by
  obtain ⟨cuts,lim,good⟩ := transverse_crossed_cuts K hi.1.1 hi.1.2 F.turn (F.frac i hi) (F.hit i hi) (F.transverse hi)
  let center (h : ℝ) : Marks := ((a,cuts h 1-h),(cuts h 1+h,cuts h 0))
  have lp (j : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.tendsto _).comp lim
  have p1 : Tendsto (fun h => cuts h 1) (𝓝 0) (𝓝 i) := lp 1
  have p0 : Tendsto (fun h => cuts h 0) (𝓝 0) (𝓝 d) := lp 0
  have cl : Tendsto center (𝓝 0) (𝓝 ((a,i),(i,d))) := by
    have L := p1.sub ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)))
    have R := p1.add ((tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)))
    simpa [center] using! ((tendsto_const_nhds (x:=a)).prodMk_nhds L).prodMk_nhds (R.prodMk_nhds p0)
  rw [Filter.Frequently,Metric.eventually_nhds_iff]
  rintro ⟨δ,pos,avoid⟩
  have half := half_pos pos
  obtain ⟨h,hc,distH⟩ := (good.and ((cl.mono_left nhdsWithin_le_nhds).eventually
    (ball_mem_nhds _ half))).exists
  obtain ⟨al,li,ir,rb,span,inside,cross,ind⟩ := hc
  have near := private_cuts_accumulate np al (li.trans ir) rb span (by norm_num : (1/2:ℝ)∈Ioo 0 1)
    inside cross ind
  obtain ⟨z,hz,distZ⟩ := (near.and_eventually (ball_mem_nhds (center h) half)).exists
  apply avoid (y:=z) _ hz
  exact lt_of_le_of_lt (dist_triangle z (center h) _) (by
    have e1 : dist z (center h)<δ/2 := distZ
    have e2 : dist (center h) ((a,i),(i,d))<δ/2 := distH
    linarith)

theorem protected_private_spheres {i : ℝ} (hi : i∈physicalSites K a d)
    (knotted : ¬IsUnknot (range K.curve)) (free : ¬HasTrefoilHexagon K) :
    ∃ ε : ℝ, 0<ε ∧ ∃ᶠ z : Marks in 𝓝 ((a,i),(i,d)), ∃ G : GoodCut K,
      PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G ∧
      SphereSeparated (closedArc K z.1.1 z.1.2)
        (closedArc K z.2.1 z.2.2 ∪ cthickening ε (K.curve '' F.later i)) := by
  obtain ⟨ε,pos,safe⟩ := F.nearby_later_clearance hi free
  have many := F.private_marks hi (nonplanar_of_knotted K knotted)
  have finite : (K.curve '' F.later i).Finite :=
    ((finite_physicalSites K a d).subset (fun _ (h : _ ∈ F.later i) => h.1)).image K.curve
  have comp : IsCompact (cthickening ε (K.curve '' F.later i)) :=
    finite.isCompact.cthickening
  refine ⟨ε,pos,?_⟩
  apply (many.and_eventually ((continuous_fst.tendsto ((a,i),(i,d))).eventually safe)).mono
  rintro z ⟨⟨G,cut⟩,clear⟩
  refine ⟨G,cut,?_⟩
  have inside : closedArc K z.1.1 z.1.2 ⊆ AlignedCut.sweep (K.curve z.1.1) (closedArc K z.1.1 z.1.2) :=
    fun x hx => ⟨1,by simp,x,hx,by simp⟩
  have empty : AlignedCut.sweep (K.curve z.1.1) ∅=∅ := by ext x; simp [AlignedCut.sweep]
  apply protected_replacements_split cut free (B:=∅) (C:=cthickening ε (K.curve '' F.later i))
    isCompact_empty comp subset_union_left Subset.rfl _ clear (compact_source_loop ..)
    ((compact_source_loop ..).union comp)
    ⟨K.curve z.1.2,Or.inr ⟨0,by simp,by simp [edge]⟩⟩
    (disjoint_union_right.mpr ⟨cut.disjointLoops,clear.mono_left inside⟩)
  rw [empty]; simp

end
end Trefoil.Nondevelopable.WallData
