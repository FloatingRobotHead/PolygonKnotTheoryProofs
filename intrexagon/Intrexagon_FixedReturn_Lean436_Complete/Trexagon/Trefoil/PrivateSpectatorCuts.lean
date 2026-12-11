import TrexagonCompat
import Trefoil.PrivateChordSections
import NondevelopableBoxIntervals

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t}
local notation "S" => Site (K:=K) (a:=a) (d:=t)
variable {L U : ℝ} {O : Site (K:=K) (a:=a) (d:=t) → Set Space} (B : F.SimultaneousBoxes L U O)

noncomputable def spectatorEnds (i j : S) (z : Marks) : Space × Space :=
  if F.x j.val < F.x i.val then (K.curve z.1.1,K.curve z.1.2) else
    (K.curve z.2.1,K.curve z.2.2)

noncomputable def SimultaneousBoxes.rawMarks (i : S) (h : ℝ) : Marks :=
  ((a,B.cuts i h 1-h),(B.cuts i h 1+h,B.cuts i h 0))

private theorem ends_continuous (i j : S) : Continuous (spectatorEnds (F:=F) i j) := by
  have c := (K.analytic.contDiff (n:=1)).continuous
  unfold spectatorEnds
  split <;> fun_prop

theorem SimultaneousBoxes.rawMarks_tendsto (i : S) :
    Tendsto (B.rawMarks i) (𝓝[>] (0:ℝ)) (𝓝 ((a,i.val),(i.val,t))) := by
  have lim := (B.derivative i i.property).continuousAt.tendsto
  rw [B.zero _ i.property] at lim
  have proj (j : Fin 3) := ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) j).continuous.tendsto _).comp lim
  have mid : Tendsto (fun h => B.cuts i h 1) (𝓝 0) (𝓝 i.val) := proj 1
  have last : Tendsto (fun h => B.cuts i h 0) (𝓝 0) (𝓝 t) := proj 0
  have h : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) := tendsto_id
  have both := ((tendsto_const_nhds (x:=a)).prodMk_nhds (mid.sub h)).prodMk_nhds
    ((mid.add h).prodMk_nhds last)
  simpa [SimultaneousBoxes.rawMarks] using! both.mono_left nhdsWithin_le_nhds

theorem SimultaneousBoxes.private_spectator_sections (i : S) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (B.rawMarks i h), ∀ j : S, j≠i →
      Nonempty ((B.data j).ChordAt (spectatorEnds (F:=F) i j z) (F.color i)) := by
  classical
  letI : Fintype S := Fintype.ofEquiv _ F.ordered_sites.some.returned
  simp_rw [eventually_all (ι := S)]
  intro j
  by_cases same : j=i
  · exact Eventually.of_forall (fun _ => Eventually.of_forall (fun _ ne => (ne same).elim))
  have ne : i.val≠j.val := fun eq => same (Subtype.ext eq.symm)
  obtain ⟨M,box,_,first⟩ := B.accessible j i i.property ne
  have endL : ∀ᶠ h in 𝓝[>] (0:ℝ), ((B.data j).model.first 0).re < (M.second h 0).re := by
    apply (tendsto_const_nhds.eventually_lt ((Complex.continuous_re.tendsto _).comp
      ((M.second_limit 0).mono_left nhdsWithin_le_nhds)) ?_)
    simpa using! (B.data j).model.first_left
  have endR : ∀ᶠ h in 𝓝[>] (0:ℝ), (M.second h 1).re < ((B.data j).model.first 1).re := by
    apply (((Complex.continuous_re.tendsto _).comp ((M.second_limit 1).mono_left nhdsWithin_le_nhds)).eventually_lt
      tendsto_const_nhds ?_)
    simpa using! (B.data j).model.first_right
  filter_upwards [M.chord_eq,M.fraction_inside,M.second_inside,M.slit,endL,endR] with h marks fraction small slit hl hr
  let e := spectatorEnds (F:=F) i j (B.rawMarks i h)
  have endpoints : e = (F.privateReturnStart B.cuts i j h,F.privateReturnEnd B.cuts i j h) := by
    dsimp [e,spectatorEnds,privateReturnStart,privateReturnEnd,SimultaneousBoxes.rawMarks]
    split <;> rfl
  have stay := chordAt_persists (B.data j) (e:=e) (q:=M.second h) (f:=M.fraction h) (F.color i)
    (fun v => by simpa only [endpoints,←box] using! marks v) fraction small
    (by simpa only [Complex.sub_re,sub_pos] using! hl) (by simpa only [Complex.sub_re,sub_neg] using! hr)
    (fun v => first ▸ slit v)
  exact (((ends_continuous i j).tendsto (B.rawMarks i h)).eventually stay).mono (fun _ prop _ => prop)

theorem SimultaneousBoxes.good_cuts_with_spectator_sections (i : S) (np : ¬LiesInPlane K) :
    ∃ᶠ z : Marks in 𝓝 ((a,i.val),(i.val,t)), (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
      ∀ j : S, j≠i → Nonempty ((B.data j).ChordAt (spectatorEnds (F:=F) i j z) (F.color i)) := by
  rw [Filter.Frequently]
  intro avoid
  have visit := (B.rawMarks_tendsto i).eventually avoid.eventually_nhds
  obtain ⟨h,raw,sections,ruledout⟩ := ((B.geometry i i.property).and
    ((B.private_spectator_sections i).and visit)).exists
  obtain ⟨al,li,ir,rb,span,inside,cross,ind⟩ := raw
  have many := private_cuts_accumulate np al (li.trans ir) rb span
    (by norm_num : (1/2:ℝ)∈Ioo 0 1) inside cross ind
  obtain ⟨z,good,rest,deny⟩ := (many.and_eventually (sections.and ruledout)).exists
  exact deny ⟨good,rest⟩

end
end Trefoil.Nondevelopable.WallData
