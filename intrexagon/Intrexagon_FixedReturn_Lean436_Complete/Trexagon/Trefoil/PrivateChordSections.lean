import TrexagonCompat
import Trefoil.BufferedCubeLabels
import NondevelopableComparisonPersistence

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing
open scoped Topology
open private chord_coord from NondevelopableComparisonSpatial
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t}
variable {j R : ℝ} {hj : j∈physicalSites K a t}
variable {A B : ℝ → Space} {bit : ℝ → Bool} {side : Filter ℝ}
variable (D : F.ChartedResolution j R hj A B bit side)

private theorem station_edge (X Y : Space) (u : ℝ) :
    (D.model.box.symm (edge X Y u)).1 =
      (D.model.box.symm X).1 + u*((D.model.box.symm Y).1-(D.model.box.symm X).1) := by
  rw [D.chart]
  simp only [Homeomorph.symm_symm,RulingFrame.comparisonChart_apply,chord_coord]
  ring

noncomputable def ChartedResolution.fractionAt (e : Space × Space) (v : Time) : ℝ :=
  ((v:ℝ)-(D.model.box.symm e.1).1)/((D.model.box.symm e.2).1-(D.model.box.symm e.1).1)

private theorem station_gap {e : Space × Space} {f : C(Time,ℝ)} {q : C(Time,ℂ)}
    (marks : ∀ v : Time, D.model.box (v.val,q v)=edge e.1 e.2 (f v)) :
    (D.model.box.symm e.2).1-(D.model.box.symm e.1).1≠0 := by
  intro eq
  have atv (v : Time) : (v:ℝ)=(D.model.box.symm e.1).1 := by
    have h := congrArg (fun x : Space => (D.model.box.symm x).1) (marks v)
    simpa only [Homeomorph.symm_apply_apply,station_edge D,eq,mul_zero,add_zero] using! h
  have h₀ := atv 0
  have h₁ := atv 1
  norm_num at h₀ h₁
  linarith

private theorem chart_at_fraction (e : Space × Space)
    (gap : (D.model.box.symm e.2).1-(D.model.box.symm e.1).1 ≠ 0) (v : Time) :
    (D.model.box.symm (edge e.1 e.2 (D.fractionAt e v))).1=v.val := by
  rw [station_edge]
  unfold ChartedResolution.fractionAt
  field_simp <;> ring

private noncomputable def cutScreen (e : Space × Space) : C(Time,ℂ) where
  toFun v := (D.model.box.symm (edge e.1 e.2 (D.fractionAt e v))).2
  continuous_toFun := by
    unfold ChartedResolution.fractionAt edge
    fun_prop

structure ChartedResolution.ChordAt (e : Space × Space) (b : Bool) where
  screen : C(Time,ℂ)
  inside : ∀ v, ‖screen v‖<1
  fraction : ∀ v, D.fractionAt e v∈Ioo 0 1
  marks : ∀ v : Time, D.model.box (v.val,screen v)=edge e.1 e.2 (D.fractionAt e v)
  trace : (edge e.1 e.2 '' Icc (0:ℝ) 1) ∩ F.solidBox D =
    range (fun v : Time => D.model.box (v.val,screen v))
  crossing : Tangle.Relative D.model.first screen
    (elbow (D.model.first 0) 0 (D.model.first 1)) (elbow (screen 0) (turnMark b) (screen 1)) {0,1}

theorem chordAt_persists {e : Space × Space} {f : C(Time,ℝ)} {q : C(Time,ℂ)} (b : Bool)
    (marks : ∀ v : Time, D.model.box (v.val,q v)=edge e.1 e.2 (f v))
    (fraction : ∀ v, f v∈Ioo 0 1) (inside : ∀ v, ‖q v‖<1)
    (left : 0<(q 0-D.model.first 0).re) (right : (q 1-D.model.first 1).re<0)
    (slit : ∀ v, sideRotation b*(q v-D.model.first v)∈Complex.slitPlane) :
    ∀ᶠ e' in 𝓝 e, Nonempty (D.ChordAt e' b) := by
  let dom := {k : Space × Space | (D.model.box.symm k.2).1-(D.model.box.symm k.1).1≠0}
  have op : IsOpen dom := isOpen_ne_fun (by fun_prop) continuous_const
  let e₀ : dom := ⟨e,station_gap D marks⟩
  let frac (z : dom × Time) := D.fractionAt z.1.val z.2
  have cf : Continuous frac := by
    unfold frac ChartedResolution.fractionAt
    fun_prop (disch := exact fun x => x.1.property)
  let surf (z : dom × Time) := (D.model.box.symm
    (edge z.1.val.1 z.1.val.2 (frac z))).2
  have cs : Continuous surf := by
    unfold surf edge
    fun_prop
  have eqf (v : Time) : frac (e₀,v)=f v := by
    have atv := congrArg (fun x : Space => (D.model.box.symm x).1) (marks v)
    simp only [Homeomorph.symm_apply_apply,station_edge D] at atv
    change ((v:ℝ)-_)/_=_
    apply (div_eq_iff (station_gap D marks)).mpr
    linarith
  have eqs (v : Time) : surf (e₀,v)=q v := by
    change (D.model.box.symm (edge e.1 e.2 (frac (e₀,v)))).2=q v
    rw [eqf,←marks,Homeomorph.symm_apply_apply]
  have inF := compact_open_condition frac cf isOpen_Ioo (z:=e₀) (fun v => eqf v ▸ fraction v)
  have inS := compact_open_condition surf cs isOpen_ball (z:=e₀)
    (fun v => by rw [eqs]; exact mem_ball_zero_iff.mpr (inside v))
  have cut := compact_open_condition
    (fun z : dom × Time => sideRotation b*(surf z-D.model.first z.2))
    (continuous_const.mul (cs.sub (D.model.first.continuous.comp continuous_snd))) Complex.isOpen_slitPlane
    (z:=e₀) (fun v => by change sideRotation b*(surf (e₀,v)-D.model.first v)∈_; rw [eqs]; exact slit v)
  have endcont (v : Time) : Continuous (fun k : dom => (surf (k,v)-D.model.first v).re) :=
    Complex.continuous_re.comp ((cs.comp (continuous_id.prodMk continuous_const)).sub continuous_const)
  have ln := continuousAt_const.eventually_lt (endcont 0).continuousAt
    (show 0<(surf (e₀,0)-D.model.first 0).re by rw [eqs]; exact left)
  have rn := (endcont 1).continuousAt.eventually_lt continuousAt_const
    (show (surf (e₀,1)-D.model.first 1).re<0 by rw [eqs]; exact right)
  have result : ∀ᶠ k : dom in 𝓝 e₀, Nonempty (D.ChordAt k.val b) := by
    filter_upwards [inF,inS,cut,ln,rn] with k hf hs hc hl hr
    let Q := cutScreen D k.val
    have small (v : Time) : ‖Q v‖<1 := mem_ball_zero_iff.mp (hs v)
    have matchQ (v : Time) : D.model.box (v.val,Q v)=edge k.val.1 k.val.2 (D.fractionAt k.val v) := by
      apply D.model.box.symm.injective
      rw [Homeomorph.symm_apply_apply]
      exact Prod.ext (chart_at_fraction D k k.property v).symm rfl
    refine ⟨⟨Q,small,hf,matchQ,?_,crossing_with_actual_ends _ _ b
      (fun v => ⟨D.model.source_inside v,small v⟩) hl hr (fun v => height_test_of_on_slit (hc v))⟩⟩
    let f' : C(Time,ℝ) := ⟨fun v => D.fractionAt k v, cf.comp (continuous_const.prodMk continuous_id)⟩
    apply graph_exhausts_solid_trace D.model.box f' Q _ univ matchQ
      (fun v => ⟨Ioo_subset_Icc_self (hf v),mem_univ _⟩)
      (fun v => (small v).le) (fun _ _ _ => mem_univ _)
    intro x _ y _ h
    simp only [station_edge D,add_right_inj] at h
    exact mul_right_cancel₀ k.property h
  rw [←op.nhdsWithin_eq e₀.property]
  change ∀ᶠ k in 𝓝[dom] (e₀ : Space × Space), Nonempty (D.ChordAt k b)
  rw [←map_nhds_subtype_val e₀]
  exact result

end
end Trefoil.Nondevelopable.WallData
