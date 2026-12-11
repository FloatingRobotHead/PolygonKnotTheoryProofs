import TrexagonCompat
import Trefoil.StationaryCubeCompletion
import NondevelopableComparisonPersistence

namespace Trefoil.OneHole.Extraction.SourceBumps
open Set Filter Metric Topology
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {n : ℕ} (D : SourceBumps K a t n)

private noncomputable def offset (d : ℝ) (v : Time) : ℝ := d*(2*(v:ℝ)-1)

private noncomputable def parameters (j : Fin n) (d h : ℝ) (z : Time × Time) : Space :=
  !₂[(D.chart j).fraction t-(1-(z.2:ℝ))*offset d z.1,
     D.site j+(z.2:ℝ)*offset d z.1,(z.2:ℝ)*h]

noncomputable def switchBand (j : Fin n) (d h : ℝ) (z : Time × Time) : Space :=
  D.switchGap j 0 (D.parameters j d h z) + K.curve (D.site j)

private theorem parameters_continuous (j : Fin n) :
    Continuous (fun z : (ℝ × ℝ) × (Time × Time) =>
      D.parameters j z.1.1 z.1.2 z.2) := by
  unfold parameters offset
  apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  fin_cases k
  · change Continuous (fun z : (ℝ × ℝ) × (Time × Time) => (D.chart j).fraction t - (1-(z.2.2:ℝ))*(z.1.1*(2*(z.2.1:ℝ)-1)))
    fun_prop
  · change Continuous (fun z : (ℝ × ℝ) × (Time × Time) => D.site j+(z.2.2:ℝ)*(z.1.1*(2*(z.2.1:ℝ)-1)))
    fun_prop
  · change Continuous (fun z : (ℝ × ℝ) × (Time × Time) => (z.2.2:ℝ)*z.1.2)
    fun_prop

private theorem parameters_injective (j : Fin n) {d h : ℝ} (dp : 0<d) (hn : h≠0) :
    Function.Injective (D.parameters j d h) := by
  intro z w eq
  have h0 := congrArg (fun x : Space => x 0) eq
  have h1 := congrArg (fun x : Space => x 1) eq
  have h2 := congrArg (fun x : Space => x 2) eq
  change (z.2:ℝ)*h=(w.2:ℝ)*h at h2
  have second := mul_right_cancel₀ hn h2
  change (D.chart j).fraction t-(1-(z.2:ℝ))*offset d z.1 =
    (D.chart j).fraction t-(1-(w.2:ℝ))*offset d w.1 at h0
  change D.site j+(z.2:ℝ)*offset d z.1 = D.site j+(w.2:ℝ)*offset d w.1 at h1
  have equal : offset d z.1=offset d w.1 := by linarith [h0,h1]
  have first := mul_left_cancel₀ dp.ne' equal
  exact Prod.ext (Subtype.ext (by linarith)) (Subtype.ext second)

theorem small_switch_bands (j : Fin n) :
    ∃ ε>0, ∀ d∈Ioo (0:ℝ) ε, ∀ h : ℝ, |h|<ε → h≠0 →
      IsEmbedding (D.switchBand j d h) ∧ range (D.switchBand j d h) ⊆ D.room j ∧
      (∀ k, k≠j → Disjoint (range (D.switchBand j d h)) (closure (D.room k))) ∧
      ∀ (v : Time) (spectators : Fin n → ℝ),
        let s := d*(2*(v:ℝ)-1)
        D.site j+s∈Ioo a t ∧ (D.chart j).fraction t+s∈Ioo (0:ℝ) 1 ∧
        D.switchBand j d h (v,0)=edge (K.curve a) (K.curve t) ((D.chart j).fraction t+s) ∧
        D.switchBand j d h (v,1)=D.bent (Function.update spectators j h) (D.site j+s) := by
  obtain ⟨_,_,e,center,_,zero,formula⟩ := D.switch_gap_coordinates j 0
  let p : Space := !₂[(D.chart j).fraction t,D.site j,0]
  let P := K.curve (D.site j)
  let f := (D.chart j).fraction t
  have chartHit := (D.chart j).contacts.self_of_nhds
  rw [(D.chart j).source_at,(D.chart j).height_at,zero_smul,add_zero] at chartHit
  have atChord : P=edge (K.curve a) (K.curve t) f := chartHit.2.2.1
  have frac : f∈Ioo (0:ℝ) 1 := chartHit.2.1
  have centerRoom : P∈D.room j := D.source_room (mem_ball_self (D.bump j).rOut_pos)
  have near : ∀ᶠ x in 𝓝 p, x∈e.source ∧ e x+P∈D.room j := by
    have cont := (e.continuousAt center).add (continuousAt_const (y:=P))
    have atRoom : e p+P∈D.room j := by rw [show e p=0 from zero,zero_add]; exact centerRoom
    exact Filter.Eventually.and (e.open_source.mem_nhds center) (cont.eventually ((D.openRoom j).mem_nhds atRoom))
  obtain ⟨U,sub,ou,pm⟩ := _root_.mem_nhds_iff.mp near
  have small := Nondevelopable.compact_open_condition _ (D.parameters_continuous j) ou
    (z:=((0:ℝ),0)) (fun v => by simpa [parameters,offset,p] using! pm)
  obtain ⟨δ,δp,box⟩ := Metric.mem_nhds_iff.mp small
  let ε := min δ (min (D.bump j).rIn (min f (1-f)))
  have ep : 0<ε := lt_min δp (lt_min (D.bump j).rIn_pos (lt_min frac.1 (sub_pos.mpr frac.2)))
  refine ⟨ε,ep,?_⟩
  intro d hd h hh hn
  have dδ := hd.2.trans_le (min_le_left .. : ε≤δ)
  have hδ := hh.trans_le (min_le_left .. : ε≤δ)
  have smallDH : (d,h)∈ball ((0:ℝ),0) δ := by
    rw [← ball_prod_same]; simpa [mem_ball,Real.dist_eq,abs_of_pos hd.1] using! And.intro dδ hδ
  have inChart (v) := sub (box smallDH v)
  let g := D.parameters j d h
  have gc : Continuous g := by
    have ht : Continuous (fun v : Time × Time => ((d,h),v)) := continuous_const.prodMk continuous_id
    have hc := (D.parameters_continuous j).comp ht
    exact hc
  have image_eq (v) : D.switchBand j d h v=e (g v)+P := by rw [formula]; rfl
  have cont : Continuous (D.switchBand j d h) := by
    rw [funext image_eq]
    exact (e.continuousOn.comp_continuous gc (fun v => (inChart v).1)).add continuous_const
  have inj : Function.Injective (D.switchBand j d h) := by
    intro v w eq
    rw [image_eq,image_eq] at eq
    exact D.parameters_injective j hd.1 hn (e.injOn (inChart v).1 (inChart w).1 (add_right_cancel eq))
  have inside : range (D.switchBand j d h) ⊆ D.room j := by
    rintro _ ⟨v,rfl⟩
    rw [image_eq]; exact (inChart v).2
  refine ⟨(cont.isClosedEmbedding inj).isEmbedding,inside,?_,?_⟩
  · intro k ne
    exact ((D.disjoint ne.symm).closure_right (D.openRoom j)).mono_left inside
  intro v spectators
  let s := offset d v
  have vb := v.property
  have sd : |s|≤d := by
    dsimp only [s,offset]
    rw [abs_mul,abs_of_pos hd.1]
    exact mul_le_of_le_one_right hd.1.le (abs_le.mpr ⟨by linarith [vb.1],by linarith [vb.2]⟩)
  have bounds := abs_le.mp sd
  have di := hd.2.trans_le ((min_le_right ..).trans (min_le_left ..) : ε≤(D.bump j).rIn)
  have df := hd.2.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)) : ε≤f)
  have df' := hd.2.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)) : ε≤1-f)
  have inner : D.site j+s∈ball (D.site j) (D.bump j).rIn := by
    rw [Real.ball_eq_Ioo]; constructor <;> linarith [bounds.1,bounds.2]
  have outer := ball_subset_ball (D.bump j).rIn_lt_rOut.le inner
  have cIn : D.site j∈ball (D.site j) (D.bump j).rOut := mem_ball_self (D.bump j).rOut_pos
  dsimp only
  refine ⟨(D.localizes j outer).2,⟨show 0<f+s by linarith only [df,bounds.1],show f+s<1 by linarith only [df',bounds.2]⟩,?_,?_⟩
  · change D.bent (Function.update 0 j (0*h)) (D.site j+0*s) -
      edge (K.curve a) (K.curve t) (f-(1-0)*s)+P=_
    rw [zero_mul,zero_mul,add_zero,sub_zero,one_mul,D.bent_on _ cIn,Function.update_self,
      zero_mul,zero_smul,add_zero]
    change P-edge (K.curve a) (K.curve t) (f-s)+P=edge (K.curve a) (K.curve t) (f+s)
    rw [atChord]; unfold edge; module
  · change D.bent (Function.update 0 j (1*h)) (D.site j+1*s) -
      edge (K.curve a) (K.curve t) (f-(1-1)*s)+P=D.bent _ (D.site j+s)
    rw [one_mul,one_mul,sub_self,zero_mul,sub_zero,←atChord,sub_add_cancel,
      D.bent_on _ outer,D.bent_on _ outer,Function.update_self,Function.update_self]

end
end Trefoil.OneHole.Extraction.SourceBumps
