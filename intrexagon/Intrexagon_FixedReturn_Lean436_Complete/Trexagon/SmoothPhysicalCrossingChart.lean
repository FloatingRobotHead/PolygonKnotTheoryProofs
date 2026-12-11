import TrexagonCompat
import CentralAffineCrossingHelpers
import PhysicalFiberLinear

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
open private Frame crossingCoordinates on_secant on_return front_affine
  coordinates_family precompose_chart from Trefoil.PhysicalCrossingChart

set_option maxHeartbeats 1600000 in

theorem actual_chord_tangles_smooth_at_with_fixed_normal (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∃ n : Space, ∀ (s z y : ℝ), (chart s).symm (z,⟨0,y⟩)=(chart s).symm (z,0)+y • n) ∧
      (∀ s, ContDiff ℝ 1 (chart s) ∧ ContDiff ℝ 1 (chart s).symm) ∧
      (∀ (s z : ℝ), chart s (edge (K.curve l) (K.curve r)
        (v₀+shift s+e*(1-2*z))) = (z,0)) ∧
      (∀ (s z : ℝ) (y : ℂ) (u : ℝ), (chart s).symm (z,u • y)=
        edge ((chart s).symm (z,0)) ((chart s).symm (z,y)) u) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := v₀+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      (∀ x y t, chart b (edge x y t) = (1-t) • chart b x+t • chart b y) ∧
      (∃ linear : ℝ → ((ℝ × ℂ) ≃L[ℝ] Space),
        Continuous (fun p : ℝ × (ℝ × ℂ) => linear p.1 p.2) ∧
        Continuous (fun p : ℝ × Space => (linear p.1).symm p.2) ∧
        ∀ (s z : ℝ) (y : ℂ),
        (chart s).symm (z,y)=(chart s).symm (1/2,0)+
          linear s (z-1/2,meridianShear (2*k s*(1-2*z)) y)) := by
  let vec : Fin 3 → Space := ![deriv K.curve b, K.curve r-K.curve l,K.curve b-K.curve a]
  let B : Module.Basis (Fin 3) ℝ Space := basisOfLinearIndependentOfCardEqFinrank independent
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
  have bV : (B : Fin 3 → Space) = vec := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let F : Space ≃L[ℝ] Frame := B.equivFunL
  have coord (i j : Fin 3) : F (vec i) j = if i=j then 1 else 0 := by
    rw [←bV]
    change B.repr (B i) j = _
    simp [Finsupp.single_apply]
  let R (s : ℝ) := K.curve s - K.curve a
  let c (i : Fin 3) : C(ℝ,ℝ) := ⟨fun s => F (R s) i,by
    have ck : Continuous K.curve := (K.analytic.contDiff (n := 1)).continuous
    dsimp [R]; fun_prop⟩
  have cb (i : Fin 3) : c i b = if (2:Fin 3)=i then 1 else 0 := coord 2 i
  let g : C(ℝ,ℝ) := ⟨fun s => max (c 2 s) (1/2),by fun_prop⟩
  have gp s : 0 < g s := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right ..)
  have gb : g b = 1 := by norm_num [g,cb]
  let ratio (i : Fin 3) : C(ℝ,ℝ) := ⟨fun s => c i s/g s,(c i).continuous.div g.continuous (fun s => (gp s).ne')⟩
  let d := ratio 0
  let j := ratio 1
  let k : C(ℝ,ℝ) := ⟨fun s => w*d s,by fun_prop⟩
  let shift : C(ℝ,ℝ) := ⟨fun s => w*j s,by fun_prop⟩
  have kb : k b = 0 := by simp [k,d,ratio,cb]
  have sb : shift b = 0 := by simp [shift,j,ratio,cb]
  let room := min v₀ (1-v₀)
  have posroom : 0 < room := lt_min hv₀.1 (sub_pos.mpr hv₀.2)
  let e := min w (min (1-w) room) / 8
  have he : 0 < e := div_pos (lt_min hw.1 (lt_min (sub_pos.mpr hw.2) posroom)) (by norm_num)
  have ew : e < w := by dsimp [e]; linarith [min_le_left w (min (1-w) room),hw.1]
  have et : w+e < 1 := by
    have H := (min_le_right w (min (1-w) room)).trans (min_le_left ..)
    dsimp [e]; linarith [hw.2]
  have es : e < room/4 := by
    have H := (min_le_right w (min (1-w) room)).trans (min_le_right ..)
    dsimp [e]; linarith
  have roomL : room ≤ v₀ := min_le_left ..
  have roomR : room ≤ 1-v₀ := min_le_right ..
  let O := edge (K.curve l) (K.curve r) v₀
  let origin : Space ≃ₜ Frame := (Homeomorph.subRight O).trans F.toHomeomorph
  let chart (s : ℝ) : Space ≃ₜ ℝ × ℂ := origin.trans (crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne')
  have cf := coordinates_family e he.ne' d j k shift
  have family := precompose_chart (Y := Space) (Z := Frame) (T := ℝ × ℂ) origin (fun s : ℝ => crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne') cf.1 cf.2
  have originSmooth : ContDiff ℝ 1 origin ∧ ContDiff ℝ 1 origin.symm := by
    constructor
    · change ContDiff ℝ 1 (fun x : Space => F (x-O))
      exact F.contDiff.comp (contDiff_id.sub contDiff_const)
    · change ContDiff ℝ 1 (fun x : Frame => F.symm x+O)
      exact F.symm.contDiff.add contDiff_const
  have smooth : ∀ s, ContDiff ℝ 1 (chart s) ∧ ContDiff ℝ 1 (chart s).symm := by
    intro s
    have hc := crossingCoordinates_smooth e (d s) (j s) (k s) (shift s) he.ne'
    exact ⟨hc.1.comp originSmooth.1,originSmooth.2.comp hc.2⟩
  have axis (s z : ℝ) : chart s (edge (K.curve l) (K.curve r)
      (v₀+shift s+e*(1-2*z))) = (z,0) := by
    have delta : edge (K.curve l) (K.curve r) (v₀+shift s+e*(1-2*z)) - O =
        (shift s+e*(1-2*z)) • vec 1 := by
      dsimp [O,vec,edge]; module
    have frame : origin (edge (K.curve l) (K.curve r) (v₀+shift s+e*(1-2*z))) =
        ![0,shift s+e*(1-2*z),0] := by
      change F (edge (K.curve l) (K.curve r) (v₀+shift s+e*(1-2*z))-O) = _
      rw [delta,map_smul]
      ext n; fin_cases n <;> simp [Pi.smul_apply,coord,smul_eq_mul]
    change crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne'
      (origin (edge (K.curve l) (K.curve r) (v₀+shift s+e*(1-2*z)))) = _
    rw [frame]
    apply Prod.ext
    · change (1-(shift s+e*(1-2*z)-(j s)*0+0-shift s)/e)/2=z
      field_simp <;> ring
    · apply Complex.ext <;> simp [crossingCoordinates]
  have width (s z : ℝ) (y : ℂ) (u : ℝ) : (chart s).symm (z,u • y)=
      edge ((chart s).symm (z,0)) ((chart s).symm (z,y)) u := by
    change F.symm ((crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne').symm (z,u • y))+O=
      (1-u) • (F.symm ((crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne').symm (z,0))+O)+
        u • (F.symm ((crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne').symm (z,y))+O)
    rw [crossingCoordinates_inverse_fiber,map_add,map_smul,map_smul]
    module
  let linear (s : ℝ) : (ℝ × ℂ) ≃L[ℝ] Space :=
    (crossingCoordinateLinear e (d s) (j s) he.ne').trans F.symm
  have linearContinuous := crossingCoordinateLinear_family e he.ne' d j
  have linearForward : Continuous (fun p : ℝ × (ℝ × ℂ) => linear p.1 p.2) := by
    have hc := F.symm.continuous.comp linearContinuous.1
    exact hc
  have linearInverse : Continuous (fun p : ℝ × Space => (linear p.1).symm p.2) := by
    have ht : Continuous (fun p : ℝ × Space => (p.1,F p.2)) :=
      continuous_fst.prodMk (F.continuous.comp continuous_snd)
    have hc := linearContinuous.2.comp ht
    exact hc
  have linearForm (s z : ℝ) (y : ℂ) : (chart s).symm (z,y)=
      (chart s).symm (1/2,0)+linear s (z-1/2,meridianShear (2*k s*(1-2*z)) y) := by
    change F.symm ((crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne').symm (z,y))+O=
      (F.symm ((crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne').symm (1/2,0))+O)+
        F.symm (crossingCoordinateLinear e (d s) (j s) he.ne'
          (z-1/2,meridianShear (2*k s*(1-2*z)) y))
    rw [crossingCoordinates_inverse_normal_form,map_add]
    abel
  have normal : ∃ n : Space, ∀ (s z y : ℝ),
      (chart s).symm (z,⟨0,y⟩)=(chart s).symm (z,0)+y • n := by
    refine ⟨F.symm ![1,0,0],?_⟩
    intro s z y
    let h := crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne'
    have delta : h.symm (z,⟨0,y⟩)=h.symm (z,0)+y • ![1,0,0] := by
      ext i; fin_cases i <;> simp [h,crossingCoordinates]
    change F.symm (h.symm (z,⟨0,y⟩))+O=F.symm (h.symm (z,0))+O+y • F.symm ![1,0,0]
    rw [delta,map_add,map_smul]; abel
  refine ⟨chart,e,shift,g,k,he,sb,gb,kb,family.1,family.2,normal,smooth,axis,width,?_,?_,?_,?_,linear,linearForward,linearInverse,linearForm⟩
  · intro s x y v
    have lin : origin (edge x y v) = (1-v) • origin x+v • origin y := by
      change F (edge x y v-O) = (1-v) • F (x-O)+v • F (y-O)
      rw [←map_smul,←map_smul,←map_add]
      apply congrArg F
      dsimp [edge]; module
    exact (congrArg (fun f : Frame => (crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne' f).1) lin).trans
      (front_affine _ _ _ _ _ _ _ _ _)
  · have first := (c 2).continuous.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (show c 2 b ∈ Ioi (1/2:ℝ) by norm_num [cb]))
    have enough := g.continuous.continuousAt.eventually
      (isOpen_Ioi.mem_nhds (show g b ∈ Ioi (w+e) by rwa [gb]))
    have small := shift.continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show shift b ∈ Ioo (-(room/4):ℝ) (room/4) by rw [sb]; constructor <;> linarith))
    filter_upwards [first,enough,small] with s G H Sh
    have actual : g s = c 2 s := max_eq_left G.le
    intro z
    let u := e*(1-2*(z:ℝ))
    let i := v₀+shift s+u
    let v := (w+u)/g s
    have lo : -e ≤ u := by dsimp [u]; nlinarith [mul_nonneg he.le (sub_nonneg.mpr z.property.2)]
    have hi : u ≤ e := by dsimp [u]; nlinarith [mul_nonneg he.le z.property.1]
    have vi : 0 < v := div_pos (by linarith) (gp s)
    have vh : v < 1 := (div_lt_one (gp s)).mpr (by linarith)
    refine ⟨⟨by change 0 < i; dsimp [i]; linarith [Sh.1],
      by change i < 1; dsimp [i]; linarith [Sh.2]⟩,⟨vi,vh⟩,?_,?_⟩
    · have delta : edge (K.curve l) (K.curve r) i - O = (shift s+u) • vec 1 := by
        dsimp [O,vec,i,edge]; module
      have frame : origin (edge (K.curve l) (K.curve r) i) = ![0,shift s+u,0] := by
        change F (edge (K.curve l) (K.curve r) i-O) = _
        rw [delta,map_smul]
        ext n; fin_cases n <;> simp [Pi.smul_apply,coord,smul_eq_mul]
      exact (congrArg (crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne') frame).trans
        (on_secant he.ne' (d s) (j s) (k s) (shift s) z)
    · have delta : edge (K.curve a) (K.curve s) v - O = v • R s - w • vec 2 := by
        change edge (K.curve a) (K.curve s) v - edge (K.curve l) (K.curve r) v₀ = _
        rw [hit]; dsimp [R,vec,edge]; module
      have frame : origin (edge (K.curve a) (K.curve s) v) =
          ![v*c 0 s,v*c 1 s,u] := by
        change F (edge (K.curve a) (K.curve s) v-O) = _
        rw [delta,map_sub,map_smul,map_smul]
        ext n; fin_cases n <;> simp [Pi.smul_apply,coord,smul_eq_mul,c]
        change v*c 2 s-w=u
        rw [←actual]; dsimp [v]; field_simp [(gp s).ne'] <;> ring
      have sideways : v*c 1 s-j s*u+u-shift s=u := by
        change (w+u)/g s*c 1 s-(c 1 s/g s)*u+u-w*(c 1 s/g s)=u
        ring
      have normal : v*c 0 s-d s*u=k s := by
        change (w+u)/g s*c 0 s-(c 0 s/g s)*u=w*(c 0 s/g s)
        ring
      exact (congrArg (crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne') frame).trans
        (on_return he.ne' (d s) (j s) (k s) (shift s) _ _ u z sideways normal rfl)
  · let N := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp F.toContinuousLinearMap
    have der : HasDerivAt (fun s => c 0 s) 1 b := by
      have D := N.hasFDerivAt.comp_hasDerivAt b ((K.analytic b trivial).differentiableAt.hasDerivAt.sub_const (K.curve a))
      have n : N (deriv K.curve b) = 1 := by simpa using! coord 0 0
      rw [n] at D; exact D
    have slopes := (hasDerivAt_iff_tendsto_slope.mp der).eventually
      (isOpen_Ioi.mem_nhds (show (1:ℝ) ∈ Ioi (0:ℝ) by norm_num))
    have small := k.continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show k b ∈ Ioo (-(1/4):ℝ) (1/4) by norm_num [kb]))
    filter_upwards [slopes,nhdsWithin_le_nhds small] with s hs near
    have pos : 0 < (s-b)⁻¹*(c 0 s) := by
      simpa [slope_def_module,cb,smul_eq_mul] using! hs
    rcases mul_pos_iff.mp pos with h|h
    · have ts : b < s := sub_pos.mp (inv_pos.mp h.1)
      have ks : 0 < k s := mul_pos hw.1 (div_pos h.2 (gp s))
      refine ⟨iff_of_true ks ts,ks.ne',?_⟩
      simpa [ts,ks] using! crossing_strand_model (abs_lt.mpr near) ks.ne'
    · have ts : s < b := sub_neg.mp (inv_lt_zero.mp h.1)
      have ks : k s < 0 := mul_neg_of_pos_of_neg hw.1 (div_neg_of_neg_of_pos h.2 (gp s))
      refine ⟨iff_of_false (not_lt_of_ge ks.le) (not_lt_of_ge ts.le),ks.ne,?_⟩
      simpa [not_lt_of_ge ts.le,not_lt_of_ge ks.le] using! crossing_strand_model (abs_lt.mpr near) ks.ne

  · intro x y t
    have lin : origin (edge x y t) = (1-t) • origin x+t • origin y := by
      change F (edge x y t-O) = (1-t) • F (x-O)+t • F (y-O)
      rw [←map_smul,←map_smul,←map_add]
      apply congrArg F
      dsimp [edge]; module
    change crossingCoordinates e (d b) (j b) (k b) (shift b) he.ne'
        (origin (edge x y t)) =
      (1-t) • crossingCoordinates e (d b) (j b) (k b) (shift b) he.ne' (origin x) +
        t • crossingCoordinates e (d b) (j b) (k b) (shift b) he.ne' (origin y)
    rw [kb,lin]
    exact crossingCoordinates_affine_zero e (d b) (j b) (shift b) he.ne' _ _ t

theorem actual_chord_tangles_smooth_at (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∀ s, ContDiff ℝ 1 (chart s) ∧ ContDiff ℝ 1 (chart s).symm) ∧
      (∀ (s z : ℝ), chart s (edge (K.curve l) (K.curve r)
        (v₀+shift s+e*(1-2*z))) = (z,0)) ∧
      (∀ (s z : ℝ) (y : ℂ) (u : ℝ), (chart s).symm (z,u • y)=
        edge ((chart s).symm (z,0)) ((chart s).symm (z,y)) u) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := v₀+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) ∧
      (∀ x y t, chart b (edge x y t) = (1-t) • chart b x+t • chart b y) ∧
      (∃ linear : ℝ → ((ℝ × ℂ) ≃L[ℝ] Space),
        Continuous (fun p : ℝ × (ℝ × ℂ) => linear p.1 p.2) ∧
        Continuous (fun p : ℝ × Space => (linear p.1).symm p.2) ∧
        ∀ (s z : ℝ) (y : ℂ),
        (chart s).symm (z,y)=(chart s).symm (1/2,0)+
          linear s (z-1/2,meridianShear (2*k s*(1-2*z)) y)) := by
  obtain ⟨chart,e,shift,g,k,ep,sb,gb,kb,cf,ci,_,rest⟩ :=
    actual_chord_tangles_smooth_at_with_fixed_normal K hv₀ hw hit independent
  exact ⟨chart,e,shift,g,k,ep,sb,gb,kb,cf,ci,rest⟩

end Trefoil.Tangle
