import TrexagonCompat
import Trefoil.SingleCrossing
import Trefoil.CrossingModel

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

private abbrev Frame := Fin 3 → ℝ

private noncomputable def crossingCoordinates (e d j k shift : ℝ) (he : e ≠ 0) :
    Frame ≃ₜ ℝ × ℂ := by
  let u (x : Frame) := x 1 - j*x 2 + x 2 - shift
  let F (x : Frame) : ℝ × ℂ :=
    ((1-u x/e)/2,⟨x 2/(2*e), x 0-d*x 2-k*(u x/e)*(x 2/e)⟩)
  let U (z : ℝ × ℂ) := e*(1-2*z.1)
  let C (z : ℝ × ℂ) := 2*e*z.2.re
  let G (z : ℝ × ℂ) : Frame := ![z.2.im + d*C z + k*(U z/e)*(C z/e),
    U z + j*C z - C z + shift, C z]
  have coord (z) : u (G z) = U z := by simp [u,G]; ring
  refine {
    toFun := F
    invFun := G
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro x
    have a : U (F x) = u x := by dsimp [U,F]; field_simp <;> ring
    have b : C (F x) = x 2 := by dsimp [C,F]; field_simp <;> ring
    ext i
    fin_cases i <;> simp [G,a,b,F,u] <;> ring
  · intro z
    apply Prod.ext
    · dsimp only [F,Prod.fst]; rw [coord]; dsimp [U]; field_simp <;> ring
    · apply Complex.ext
      · simp [F,G,C,he]
      · simp [F,G,coord]; ring
  · apply Continuous.prodMk
    · dsimp [F,u]; fun_prop
    · change Continuous (Complex.equivRealProdCLM.symm ∘ (fun x : Frame =>
        (x 2/(2*e),x 0-d*x 2-k*(u x/e)*(x 2/e))))
      apply Complex.equivRealProdCLM.symm.continuous.comp
      dsimp [u]; fun_prop
  · apply continuous_pi; intro i; fin_cases i <;> simp only [G,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two] <;> dsimp [U,C] <;> fun_prop

noncomputable def crossingStrand (k : ℝ) : C(Time,ℂ) :=
  ⟨fun z => ⟨(1-2*(z:ℝ))/2,k*(1-(1-2*(z:ℝ))^2)⟩,by
    change Continuous (Complex.equivRealProdCLM.symm ∘ (fun z : Time =>
      ((1-2*(z:ℝ))/2,k*(1-(1-2*(z:ℝ))^2))))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    fun_prop⟩

theorem crossing_strand_model {k : ℝ} (small : |k| < 1/4) (ne : k ≠ 0) :
    Relative 0 (crossingStrand k) 0 (halfTurn (decide (0 < k))) {0,1} := by
  apply identify_ordinary_crossing
  · intro z
    refine ⟨by simp,?_⟩
    let x := 1-2*(z:ℝ)
    have xl : -1 ≤ x := by dsimp [x]; linarith [z.property.2]
    have xr : x ≤ 1 := by dsimp [x]; linarith [z.property.1]
    have sq : x^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr xr) (show 0 ≤ 1+x by linarith)]
    have realBound : |x/2| ≤ 1/2 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨xl,xr⟩) (by norm_num)
    have imagBound : |k*(1-x^2)| ≤ |k| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr sq)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [sq_nonneg x])
    have bound := Complex.norm_le_abs_re_add_abs_im (crossingStrand k z)
    change ‖crossingStrand k z‖ ≤ |x/2|+|k*(1-x^2)| at bound
    linarith
  · constructor
    · rfl
    · apply Complex.ext <;> norm_num [crossingStrand,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  · constructor
    · rfl
    · apply Complex.ext <;> norm_num [crossingStrand,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  · intro z h
    simp [crossingStrand]; linarith
  · intro z h
    simp [crossingStrand]; linarith
  · intro z h
    by_cases pos : 0 < k
    · simp [pos,crossingStrand,h]
    · simpa [pos,crossingStrand,h] using! lt_of_le_of_ne (le_of_not_gt pos) ne

private theorem on_secant {e : ℝ} (he : e ≠ 0) (d j k sh : ℝ) (z : Time) :
    crossingCoordinates e d j k sh he ![0,sh+e*(1-2*(z:ℝ)),0] = ((z:ℝ),0) := by
  apply Prod.ext
  · change (1-(sh+e*(1-2*(z:ℝ))-j*0+0-sh)/e)/2=(z:ℝ)
    field_simp <;> ring
  · apply Complex.ext <;> simp [crossingCoordinates]

private theorem on_return {e : ℝ} (he : e ≠ 0) (d j k sh a b u : ℝ) (z : Time)
    (ax : b-j*u+u-sh = u) (height : a-d*u = k) (uz : u=e*(1-2*(z:ℝ))) :
    crossingCoordinates e d j k sh he ![a,b,u] = ((z:ℝ),crossingStrand k z) := by
  apply Prod.ext
  · change (1-(b-j*u+u-sh)/e)/2=(z:ℝ)
    rw [ax,uz]; field_simp <;> ring
  · apply Complex.ext
    · change u/(2*e)=(1-2*(z:ℝ))/2
      rw [uz]; field_simp <;> ring
    · change a-d*u-k*((b-j*u+u-sh)/e)*(u/e)=k*(1-(1-2*(z:ℝ))^2)
      rw [height,ax,uz]; field_simp <;> ring

private theorem central_frame_affine (e d j sh : ℝ) (he : e ≠ 0)
    (p q : Fin 3 → ℝ) (v : ℝ) :
    crossingCoordinates e d j 0 sh he ((1-v) • p + v • q) =
      (1-v) • crossingCoordinates e d j 0 sh he p + v • crossingCoordinates e d j 0 sh he q := by
  apply Prod.ext
  · dsimp [crossingCoordinates]; ring
  · apply Complex.ext <;> simp [crossingCoordinates] <;> ring

private theorem inverse_on_slice (e d j k sh : ℝ) (he : e ≠ 0)
    (z : ℝ) (p q : ℂ) (v : ℝ) :
    (crossingCoordinates e d j k sh he).symm (z,(1-v) • p+v • q) =
      (1-v) • (crossingCoordinates e d j k sh he).symm (z,p) +
      v • (crossingCoordinates e d j k sh he).symm (z,q) := by
  ext i
  fin_cases i <;> simp [crossingCoordinates] <;> ring

private theorem front_affine (e d j k sh : ℝ) (he : e ≠ 0) (p q : Frame) (v : ℝ) :
    (crossingCoordinates e d j k sh he ((1-v) • p+v • q)).1 =
      (1-v)*(crossingCoordinates e d j k sh he p).1+v*(crossingCoordinates e d j k sh he q).1 := by
  dsimp [crossingCoordinates,Pi.smul_apply]; ring

private theorem coordinates_family {X : Type*} [TopologicalSpace X] (e : ℝ) (he : e ≠ 0)
    (d j k s : C(X,ℝ)) :
    Continuous (fun v : X × Frame => crossingCoordinates e (d v.1) (j v.1) (k v.1) (s v.1) he v.2) ∧
    Continuous (fun v : X × (ℝ × ℂ) => (crossingCoordinates e (d v.1) (j v.1) (k v.1) (s v.1) he).symm v.2) := by
  constructor
  · apply Continuous.prodMk
    · dsimp [crossingCoordinates]; fun_prop
    · let xy (v : X × Frame) : ℝ × ℝ := (v.2 2/(2*e),
        v.2 0-d v.1*v.2 2-k v.1*((v.2 1-j v.1*v.2 2+v.2 2-s v.1)/e)*(v.2 2/e))
      change Continuous (Complex.equivRealProdCLM.symm ∘ xy)
      apply Complex.equivRealProdCLM.symm.continuous.comp
      dsimp [xy]; fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> dsimp [crossingCoordinates] <;> fun_prop

private theorem precompose_chart {Y Z T : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace T] (origin : Y ≃ₜ Z) (H : ℝ → Z ≃ₜ T)
    (cf : Continuous (fun v : ℝ × Z => H v.1 v.2))
    (ci : Continuous (fun v : ℝ × T => (H v.1).symm v.2)) :
    Continuous (fun v : ℝ × Y => (origin.trans (H v.1)) v.2) ∧
    Continuous (fun v : ℝ × T => ((origin.trans (H v.1)).symm v.2)) :=
  ⟨cf.comp (continuous_fst.prodMk (origin.continuous.comp continuous_snd)),origin.symm.continuous.comp ci⟩

set_option maxHeartbeats 1600000 in

theorem actual_chord_tangles_with_fixed_normal (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∃ n : Space, ∀ (s z y : ℝ),
        (chart s).symm (z,⟨0,y⟩)=(chart s).symm (z,0)+y • n) ∧
      (∀ (s z : ℝ) (p q : ℂ) (v : ℝ), (chart s).symm (z,(1-v) • p+v • q) =
        edge ((chart s).symm (z,p)) ((chart s).symm (z,q)) v) ∧
      (∀ x y v, chart b (edge x y v) = (1-v) • chart b x + v • chart b y) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := v₀+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) := by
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
  have lin (x y : Space) (v : ℝ) : origin (edge x y v) = (1-v) • origin x+v • origin y := by
    change F (edge x y v-O) = (1-v) • F (x-O)+v • F (y-O)
    rw [←map_smul,←map_smul,←map_add]
    apply congrArg F
    dsimp [edge]; module
  refine ⟨chart,e,shift,g,k,he,sb,gb,kb,family.1,family.2,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨F.symm ![1,0,0],?_⟩
    intro s z y
    let h := crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne'
    have delta : h.symm (z,⟨0,y⟩)=h.symm (z,0)+y • ![1,0,0] := by
      ext i; fin_cases i <;> simp [h,crossingCoordinates]
    change F.symm (h.symm (z,⟨0,y⟩))+O=F.symm (h.symm (z,0))+O+y • F.symm ![1,0,0]
    rw [delta,map_add,map_smul]; abel
  · intro s z p q v
    apply origin.injective
    rw [lin]
    simp only [chart,Homeomorph.symm_trans_apply,Homeomorph.apply_symm_apply]
    exact inverse_on_slice ..
  · intro x y v
    change crossingCoordinates e (d b) (j b) (k b) (shift b) he.ne' (origin (edge x y v)) = _
    dsimp only [chart,Homeomorph.trans_apply]
    rw [kb,lin]
    exact central_frame_affine ..
  · intro s x y v
    exact (congrArg (fun f : Frame => (crossingCoordinates e (d s) (j s) (k s) (shift s) he.ne' f).1) (lin x y v)).trans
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

theorem actual_chord_tangles_with_affine_slices (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∀ (s z : ℝ) (p q : ℂ) (v : ℝ), (chart s).symm (z,(1-v) • p+v • q) =
        edge ((chart s).symm (z,p)) ((chart s).symm (z,q)) v) ∧
      (∀ x y v, chart b (edge x y v) = (1-v) • chart b x + v • chart b y) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := v₀+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) := by
  obtain ⟨c,e,sh,g,k,ep,sb,gb,kb,cf,ci,_,rest⟩ :=
    actual_chord_tangles_with_fixed_normal K hv₀ hw hit independent
  exact ⟨c,e,sh,g,k,ep,sb,gb,kb,cf,ci,rest⟩

theorem actual_chord_tangles_at_affine_center (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∀ x y v, chart b (edge x y v) = (1-v) • chart b x + v • chart b y) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := v₀+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) := by
  obtain ⟨c,e,sh,g,k,ep,sb,gb,kb,cf,ci,_,rest⟩ :=
    actual_chord_tangles_with_affine_slices K hv₀ hw hit independent
  exact ⟨c,e,sh,g,k,ep,sb,gb,kb,cf,ci,rest⟩

theorem actual_chord_tangles_at (K : AnalyticKnot) {a l r b w v₀ : ℝ} (hv₀ : v₀ ∈ Ioo (0:ℝ) 1)
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) v₀ = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := v₀+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) := by
  obtain ⟨chart,e,shift,g,k,he,sb,gb,kb,forward,inverse,_,rest⟩ :=
    actual_chord_tangles_at_affine_center K hv₀ hw hit independent
  exact ⟨chart,e,shift,g,k,he,sb,gb,kb,forward,inverse,rest⟩

theorem actual_chord_tangles (K : AnalyticKnot) {a l r b w : ℝ}
    (hw : w ∈ Ioo (0:ℝ) 1)
    (hit : edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w)
    (independent : LinearIndependent ℝ ![deriv K.curve b,
      K.curve r-K.curve l,K.curve b-K.curve a]) :
    ∃ (chart : ℝ → Space ≃ₜ ℝ × ℂ) (e : ℝ) (shift g k : C(ℝ,ℝ)),
      0 < e ∧ shift b = 0 ∧ g b = 1 ∧ k b = 0 ∧
      Continuous (fun v : ℝ × Space => chart v.1 v.2) ∧
      Continuous (fun v : ℝ × (ℝ × ℂ) => (chart v.1).symm v.2) ∧
      (∀ s x y v, (chart s (edge x y v)).1 = (1-v)*(chart s x).1+v*(chart s y).1) ∧
      (∀ᶠ s in 𝓝 b, ∀ z : Time,
        let u := e*(1-2*(z:ℝ))
        let i := 1/2+shift s+u
        let v := (w+u)/g s
        i ∈ Ioo 0 1 ∧ v ∈ Ioo 0 1 ∧
        chart s (edge (K.curve l) (K.curve r) i) = ((z:ℝ),0) ∧
        chart s (edge (K.curve a) (K.curve s) v) = ((z:ℝ),crossingStrand (k s) z)) ∧
      (∀ᶠ s in 𝓝[≠] b, (0 < k s ↔ b<s) ∧ k s ≠ 0 ∧ Relative 0 (crossingStrand (k s)) 0 (halfTurn (decide (b<s))) {0,1}) :=
  actual_chord_tangles_at K (by constructor <;> norm_num) hw hit independent

end Trefoil.Tangle
