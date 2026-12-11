import TrexagonCompat
import RegularActualContactMovie
import RepairedReturnLipschitz

namespace Trefoil.Cone
open Set Filter Metric
open scoped Topology
noncomputable section

theorem returnTent_nonneg (ζ z : ℝ) : 0 ≤ returnTent ζ z := le_max_left ..

theorem returnTent_le_one {ζ z : ℝ} (ζn : 0 ≤ ζ) (z1 : z ≤ 1) :
    returnTent ζ z ≤ 1 := by
  apply max_le (by norm_num)
  exact (min_le_left ..).trans (by linarith)

theorem returnTent_pos {ζ z : ℝ} (left : ζ < z) (right : z < 1-ζ) :
    0 < returnTent ζ z :=
  (lt_min (sub_pos.mpr left) (by linarith)).trans_le (le_max_right ..)

theorem returnTent_collar {ζ z : ℝ} (collar : z ≤ ζ ∨ 1-ζ ≤ z) :
    returnTent ζ z=0 := by
  apply max_eq_left
  rcases collar with h|h
  · exact (min_le_left ..).trans (sub_nonpos.mpr h)
  · exact (min_le_right ..).trans (by linarith)

namespace LateralGraphBox
variable {K : AnalyticKnot} {i : ℝ}

def center (B : LateralGraphBox K i) : Time :=
  B.source.symm ⟨i,B.before.le,B.after.le⟩

theorem source_center (B : LateralGraphBox K i) : (B.source B.center).val=i := by
  simp [center]

theorem center_interior (B : LateralGraphBox K i) : B.center.val ∈ Ioo (0:ℝ) 1 := by
  have left : B.center ≠ 0 := by
    intro eq
    have h := B.source_center
    rw [eq,B.source_start] at h
    exact B.before.ne h
  have right : B.center ≠ 1 := by
    intro eq
    have h := B.source_center
    rw [eq,B.source_stop] at h
    exact B.after.ne' h
  exact ⟨lt_of_le_of_ne B.center.property.1 (by
      intro eq; exact left (Subtype.ext eq.symm)),
    lt_of_le_of_ne B.center.property.2 (by
      intro eq; exact right (Subtype.ext eq))⟩

theorem source_center_zero {x p : ℝ} (B : LateralGraphBox K i)
    (site : LateralHit K i x p) : B.sourceGraph B.center=0 := by
  have zero := site.germ.self_of_nhds
  change (⟨K.curve (B.source B.center) 1,K.curve (B.source B.center) 2⟩ : ℂ)=0
  rw [B.source_center]
  apply Complex.ext
  · simpa using! zero.1
  · simpa using! zero.2

def bumpedReturnMovie (B : LateralGraphBox K i) (l r k ε ζ : ℝ) :
    C(Time × Time,ℂ) :=
  ⟨fun v => B.returnMovie l r v +
      (k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) • Complex.I,
    (B.returnMovie l r).continuous.add (by
      apply Continuous.smul (M := ℝ)
      · exact (((continuous_const.mul continuous_const).mul
            (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul
          ((returnTent_lipschitz ζ).continuous.comp
            (continuous_subtype_val.comp continuous_snd))
      · exact continuous_const)⟩

theorem bumped_boundary (B : LateralGraphBox K i) (l r k ε : ℝ)
    {ζ : ℝ} (ζn : 0 ≤ ζ) :
    EqOn (B.bumpedReturnMovie l r k ε ζ) (B.returnMovie l r) Tangle.boxBoundary := by
  intro v hv
  rcases hv with left|right|bottom|top
  · change v.1=0 at left
    simp [bumpedReturnMovie,left]
  · change v.1=1 at right
    simp [bumpedReturnMovie,right]
  · change v.2=0 at bottom
    have tent : returnTent ζ v.2.val=0 :=
      returnTent_collar (Or.inl (by simpa [bottom] using! ζn))
    simp [bumpedReturnMovie,tent]
  · change v.2=1 at top
    have tent : returnTent ζ v.2.val=0 :=
      returnTent_collar (Or.inr (by simp [top]; linarith))
    simp [bumpedReturnMovie,tent]

theorem bumped_collar (B : LateralGraphBox K i) (l r k ε ζ : ℝ)
    (v : Time × Time) (collar : v.2.val ≤ ζ ∨ 1-ζ ≤ v.2.val) :
    B.bumpedReturnMovie l r k ε ζ v=B.returnMovie l r v := by
  simp [bumpedReturnMovie,returnTent_collar collar]

theorem bump_norm_le (k ε : ℝ) {ζ : ℝ} (ζn : 0 ≤ ζ) (v : Time × Time) :
    ‖(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) • Complex.I‖ ≤ |k*ε|/4 := by
  have timeNonneg : 0 ≤ v.1.val*(1-v.1.val) :=
    mul_nonneg v.1.property.1 (sub_nonneg.mpr v.1.property.2)
  have timeBound : v.1.val*(1-v.1.val) ≤ 1/4 := by
    nlinarith [sq_nonneg (v.1.val-1/2)]
  have tentNonneg := returnTent_nonneg ζ v.2.val
  have tentBound := returnTent_le_one ζn v.2.property.2
  rw [norm_smul,Complex.norm_I,mul_one,Real.norm_eq_abs,
    show k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val=
      (k*ε)*(v.1.val*(1-v.1.val))*returnTent ζ v.2.val by ring,
    abs_mul,abs_mul,abs_of_nonneg timeNonneg,abs_of_nonneg tentNonneg]
  calc
    _ ≤ |k*ε| * (1/4)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left timeBound (abs_nonneg _))
        tentBound tentNonneg (by positivity)
    _ = _ := by ring

end LateralGraphBox

theorem regular_explicit_contact_repair {K : AnalyticKnot} {a t i x p η : ℝ}
    (anchor : K.curve a=0)
    (p0 : p ≠ 0) (p1 : p ≠ 1) (px : p ≠ x)
    (hx : x ∈ Ioo (0:ℝ) 1) (hη : 0 < η)
    (terminal : LateralHit K t 1 p) (site : LateralHit K i x p) :
    let k := p*(1-x)/((p-1)*(p-x))
    ∃ B : LateralGraphBox K i, i-η < B.l ∧ B.r < i+η ∧
      ∃ ζ > (0:ℝ), ζ < 1/2 ∧ ∃ δ > (0:ℝ),
        ∀ l ∈ Ioo (t-δ) t, ∀ r ∈ Ioo t (t+δ),
        ∀ ε > (0:ℝ), |k*ε| < 1 →
          (∀ v : Time × Time,
            B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2) ∈ Ioo (0:ℝ) 1 ∧
            B.chart (edge (K.curve a) (K.curve ((1-v.1.val)*l+v.1.val*r))
              (B.returnFraction ((1-v.1.val)*l+v.1.val*r,v.2)))=
                (v.2.val,B.returnMovie l r v)) ∧
          EqOn (B.bumpedReturnMovie l r k ε ζ) (B.returnMovie l r) Tangle.boxBoundary ∧
          (∀ v : Time × Time, v.2.val ≤ ζ ∨ 1-ζ ≤ v.2.val →
            B.bumpedReturnMovie l r k ε ζ v=B.returnMovie l r v) ∧
          ∀ v : Time × Time, B.sourceGraph v.2 ≠ B.bumpedReturnMovie l r k ε ζ v ∧
            ‖B.bumpedReturnMovie l r k ε ζ v‖ < 1 := by
  let k := p*(1-x)/((p-1)*(p-x))
  have kn : k ≠ 0 := div_ne_zero (mul_ne_zero p0 (sub_ne_zero.mpr hx.2.ne'))
    (mul_ne_zero (sub_ne_zero.mpr p1) (sub_ne_zero.mpr px))
  obtain ⟨B,cl,cr,event⟩ := regular_actual_graph_side anchor p0 p1 px hx hη terminal site
  let ζ := min B.center.val (1-B.center.val)/2
  have ζpos : 0 < ζ := half_pos (lt_min B.center_interior.1 (by linarith [B.center_interior.2]))
  have ζleft : ζ < B.center.val := by
    have h := min_le_left B.center.val (1-B.center.val)
    dsimp [ζ]
    linarith [B.center_interior.1]
  have ζright : B.center.val < 1-ζ := by
    have h := min_le_right B.center.val (1-B.center.val)
    dsimp [ζ]
    linarith [B.center_interior.2]
  have ζsmall : ζ < 1/2 := by linarith
  have good := (B.return_exact anchor terminal).and
    ((B.return_uniform_small anchor terminal (by norm_num : (0:ℝ) < 1/4)).and
      (eventually_nhdsWithin_iff.mp event))
  obtain ⟨δ,δpos,nearby⟩ := Metric.mem_nhds_iff.mp good
  refine ⟨B,cl,cr,ζ,ζpos,ζsmall,δ,δpos,?_⟩
  intro l hl r hr ε εpos amplitude
  let physicalTime (u : Time) := (1-u.val)*l+u.val*r
  have timeNear (u : Time) : physicalTime u ∈ ball t δ := by
    have bounds : l ≤ physicalTime u ∧ physicalTime u ≤ r := by
      dsimp [physicalTime]
      constructor <;> nlinarith [u.property.1,u.property.2,hl.2,hr.1]
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [bounds.1,bounds.2,hl.1,hr.2]
  have valid (u : Time) := nearby (timeNear u)
  have rawSmall (v : Time × Time) : ‖B.returnMovie l r v‖ < 1/4 :=
    (valid v.1).2.1 v.2
  refine ⟨fun v => ⟨((valid v.1).1 v.2).1,((valid v.1).1 v.2).2.1⟩,
    B.bumped_boundary l r k ε ζpos.le,fun v => B.bumped_collar l r k ε ζ v,?_⟩
  intro v
  constructor
  · intro collision
    have projected : (B.returnMovie l r v-B.sourceGraph v.2).re=0 := by
      have eq := congrArg Complex.re collision
      simp only [LateralGraphBox.bumpedReturnMovie,ContinuousMap.coe_mk,
        Complex.add_re,Complex.smul_re,Complex.I_re,smul_eq_mul,mul_zero,add_zero] at eq
      exact sub_eq_zero.mpr eq.symm
    have vertical := congrArg Complex.im collision
    simp only [LateralGraphBox.bumpedReturnMovie,ContinuousMap.coe_mk,
      Complex.add_im,Complex.smul_im,Complex.I_im,smul_eq_mul,mul_one] at vertical
    change (B.sourceGraph v.2).im=(B.returnMovie l r v).im+
      k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val at vertical
    have timeNonneg : 0 ≤ v.1.val*(1-v.1.val) :=
      mul_nonneg v.1.property.1 (sub_nonneg.mpr v.1.property.2)
    have bumpNonneg : 0 ≤ k*(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) := by
      have h := mul_nonneg (mul_nonneg (sq_nonneg k) εpos.le)
        (mul_nonneg timeNonneg (returnTent_nonneg ζ v.2.val))
      nlinarith [h]
    by_cases atWall : physicalTime v.1=t
    · have rawZero : B.returnMovie l r v=0 := by
        change B.returnGraph (physicalTime v.1,v.2)=0
        rw [atWall]
        exact B.return_at_contact terminal v.2
      have sourceY : K.curve (B.source v.2) 1=0 := by
        rw [rawZero] at projected
        simpa [LateralGraphBox.sourceGraph] using! projected
      have sourceEq : (B.source v.2).val=i :=
        by_contra fun h => B.transverse v.2 h sourceY
      have atCenter : v.2=B.center := B.source.injective (Subtype.ext (sourceEq.trans B.source_center.symm))
      have sourceZero : B.sourceGraph v.2=0 := by rw [atCenter]; exact B.source_center_zero site
      have θleft : 0 < v.1.val := by
        apply lt_of_le_of_ne v.1.property.1
        intro eq
        have wall := atWall
        dsimp [physicalTime] at wall
        rw [←eq] at wall
        norm_num at wall
        linarith [hl.2]
      have θright : v.1.val < 1 := by
        apply lt_of_le_of_ne v.1.property.2
        intro eq
        have wall := atWall
        dsimp [physicalTime] at wall
        rw [eq] at wall
        norm_num at wall
        linarith [hr.1]
      have tentPos : 0 < returnTent ζ v.2.val := by
        rw [atCenter]
        exact returnTent_pos ζleft ζright
      have bumpPos : 0 < k*(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) := by
        have h := mul_pos (mul_pos (sq_pos_of_ne_zero kn) εpos)
          (mul_pos (mul_pos θleft (sub_pos.mpr θright)) tentPos)
        nlinarith [h]
      rw [sourceZero,rawZero] at vertical
      simp only [Complex.zero_im] at vertical
      have zeroB : k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val=0 := by
        linarith only [vertical]
      rw [zeroB,mul_zero] at bumpPos
      exact lt_irrefl _ bumpPos
    · have strict := ((valid v.1).2.2 atWall).2 v.2 projected
      change 0 < k*(B.returnMovie l r v-B.sourceGraph v.2).im at strict
      rw [Complex.sub_im] at strict
      rw [vertical] at strict
      have negative : 0 < -(k*(k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val)) := by
        convert! strict using 1 <;> ring
      linarith only [negative,bumpNonneg]
  · have bumpBound := LateralGraphBox.bump_norm_le k ε ζpos.le v
    change ‖B.returnMovie l r v+
      (k*ε*v.1.val*(1-v.1.val)*returnTent ζ v.2.val) • Complex.I‖ < 1
    exact (norm_add_le _ _).trans_lt (by linarith [rawSmall v,bumpBound])

end
end Trefoil.Cone
