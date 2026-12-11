import TrexagonCompat
import StationaryConeSampling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Trefoil.FocusCases
open Set Filter Cone
open scoped Topology
noncomputable section

def cubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((3:ℝ)⁻¹) else -((-x) ^ ((3:ℝ)⁻¹))

theorem cubeRoot_cube (x : ℝ) : cubeRoot x ^ 3 = x := by
  by_cases hx : 0 ≤ x
  · simp only [cubeRoot, if_pos hx]
    exact Real.rpow_inv_natCast_pow hx (by decide : (3:ℕ) ≠ 0)
  · simp only [cubeRoot, if_neg hx]
    have h := Real.rpow_inv_natCast_pow (by linarith : 0 ≤ -x) (by decide : (3:ℕ) ≠ 0)
    nlinarith only [h]

@[simp] theorem cubeRoot_zero : cubeRoot 0 = 0 := by
  simp [cubeRoot]

theorem cubeRoot_strictMono : StrictMono cubeRoot := by
  intro x y h
  apply ((show Odd (3:ℕ) from by decide).pow_lt_pow).mp
  simpa only [cubeRoot_cube] using! h

structure FocalHit (K : AnalyticKnot) (τ p : ℝ) where
  level : K.curve τ 0 = p
  lateral : ℝ → ℝ
  vertical : ℝ → ℝ
  lat_cont : ContinuousAt lateral 0
  vert_cont : ContinuousAt vertical 0
  exits : vertical 0 ≠ 0
  germ : ∀ᶠ h : ℝ in 𝓝 0,
    K.curve (τ+h) 1 = h^2*lateral h ∧ K.curve (τ+h) 2 = h^3*vertical h

private def blowup (r : ℝ) : Magnification where
  scale := fun i => if 0 < r then (![1,(r^3)⁻¹,(r^6)⁻¹] : Fin 3 → ℝ) i else 1
  positive := by intro i; split_ifs <;> fin_cases i <;> simp <;> positivity
  offset := 0
  shear := 0

private theorem tendsto_xyz {v : ℝ → Space} {x y z : ℝ}
    (X : Tendsto (fun r => v r 0) (𝓝[>] 0) (𝓝 x))
    (Y : Tendsto (fun r => v r 1) (𝓝[>] 0) (𝓝 y))
    (Z : Tendsto (fun r => v r 2) (𝓝[>] 0) (𝓝 z)) :
    Tendsto v (𝓝[>] 0) (𝓝 (toSpace (x,y,z))) := by
  apply ((PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.tendsto).comp
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact X
  · exact Y
  · exact Z

private theorem lateral_limit {K : AnalyticKnot} {τ x p : ℝ}
    (G : LateralHit K τ x p) (Y : ℝ) :
    Tendsto (fun r : ℝ => (blowup r).map (K.curve (τ+r^3*(Y/G.velocity 0))))
      (𝓝[>] 0) (𝓝 (toSpace (x,Y,Y^2/(p-x)))) := by
  let d := Y/G.velocity 0
  have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun r : ℝ => r^3*d) (𝓝[>] 0) (𝓝 0) := by simpa using! (hr.pow 3).mul_const d
  have time := (tendsto_const_nhds (x := τ)).add hs
  have X := (K.coordAt 0 τ).continuousAt.tendsto.comp (by simpa using! time)
  have hY : d*G.velocity 0=Y := div_mul_cancel₀ _ G.transverse
  have hZ : d^2*G.height 0=Y^2/(p-x) := by rw [G.quadratic]; dsimp [d]; field_simp [G.transverse]
  apply tendsto_xyz
  · apply Tendsto.congr' _ (G.level ▸ X)
    filter_upwards [self_mem_nhdsWithin] with r rp
    simp [blowup, Magnification.map, show 0<r from rp, d]
  · have lim : Tendsto (fun r : ℝ => d*G.velocity (r^3*d)) (𝓝[>] 0)
        (𝓝 Y) := by simpa only [hY] using! (G.vel_cont.tendsto.comp hs).const_mul d
    apply Tendsto.congr' _ lim
    filter_upwards [hs.eventually G.germ, self_mem_nhdsWithin] with r h rp
    have rn := (show 0 < r from rp).ne'
    change d*G.velocity (r^3*d) = (blowup r).map (K.curve (τ+r^3*d)) 1
    simp [blowup, Magnification.map, show 0<r from rp, h.1]
    <;> field_simp <;> ring
  · have lim : Tendsto (fun r : ℝ => d^2*G.height (r^3*d)) (𝓝[>] 0)
        (𝓝 (Y^2/(p-x))) := hZ ▸ (G.ht_cont.tendsto.comp hs).const_mul (d^2)
    apply Tendsto.congr' _ lim
    filter_upwards [hs.eventually G.germ, self_mem_nhdsWithin] with r h rp
    have rn := (show 0 < r from rp).ne'
    change d^2*G.height (r^3*d) = (blowup r).map (K.curve (τ+r^3*d)) 2
    simp [blowup, Magnification.map, show 0<r from rp, h.2]
    <;> field_simp <;> ring

private theorem focal_limit {K : AnalyticKnot} {τ p : ℝ} (G : FocalHit K τ p) (Z : ℝ) :
    Tendsto (fun r : ℝ => (blowup r).map (K.curve (τ+r^2*cubeRoot (Z/G.vertical 0))))
      (𝓝[>] 0) (𝓝 (toSpace (p,0,Z))) := by
  let d := cubeRoot (Z/G.vertical 0)
  have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hs : Tendsto (fun r : ℝ => r^2*d) (𝓝[>] 0) (𝓝 0) := by simpa using! (hr.pow 2).mul_const d
  have time := (tendsto_const_nhds (x := τ)).add hs
  have X := (K.coordAt 0 τ).continuousAt.tendsto.comp (by simpa using! time)
  have hz : d^3*G.vertical 0 = Z := by
    dsimp [d]
    rw [cubeRoot_cube]
    exact div_mul_cancel₀ _ G.exits
  apply tendsto_xyz
  · apply Tendsto.congr' _ (G.level ▸ X)
    filter_upwards [self_mem_nhdsWithin] with r rp
    simp [blowup, Magnification.map, show 0<r from rp, d]
  · have lim : Tendsto (fun r : ℝ => r*d^2*G.lateral (r^2*d)) (𝓝[>] 0) (𝓝 0) := by
      simpa using! (hr.mul_const (d^2)).mul (G.lat_cont.tendsto.comp hs)
    apply Tendsto.congr' _ lim
    filter_upwards [hs.eventually G.germ, self_mem_nhdsWithin] with r h rp
    have rn := (show 0 < r from rp).ne'
    change r*d^2*G.lateral (r^2*d) = (blowup r).map (K.curve (τ+r^2*d)) 1
    simp [blowup, Magnification.map, show 0<r from rp, h.1]
    <;> field_simp <;> ring
  · have lim : Tendsto (fun r : ℝ => d^3*G.vertical (r^2*d)) (𝓝[>] 0) (𝓝 Z) :=
      hz ▸ (G.vert_cont.tendsto.comp hs).const_mul (d^3)
    apply Tendsto.congr' _ lim
    filter_upwards [hs.eventually G.germ, self_mem_nhdsWithin] with r h rp
    have rn := (show 0 < r from rp).ne'
    change d^3*G.vertical (r^2*d) = (blowup r).map (K.curve (τ+r^2*d)) 2
    simp [blowup, Magnification.map, show 0<r from rp, h.2]
    <;> field_simp <;> ring

inductive FocalSample (K : AnalyticKnot) where
  | lateral {τ x p} (hit : LateralHit K τ x p) (Y : ℝ)
  | focus {τ p} (hit : FocalHit K τ p) (Z : ℝ)

namespace FocalSample
variable {K : AnalyticKnot}

def time : FocalSample K → ℝ
  | .lateral (τ := τ) _ _ | .focus (τ := τ) _ _ => τ

def power : FocalSample K → ℕ
  | .lateral _ _ => 3
  | .focus _ _ => 2

def shift : FocalSample K → ℝ
  | .lateral hit Y => Y/hit.velocity 0
  | .focus hit Z => cubeRoot (Z/hit.vertical 0)

def point : FocalSample K → Point
  | .lateral (x := x) (p := p) _ Y => (x,Y,Y^2/(p-x))
  | .focus (p := p) _ Z => (p,0,Z)

private theorem sample_limit (s : FocalSample K) :
    Tendsto (fun r : ℝ => (blowup r).map (K.curve (s.time+r^s.power*s.shift)))
      (𝓝[>] 0) (𝓝 (toSpace s.point)) := by
  cases s with
  | lateral G Y => simpa [time,power,shift,point] using! lateral_limit G Y
  | focus G Z => exact focal_limit G Z

end FocalSample

theorem hexagon_of_focal_samples {K : AnalyticKnot} (s : Fin 6 → FocalSample K)
    (ord : ∀ i j, i < j → (s i).time < (s j).time ∨
      (s i).time = (s j).time ∧ (s i).power = (s j).power ∧ (s i).shift < (s j).shift)
    (span : (s 5).time < (s 0).time+1)
    (gp : GeneralPosition (fun i => (s i).point))
    {m : Bool} (iso : AmbientIsotopic (range (polygonMap (fun i => toSpace (s i).point)))
      (torusTrefoil m)) : HasTrefoilHexagon K := by
  let u (r : ℝ) (i : Fin 6) := (s i).time+r^(s i).power*(s i).shift
  have hr : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have lim (i : Fin 6) : Tendsto (fun r => u r i) (𝓝[>] 0) (𝓝 (s i).time) := by
    have q : (s i).power ≠ 0 := by cases s i <;> simp [FocalSample.power]
    simpa [u,zero_pow q] using! (tendsto_const_nhds (x := (s i).time)).add
      ((hr.pow (s i).power).mul_const (s i).shift)
  have pair (i j) : ∀ᶠ r in 𝓝[>] (0:ℝ), i<j → u r i < u r j := by
    by_cases e : i<j
    · rcases ord i j e with lt | ⟨eq,q,lt⟩
      · exact ((lim i).eventually_lt (lim j) lt).mono (fun _ h _ => h)
      · filter_upwards [self_mem_nhdsWithin] with r rp _
        simp only [u,eq,q]
        exact add_lt_add_right (mul_lt_mul_of_pos_left lt (pow_pos (show 0<r from rp) _)) _
    · exact .of_forall (fun _ h => (e h).elim)
  have span' := (lim 5).eventually_lt ((lim 0).add_const 1) span
  have con : Tendsto (fun r => (blowup r).map ∘ K.curve ∘ u r) (𝓝[>] 0)
      (𝓝 (fun i => toSpace (s i).point)) :=
    tendsto_pi_nhds.mpr fun i => (s i).sample_limit
  obtain ⟨r,order,spanR,embed,near⟩ := ((eventually_all.mpr (fun i => eventually_all.mpr (pair i))).and
    (span'.and (con.eventually (hexagon_stability gp)))).exists
  apply hexagon_of_cyclic_source_order K (u r) (fun _ _ h => order _ _ h) spanR _ m
    (((blowup r).polygon_transport _).trans (near.symm.trans iso))
  intro a b h
  exact embed (((blowup r).map_polygon _ a).symm.trans
    ((congrArg (blowup r).map h).trans ((blowup r).map_polygon _ b)))

end
end Trefoil.FocusCases
