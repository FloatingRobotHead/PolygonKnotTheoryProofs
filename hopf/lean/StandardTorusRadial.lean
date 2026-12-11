import TrexagonCompat
import Trefoil.TorusDiagram
import Trefoil.PlaneMotion

namespace Trefoil.Diagram.TwoStrand
open Set Filter
open scoped Topology
noncomputable section

def fraction (u : ℝ) : ℝ := min 1 (max 0 u)

def rayMap (a b c d x : ℝ) : ℝ :=
  (c/a) * min x a + (d-c) * fraction ((x-a)/(b-a)) + max 0 (x-b)

theorem rayMap_low {a b c d x : ℝ} (ab : a ≤ b) (xa : x ≤ a) :
    rayMap a b c d x = (c/a)*x := by
  simp [rayMap, fraction, min_eq_left xa, max_eq_left (sub_nonpos.mpr (xa.trans ab)),
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xa) (sub_nonneg.mpr ab))]

theorem rayMap_high {a b c d x : ℝ} (ha : 0<a) (ab : a≤b) (same : a=b → c=d)
    (bx : b≤x) : rayMap a b c d x = d+(x-b) := by
  rcases ab.eq_or_lt with e|e
  · subst b; specialize same rfl; subst d
    simp [rayMap, fraction, min_eq_right bx, max_eq_right (sub_nonneg.mpr bx), ha.ne']
  · have frac : 1 ≤ (x-a)/(b-a) := (one_le_div (sub_pos.mpr e)).mpr (by linarith)
    simp [rayMap,fraction,min_eq_right (ab.trans bx), max_eq_right (sub_nonneg.mpr bx),
      max_eq_right (by linarith : 0≤(x-a)/(b-a)), min_eq_left frac, ha.ne']

theorem rayMap_mid {a b c d x : ℝ} (ha : 0<a) (ab : a<b) (ax : a≤x) (xb : x≤b) :
    rayMap a b c d x = c+(d-c)*((x-a)/(b-a)) := by
  have h : (x-a)/(b-a) ≤ 1 := (div_le_one (sub_pos.mpr ab)).mpr (by linarith)
  simp [rayMap,fraction,min_eq_right ax,max_eq_left (sub_nonpos.mpr xb),
    max_eq_right (div_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr ab.le)),
    min_eq_right h,ha.ne']

theorem rayMap_inverse {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (ab : a≤b) (cd : c≤d)
    (collapsed : a=b ↔ c=d) (x : ℝ) : rayMap c d a b (rayMap a b c d x) = x := by
  by_cases left : x ≤ a
  · rw [rayMap_low ab left, rayMap_low cd]
    · field_simp <;> ring
    · calc c/a*x ≤ c/a*a := mul_le_mul_of_nonneg_left left (div_nonneg hc.le ha.le)
           _ = c := by field_simp
  by_cases right : b ≤ x
  · rw [rayMap_high ha ab collapsed.mp right,rayMap_high hc cd collapsed.mpr (by linarith)]
    ring
  have ax := lt_of_not_ge left
  have xb := lt_of_not_ge right
  have h := ax.trans xb
  have k := lt_of_le_of_ne cd (fun e => h.ne (collapsed.mpr e))
  have t0 := div_nonneg (sub_nonneg.mpr ax.le) (sub_nonneg.mpr h.le)
  have t1 : (x-a)/(b-a) ≤ 1 := (div_le_one (sub_pos.mpr h)).mpr (by linarith)
  rw [rayMap_mid ha h ax.le xb.le, rayMap_mid hc k (by nlinarith [mul_nonneg (sub_nonneg.mpr k.le) t0])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr k.le) (sub_nonneg.mpr t1)])]
  field_simp [sub_ne_zero.mpr h.ne',sub_ne_zero.mpr k.ne']
  <;> ring

theorem continuous_rayMap {X : Type*} [TopologicalSpace X] {a b c d x : X → ℝ}
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c) (cd : Continuous d)
    (cx : Continuous x) (ha : ∀ p, 0 < a p) (order : ∀ p, c p ≤ d p)
    (same : ∀ p, a p=b p → c p=d p) :
    Continuous fun p => rayMap (a p) (b p) (c p) (d p) (x p) := by
  unfold rayMap
  apply Continuous.add _ (continuous_const.max (cx.sub cb))
  apply Continuous.add ((cc.div ca (fun p => (ha p).ne')).mul (cx.min ca))
  rw [continuous_iff_continuousAt]
  intro p
  by_cases e : a p = b p
  · have f := same p e
    rw [ContinuousAt]
    simp only [f,sub_self,zero_mul]
    apply squeeze_zero (fun y => mul_nonneg (sub_nonneg.mpr (order y)) (le_min zero_le_one (le_max_left _ _)))
    · intro y
      exact mul_le_of_le_one_right (sub_nonneg.mpr (order y)) (min_le_left _ _)
    · have h := (cd.sub cc).continuousAt (x:=p)
      change Tendsto (fun y => d y-c y) (𝓝 p) (𝓝 (d p-c p)) at h
      simpa only [f,sub_self] using! h
  · have k := (cx.sub ca).continuousAt.div (cb.sub ca).continuousAt (sub_ne_zero.mpr (Ne.symm e))
    exact (cd.sub cc).continuousAt.mul (continuousAt_const.min (continuousAt_const.max k))

def rayHomeomorph {a b c d : ℝ} (ha : 0<a) (hc : 0<c) (ab : a≤b) (cd : c≤d)
    (collapse : a=b ↔ c=d) : ℝ ≃ₜ ℝ where
  toFun := rayMap a b c d
  invFun := rayMap c d a b
  left_inv := rayMap_inverse ha hc ab cd collapse
  right_inv := rayMap_inverse hc ha cd ab collapse.symm
  continuous_toFun := continuous_rayMap continuous_const continuous_const continuous_const continuous_const
    continuous_id (fun _ => ha) (fun _ => cd) (fun _ => collapse.mp)
  continuous_invFun := continuous_rayMap continuous_const continuous_const continuous_const continuous_const
    continuous_id (fun _ => hc) (fun _ => ab) (fun _ => collapse.mpr)

theorem rayMap_nonneg {a b c d x : ℝ} (ha : 0<a) (hc : 0<c) (cd : c≤d) (hx : 0≤x) :
    0 ≤ rayMap a b c d x := by
  unfold rayMap
  exact add_nonneg (add_nonneg (mul_nonneg (div_nonneg hc.le ha.le) (le_min hx ha.le))
    (mul_nonneg (sub_nonneg.mpr cd) (le_min zero_le_one (le_max_left _ _)))) (le_max_left _ _)

theorem rayMap_marks {a b c d : ℝ} (ha : 0<a) (ab : a≤b) (same : a=b → c=d) :
    rayMap a b c d a = c ∧ rayMap a b c d b = d := by
  rw [rayMap_low ab le_rfl,rayMap_high ha ab same le_rfl]
  simp [ha.ne']

theorem rayMap_id {a b : ℝ} (ha : 0<a) (ab : a≤b) (x : ℝ) :
    rayMap a b a b x=x := by
  by_cases h : x ≤ a
  · rw [rayMap_low ab h]; simp [ha.ne']
  by_cases k : b ≤ x
  · rw [rayMap_high ha ab id k]; ring
  have ax := lt_of_not_ge h
  have xb := lt_of_not_ge k
  have e := ax.trans xb
  rw [rayMap_mid ha e ax.le xb.le]
  field_simp [sub_ne_zero.mpr e.ne'] <;> ring

def direction (ε : ℝ) (p : Plane) : Plane := (max ε ‖p‖)⁻¹ • p

def liftRadius (ε a b c d x : ℝ) : ℝ := ε + rayMap a b c d (max 0 (x-ε))

def mapPlane (ε : ℝ) (a b c d : Plane → ℝ) (p : Plane) : Plane :=
  let u := direction ε p
  (liftRadius ε (a u) (b u) (c u) (d u) ‖p‖ / max ε ‖p‖) • p

theorem mapPlane_inverse {ε : ℝ} (he : 0<ε) {a b c d : Plane → ℝ}
    (ha : ∀ u, 0<a u) (hc : ∀ u, 0<c u) (ab : ∀ u, a u≤b u) (cd : ∀ u, c u≤d u)
    (collapse : ∀ u, a u=b u ↔ c u=d u) (p : Plane) :
    mapPlane ε c d a b (mapPlane ε a b c d p)=p := by
  let u := direction ε p
  by_cases small : ‖p‖ ≤ ε
  · have fix (f g k l : Plane → ℝ) (pos : 0 < f u) (fg : f u ≤ g u) :
          mapPlane ε f g k l p = p := by
      change (liftRadius ε (f u) (g u) (k u) (l u) ‖p‖ / max ε ‖p‖) • p = p
      simp [liftRadius, max_eq_left small, max_eq_left (sub_nonpos.mpr small),
        rayMap_low fg pos.le, he.ne']
    rw [fix a b c d (ha u) (ab u), fix c d a b (hc u) (cd u)]
  have ep := (lt_of_not_ge small).le
  have rp := he.trans_le ep
  let y := rayMap (a u) (b u) (c u) (d u) (‖p‖-ε)
  have hy : 0 ≤ y := rayMap_nonneg (ha u) (hc u) (cd u) (sub_nonneg.mpr ep)
  have hys : 0<ε+y := by linarith
  let k := (ε+y)/‖p‖
  have hk : 0<k := div_pos hys rp
  have val : mapPlane ε a b c d p = k • p := by
    simp [mapPlane,liftRadius,k,y,u,max_eq_right ep,max_eq_right (sub_nonneg.mpr ep)]
  have dist : ‖k • p‖=ε+y := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]; dsimp [k]; field_simp
  have same : direction ε (k • p) = u := by
    unfold u direction
    rw [dist,max_eq_right (by linarith : ε≤ε+y),max_eq_right ep,smul_smul]
    congr 1
    dsimp [k]; field_simp
  rw [val]
  unfold mapPlane
  simp only [same,dist,max_eq_right (by linarith : ε≤ε+y),liftRadius,add_sub_cancel_left,
    max_eq_right hy]
  rw [show rayMap (c u) (d u) (a u) (b u) y = ‖p‖-ε from
    rayMap_inverse (ha u) (hc u) (ab u) (cd u) (collapse u) _]
  rw [smul_smul]
  convert! one_smul ℝ p using 2
  dsimp [k]
  field_simp
  <;> ring

theorem continuous_mapPlane {X : Type*} [TopologicalSpace X] {ε : ℝ} (he : 0<ε)
    {a b c d : X → Plane → ℝ} {p : X → Plane}
    (ca : Continuous (Function.uncurry a)) (cb : Continuous (Function.uncurry b))
    (cc : Continuous (Function.uncurry c)) (cd : Continuous (Function.uncurry d))
    (cp : Continuous p) (ha : ∀ t u, 0<a t u) (order : ∀ t u, c t u ≤ d t u)
    (same : ∀ t u, a t u=b t u → c t u=d t u) :
    Continuous (fun t => mapPlane ε (a t) (b t) (c t) (d t) (p t)) := by
  let u (t : X) := direction ε (p t)
  have den : Continuous (fun t => max ε ‖p t‖) := continuous_const.max cp.norm
  have nz : ∀ t, max ε ‖p t‖ ≠ 0 := fun t => (he.trans_le (le_max_left _ _)).ne'
  have cu : Continuous u := (den.inv₀ nz).smul cp
  have joint := continuous_id.prodMk cu
  exact ((continuous_const.add (continuous_rayMap (ca.comp joint) (cb.comp joint)
    (cc.comp joint) (cd.comp joint) (continuous_const.max (cp.norm.sub continuous_const))
    (fun t => ha t (u t)) (fun t => order t (u t)) (fun t => same t (u t)))).div den nz).smul cp

private def lerp (t : Time) (x y : ℝ) : ℝ := (1-t.val)*x+t.val*y

private theorem lerp_pos (t : Time) {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<lerp t x y :=
  convex_Ioi (0:ℝ) hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)

private theorem lerp_order (t : Time) {a b c d : ℝ} (hab : a≤b) (hcd : c≤d)
    (same : a=b ↔ c=d) :
    lerp t a c ≤ lerp t b d ∧ (a=b ↔ lerp t a c = lerp t b d) := by
  rcases hab.eq_or_lt with h|h
  · have k := same.mp h; simp [h,k]
  · have k := lt_of_le_of_ne hcd (fun e => h.ne (same.mpr e))
    have pos := lerp_pos t (sub_pos.mpr h) (sub_pos.mpr k)
    unfold lerp at *
    have less : (1-t.val)*a+t.val*c < (1-t.val)*b+t.val*d := by linarith only [pos]
    exact ⟨less.le,iff_of_false h.ne less.ne⟩

theorem mapPlane_id {ε : ℝ} (he : 0<ε) (a b : Plane → ℝ) (ha : ∀ u, 0<a u)
    (hab : ∀ u, a u≤b u) (p : Plane) : mapPlane ε a b a b p=p := by
  let u := direction ε p
  change ((ε+rayMap (a u) (b u) (a u) (b u) (max 0 (‖p‖-ε)))/max ε ‖p‖) • p=p
  rw [rayMap_id (ha u) (hab u)]
  have k : ε + max 0 (‖p‖-ε) = max ε ‖p‖ := by
    rcases le_total ‖p‖ ε with e|e
    · simp [max_eq_left e,max_eq_left (sub_nonpos.mpr e)]
    · simp [max_eq_right e,max_eq_right (sub_nonneg.mpr e)]
  rw [k,div_self (he.trans_le (le_max_left _ _)).ne',one_smul]

private def familyHomeo (f g : Time → Plane → Plane)
    (cf : Continuous (Function.uncurry f)) (cg : Continuous (Function.uncurry g))
    (inv : ∀ t, Function.LeftInverse (g t) (f t))
    (rinv : ∀ t, Function.RightInverse (g t) (f t)) (t : Time) : Plane ≃ₜ Plane where
  toFun := f t
  invFun := g t
  left_inv := inv t
  right_inv := rinv t
  continuous_toFun := cf.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := cg.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 400000 in

theorem radial_ambient_motion {ε : ℝ} (he : 0<ε) (a b c d : C(Plane,ℝ))
    (ha : ∀ u, 0<a u) (hc : ∀ u, 0<c u) (ab : ∀ u, a u≤b u) (cd : ∀ u, c u≤d u)
    (collapse : ∀ u, a u=b u ↔ c u=d u) (S : Set Space) :
    AmbientIsotopic S ((fun x =>
      liftPoint (mapPlane ε a b c d (planar x)) (x 2)) '' S) := by
  let c' (t : Time) (u : Plane) := lerp t (a u) (c u)
  let d' (t : Time) (u : Plane) := lerp t (b u) (d u)
  have ct : Continuous (Function.uncurry c') := by dsimp [Function.uncurry,c',lerp]; fun_prop
  have dt : Continuous (Function.uncurry d') := by dsimp [Function.uncurry,d',lerp]; fun_prop
  have hp (t : Time) (u : Plane) : 0<c' t u := lerp_pos t (ha u) (hc u)
  have law (t : Time) (u : Plane) : c' t u ≤ d' t u ∧ (a u=b u ↔ c' t u=d' t u) :=
    lerp_order t (ab u) (cd u) (collapse u)
  have mf : Continuous (fun z : Time × Plane => mapPlane ε a b (c' z.1) (d' z.1) z.2) := by
    exact continuous_mapPlane (X := Time × Plane) (a := fun _ => a) (b := fun _ => b)
      (c := fun z => c' z.1) (d := fun z => d' z.1) (p := Prod.snd) he (a.continuous.comp continuous_snd) (b.continuous.comp continuous_snd)
      (ct.comp (continuous_fst.fst.prodMk continuous_snd)) (dt.comp (continuous_fst.fst.prodMk continuous_snd))
      continuous_snd (fun _ => ha) (fun z u => (law z.1 u).1) (fun z u => (law z.1 u).2.mp)
  have mi : Continuous (fun z : Time × Plane => mapPlane ε (c' z.1) (d' z.1) a b z.2) := by
    exact continuous_mapPlane (X := Time × Plane) (c := fun _ => a) (d := fun _ => b)
      (a := fun z => c' z.1) (b := fun z => d' z.1) (p := Prod.snd) he (ct.comp (continuous_fst.fst.prodMk continuous_snd))
      (dt.comp (continuous_fst.fst.prodMk continuous_snd)) (a.continuous.comp continuous_snd)
      (b.continuous.comp continuous_snd) continuous_snd (fun z => hp z.1) (fun _ => ab)
      (fun z u => (law z.1 u).2.mpr)
  let f (t : Time) : Plane → Plane := mapPlane ε a b (c' t) (d' t)
  let g (t : Time) : Plane → Plane := mapPlane ε (c' t) (d' t) a b
  have I (t : Time) : Function.LeftInverse (g t) (f t) :=
    mapPlane_inverse (a := a) (b := b) (c := c' t) (d := d' t)
      he ha (hp t) ab (fun u => (law t u).1) (fun u => (law t u).2)
  have J (t : Time) : Function.RightInverse (g t) (f t) :=
    mapPlane_inverse (a := c' t) (b := d' t) (c := a) (d := b)
      he (hp t) ha (fun u => (law t u).1) ab (fun u => (law t u).2.symm)
  let F := familyHomeo f g mf mi I J
  have start (p : Plane) : F 0 p=p := by
    change mapPlane ε a b (c' 0) (d' 0) p=p
    have x : c' 0 = a.toFun := by funext v; simp [c',lerp]
    have y : d' 0 = b.toFun := by funext v; simp [d',lerp]
    rw [x,y]; exact mapPlane_id he a b ha ab p
  have finish : ∀ p, F 1 p = mapPlane ε a b c d p := by
    intro p; change mapPlane ε a b (c' 1) (d' 1) p=_
    have x : c' 1 = c.toFun := by funext v; simp [c',lerp]
    have y : d' 1 = d.toFun := by funext v; simp [d',lerp]
    rw [x,y]; rfl
  have result := lift_plane_motion F mf mi start S
  convert! result using 2
  congr 1
  rw [finish]

end
end Trefoil.Diagram.TwoStrand
