import LocalizedPlaneGerms
import PositivePlaneFactors
namespace KnotRemanence.MarkedPlane
open Set Filter Metric Topology
open scoped NNReal
noncomputable section

/-- Realize a local change, throughout the motion fixing a prescribed set,
and equal to the identity off the given support. -/
def RelativeGerm (p : ProjectionPlane) (u A : Set ProjectionPlane) (F : ProjectionPlane → ProjectionPlane) : Prop :=
  ∃ H : AmbientIsotopy ProjectionPlane, (∀ᶠ x in 𝓝 p, H.homeomorph 1 x = F x) ∧
    ∀ t x, x ∉ u ∨ x ∈ A → H.homeomorph t x = x

theorem RelativeGerm.comp {p u A} {F G : ProjectionPlane → ProjectionPlane}
    (hF : RelativeGerm p u A F) (hG : RelativeGerm p u A G) (fix : F p = p) (cont : ContinuousAt F p) :
    RelativeGerm p u A (G ∘ F) := by
  obtain ⟨H,he,hf⟩ := hF
  obtain ⟨G,ge,gf⟩ := hG
  have tend : Tendsto F (𝓝 p) (𝓝 p) := by simpa only [fix] using cont.tendsto
  exact ⟨H.trans G,by filter_upwards [he,tend.eventually ge] with x a b using (congrArg (G.homeomorph 1) a).trans b,
    fun t x hx => (congrArg (G.homeomorph t) (hf t x hx)).trans (gf t x hx)⟩

theorem relative_small (F : ProjectionPlane → ProjectionPlane) (p : ProjectionPlane)
    (fix : F p = p) {T : PlaneMap} (der : HasStrictFDerivAt F T p)
    (near : ‖T - ContinuousLinearMap.id ℝ ProjectionPlane‖ < 1)
    {u A : Set ProjectionPlane} (hu : u ∈ 𝓝 p) (fa : ∀ᶠ x in 𝓝 p, x ∈ A → F x = x) :
    RelativeGerm p u A F := by
  classical
  let v := F-id
  have hder := der.sub (hasStrictFDerivAt_id (𝕜 := ℝ) p)
  obtain ⟨k,hk,smallK⟩ := exists_between (show ‖T - ContinuousLinearMap.id ℝ ProjectionPlane‖₊ < 1 from near)
  obtain ⟨s,hs,lip⟩ := hder.exists_lipschitzOnWith_of_nnNorm_lt k hk
  change LipschitzOnWith k v s at lip
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem hu fa))
  let D := ball p (r/2)
  let E := (ball p r)ᶜ ∪ A
  let d := fun x => if x ∈ D then v x else 0
  have inner : D ⊆ ball p r := Metric.ball_subset_ball (by linarith)
  have inS {x} (hx : x ∈ D) : x ∈ s := (inside (inner hx)).1
  have atP : p ∈ D := Metric.mem_ball_self (by positivity)
  have zeroE {y} (hy : y ∈ E) : d y = 0 := by
    by_cases h : y ∈ D
    · have a : y ∈ A := hy.resolve_left (fun h' => h' (inner h))
      simp [d,h,v,(inside (inner h)).2.2 a]
    · simp [d,h]
  have mixed {x y} (hx : x ∈ D) (hy : y ∈ E) : dist (v x) 0 ≤ (k:ℝ)*dist x y := by
    by_cases yy : y ∈ ball p r
    · have a : y ∈ A := hy.resolve_left (fun h' => h' yy)
      have vy : v y = 0 := sub_eq_zero.mpr ((inside yy).2.2 a)
      simpa only [vy] using lip.dist_le_mul x (inS hx) y (inside yy).1
    · have vp : v p = 0 := sub_eq_zero.mpr fix
      have est := lip.dist_le_mul x (inS hx) p (inS atP)
      rw [vp] at est
      apply est.trans (mul_le_mul_of_nonneg_left _ k.coe_nonneg)
      change dist x p < r/2 at hx
      change ¬dist y p < r at yy
      linarith [dist_triangle y x p,dist_comm x y]
  have ld : LipschitzOnWith k d (D ∪ E) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rcases hx with h | h <;> rcases hy with g | g
    · simpa [d,h,g] using lip.dist_le_mul x (inS h) y (inS g)
    · rw [zeroE g,show d x = v x from ite_eq_left h];exact mixed h g
    · rw [zeroE h,show d y = v y from ite_eq_left g,dist_comm,dist_comm x y];exact mixed g h
    · rw [zeroE h,zeroE g,dist_self]; positivity
  obtain ⟨H,act⟩ := extend_displacement _ d smallK ld
  refine ⟨H,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds p (by positivity : 0 < r/2)] with x hx
    have hd : x ∈ D := hx
    rw [act 1 x (Or.inl hd)]; simp [d,hd,v]
  · intro t x hx
    have h : x ∈ E := hx.imp_left (fun n mem => n (inside mem).2.1)
    rw [act t x (Or.inr h),zeroE h]; simp

private abbrev axis : Set ProjectionPlane := {p | p.2 = 0}
def tri (b d : ℝ) : PlaneMap :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  x.prod 0 + b • y.prod 0 + d • (0 : ProjectionPlane →L[ℝ] ℝ).prod y

theorem tri_apply (b d : ℝ) (x : ProjectionPlane) :
    tri b d x = (x.1 + b*x.2,d*x.2) := by ext <;> simp [tri]

theorem triangular_germ_induction (ε : ℝ) (hε : 0<ε) (Good : PlaneMap → Prop)
    (near : ∀ T : PlaneMap, (∀ x : ProjectionPlane, x.2=0 → T x=x) →
       ‖T-ContinuousLinearMap.id ℝ ProjectionPlane‖<ε → Good T)
    (comp : ∀ A B : PlaneMap, Good A → Good B → Good (B.comp A))
    (b d : ℝ) (pos : 0<d) : Good (tri b d) := by
  let IdP := ContinuousLinearMap.id ℝ ProjectionPlane
  let fix := fun T : PlaneMap => ∀ x ∈ axis, T x = x
  let v (t : unitInterval) := (1-(t:ℝ)) + (t:ℝ)*d
  let w (t : unitInterval) := (t:ℝ)*b
  have pv (t : unitInterval) : 0<v t := by
    rcases eq_or_lt_of_le t.2.1 with eq|lt
    · simp [v,←eq]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos lt pos)
  let F := fun t => tri (w t) (v t)
  let G := fun t => tri (-w t/v t) (v t)⁻¹
  have cv : Continuous v := by unfold v;fun_prop
  have cw : Continuous w := by unfold w;fun_prop
  have conF : Continuous F := by unfold F tri; fun_prop
  have conG : Continuous G := by
    have ctri {a g : unitInterval → ℝ} (ha : Continuous a) (hg : Continuous g) : Continuous (fun t => tri (a t) (g t)) := by unfold tri;fun_prop
    exact ctri (cw.neg.div cv (fun t => (pv t).ne')) (cv.inv₀ (fun t => (pv t).ne'))
  have inv (t) : (F t).comp (G t) = IdP ∧ (G t).comp (F t) = IdP := by
    have nn := (pv t).ne'
    constructor <;> apply ContinuousLinearMap.ext <;> rintro ⟨x,y⟩ <;>
      rw [ContinuousLinearMap.comp_apply] <;>
      simp only [F,G,tri_apply,IdP,ContinuousLinearMap.id_apply,Prod.mk.injEq] <;> constructor <;> field_simp <;> ring
  have stay (s t) : fix ((F s).comp (G t)) := by
    rintro ⟨a,c⟩ (hc : c=0); subst c
    simp [F,G,ContinuousLinearMap.comp_apply,tri_apply]
  have first : F 0 = IdP := by apply ContinuousLinearMap.ext;intro x;ext <;> simp [F,w,v,tri_apply,IdP]
  have last : F 1 = tri b d := by simp [F,w,v]
  rw [←last]
  exact plane_path_induction_radius ε hε Good fix near comp F G conF conG (fun t => (inv t).1) (fun t => (inv t).2)
    stay (first ▸ near IdP (fun _ _ => rfl) (by simpa [IdP] using hε))

private theorem tri_rel {u : Set ProjectionPlane} (hu : u ∈ 𝓝 (0:ProjectionPlane))
    (b d : ℝ) (pos : 0<d) : RelativeGerm 0 u axis (tri b d) := by
  let IdP := ContinuousLinearMap.id ℝ ProjectionPlane
  let Good := fun T : PlaneMap => RelativeGerm 0 u axis T
  let fix := fun T : PlaneMap => ∀ x ∈ axis, T x = x
  have near (T : PlaneMap) (same : fix T) (ht : ‖T-IdP‖<1) : Good T :=
    relative_small T 0 (map_zero _) T.hasStrictFDerivAt ht hu (Eventually.of_forall same)
  have comp (F G : PlaneMap) (hf : Good F) (hg : Good G) : Good (G.comp F) :=
    hf.comp hg (map_zero _) F.continuous.continuousAt
  exact triangular_germ_induction 1 zero_lt_one Good near comp b d pos

/-- An orientation-preserving chart fixing the horizontal axis as a germ
extends with support in the requested neighborhood and fixes the entire
axis pointwise at all times. -/
theorem relative_axis_germ (F : ProjectionPlane → ProjectionPlane)
    (T : ProjectionPlane ≃L[ℝ] ProjectionPlane) (fix : F 0=0)
    (diff : HasStrictFDerivAt F T.toContinuousLinearMap 0)
    (hq : T (1,0)=(1,0)) (pos : 0<pullPlaneDet (T (1,0)) (T (0,1)))
    (fa : ∀ᶠ x in 𝓝 (0:ProjectionPlane), x.2=0 → F x=x) {u : Set ProjectionPlane} (hu : u∈𝓝 0) :
    RelativeGerm 0 u {x | x.2=0} F := by
  let b := (T (0,1)).1
  let d := (T (0,1)).2
  have hmat : T.toContinuousLinearMap = tri b d := by
    apply ContinuousLinearMap.ext; rintro ⟨a,c⟩
    have decomp : ((a,c):ProjectionPlane) = a • (1,0)+ c • (0,1) := by ext <;> simp
    have eq := congrArg T decomp
    rw [map_add,map_smul,map_smul,hq] at eq
    change T (a,c)=_
    rw [eq,tri_apply];ext <;> simp [b,d,mul_comm]
  have hd : 0<d := by simpa [d,hq,pullPlaneDet] using pos
  have fixedLine (x : ProjectionPlane) (hx : x.2=0) : T x = x := by
    change T.toContinuousLinearMap x=x
    rw [hmat,tri_apply];ext <;> simp [hx]
  let g (x : ProjectionPlane) := T.symm (F x)
  have gd : HasStrictFDerivAt g (ContinuousLinearMap.id ℝ ProjectionPlane) 0 := by
    have dh := T.symm.toContinuousLinearMap.hasStrictFDerivAt.comp 0 diff
    apply dh.congr_fderiv
    apply ContinuousLinearMap.ext;intro x;exact T.symm_apply_apply x
  have gf : g 0=0 := by simp [g,fix]
  have gline : ∀ᶠ x in 𝓝 (0:ProjectionPlane), x∈axis → g x=x := by
    filter_upwards [fa] with x h hx
    change T.symm (F x)=x
    rw [h hx]; exact T.injective ((T.apply_symm_apply x).trans (fixedLine x hx).symm)
  have sm := relative_small g 0 gf gd (by simp) hu gline
  have lin := tri_rel hu b d hd
  rw [←hmat] at lin
  have total := sm.comp lin gf gd.continuousAt
  convert total using 1
  exact funext fun x => (T.apply_symm_apply (F x)).symm

/-- Change one transverse branch into the other while fixing the entire
horizontal branch, including the transition from the local chart to the identity. -/
theorem repair_transverse_axis (f g : ℝ → ProjectionPlane) {v w : ProjectionPlane}
    (df : HasStrictDerivAt f v 0) (dg : HasStrictDerivAt g w 0) (f0 : f 0=0) (g0 : g 0=0)
    (orient : 0<v.2*w.2) {u : Set ProjectionPlane} (hu : u∈𝓝 0) :
    ∃ H : AmbientIsotopy ProjectionPlane, (∀ᶠ t in 𝓝 (0:ℝ), H.homeomorph 1 (f t) = g t) ∧
      ∀ t x, x∉u ∨ x.2=0 → H.homeomorph t x=x := by
  let line := fun t : ℝ => ((t,0):ProjectionPlane)
  have dl : HasStrictDerivAt line (1,0) 0 :=
    (hasStrictDerivAt_id (0:ℝ)).prodMk (hasStrictDerivAt_const (0:ℝ) (0:ℝ))
  obtain ⟨C,_,ctr,ax,fg,T,dt,sg⟩ := transverse_branch_comparison line f line g 0 0 _ _ _ _
    dl df dl dg (show (0:ProjectionPlane)=f 0 from f0.symm) (show (0:ProjectionPlane)=g 0 from g0.symm)
    (by simpa [pullPlaneDet] using orient)
  have c0 : C (0:ProjectionPlane)=0 := ctr
  have dc : HasStrictFDerivAt (C : ProjectionPlane → ProjectionPlane) T.toContinuousLinearMap 0 := dt
  have same : (fun t => C (line t)) =ᶠ[𝓝 0] line := ax.mono (fun _ h => h.2)
  have first : T (1,0)=(1,0) := by
    have h := dc.hasFDerivAt.comp_hasDerivAt (f:=line) 0 dl.hasDerivAt
    exact h.unique (dl.hasDerivAt.congr_of_eventuallyEq same)
  have allLine : ∀ᶠ x in 𝓝 (0:ProjectionPlane), x.2=0 → C x=x := by
    have tend : Tendsto (fun x : ProjectionPlane => x.1) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
    filter_upwards [tend.eventually same] with x hx z
    have eq : line x.1 = x := Prod.ext rfl z.symm
    simpa only [eq] using hx
  obtain ⟨H,h,out⟩ := relative_axis_germ _ T c0 dc first (sg (1,0) (0,1) (by norm_num [pullPlaneDet])) allLine hu
  have tend : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [f0] using df.hasDerivAt.continuousAt.tendsto
  exact ⟨H,by filter_upwards [tend.eventually h,fg] with t a b using a.trans b.2,out⟩

#print axioms relative_small
#print axioms repair_transverse_axis
end
end KnotRemanence.MarkedPlane
