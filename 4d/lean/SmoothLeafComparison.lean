import LeafStripShrink
namespace KnotRemanence.MarkedPlane
open Set Filter Topology CompactChartMotion Oriented.EdgeStrip
open scoped ContDiff
noncomputable section

/-- A tubular plane chart along an arbitrary compact regular embedded smooth
arc, built using its smoothly extended parametrization and two oriented normals. -/
theorem chart_of_arc (f : ℝ → ProjectionPlane) (smooth : ContDiff ℝ ∞ f) {a b : ℝ}
    (ab : a<b) (reg : ∀ x ∈ Icc a b, deriv f x ≠ 0) (inj : InjOn f (Icc a b)) :
    ∃ C : OpenPartialHomeomorph ProjectionPlane ProjectionPlane, Icc a b ×ˢ ({0}:Set ℝ) ⊆ C.source ∧
      (∀ x, C (x,0) = f x) ∧ ContDiff ℝ ∞ (C : ProjectionPlane → ProjectionPlane) ∧
      (∀ q ∈ C.target, ContDiffAt ℝ ∞ (C.symm : ProjectionPlane → ProjectionPlane) q) := by
  let n (x : ℝ) (u : ℝ) := f x + u • turn (deriv f x)
  have ns x : ContDiff ℝ ∞ (n x) := by unfold n; fun_prop
  have d x : deriv (n x) 0 = turn (deriv f x) := by
    have hd := (((hasDerivAt_id (0:ℝ)).smul_const (turn (deriv f x))).const_add (f x)).deriv
    simpa only [one_smul,id_eq,n] using hd
  have pos {u : ProjectionPlane} (nz : u ≠ 0) : 0 < pullPlaneDet u (turn u) := by
    change 0 < u.1*u.1 - u.2*(-u.2)
    by_contra! h
    exact nz (Prod.ext (by change u.1 = 0; nlinarith [sq_nonneg u.1,sq_nonneg u.2])
      (by change u.2 = 0; nlinarith [sq_nonneg u.1,sq_nonneg u.2]))
  obtain ⟨C,eq,src,_,inv,ax,_,_⟩ := two_ended_chart smooth (ns a) (ns b) ab reg inj
    (by simp [n]) (by simp [n])
    (by rw [d,d]; exact mul_pos (pos (reg a ⟨le_rfl,ab.le⟩)) (pos (reg b ⟨ab.le,le_rfl⟩)))
  exact ⟨C,src,ax,eq ▸ Oriented.EdgeStrip.smooth smooth (ns a) (ns b) a b,inv⟩

/-- Two smooth leaf edges that already coincide on an initial collar can be
matched along their whole closed intervals by a global plane motion. Any
closed protected set which misses their interiors and free tips is fixed at
all times; it can contain the root and the entire previously aligned tree. -/
theorem align_smooth_leaf_edges (f g : ℝ → ProjectionPlane) (fs : ContDiff ℝ ∞ f) (gs : ContDiff ℝ ∞ g)
    {a b : ℝ} (ab : a<b) (fr : ∀ x ∈ Icc a b, deriv f x ≠ 0) (gr : ∀ x ∈ Icc a b, deriv g x ≠ 0)
    (fi : InjOn f (Icc a b)) (gi : InjOn g (Icc a b)) {c : ℝ} (ac : a<c) (cb : c≤b)
    (collar : EqOn f g (Icc a c)) (K : Set ProjectionPlane) (closed : IsClosed K)
    (clearF : ∀ x ∈ Ioc a b, f x ∉ K) (clearG : ∀ x ∈ Ioc a b, g x ∉ K) :
    ∃ H : AmbientIsotopy ProjectionPlane, (∀ t x, x ∈ K → H.homeomorph t x = x) ∧
      ∀ x ∈ Icc a b, H.homeomorph 1 (f x) = g x := by
  obtain ⟨C,srcC,axisC,_,_⟩ := chart_of_arc f fs ab fr fi
  obtain ⟨D,srcD,axisD,_,_⟩ := chart_of_arc g gs ab gr gi
  let l := (a+c)/2
  have al : a < l := by dsimp [l]; linarith
  have lc : l < c := by dsimp [l]; linarith
  have lb : l < b := lc.trans_le cb
  let α := (c-l)/(b-l)
  have hp : 0 < α := div_pos (sub_pos.mpr lc) (sub_pos.mpr lb)
  have hle : α ≤ 1 := (div_le_one (sub_pos.mpr lb)).mpr (sub_le_sub_right cb l)
  have allowed (Z : OpenPartialHomeomorph ProjectionPlane ProjectionPlane) (z : ℝ → ProjectionPlane)
      (ax : ∀ x, Z (x,0) = z x) (clear : ∀ x ∈ Ioc a b, z x ∉ K) :
      Z '' (Icc l b ×ˢ ({0}:Set ℝ)) ⊆ Kᶜ := by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain rfl : y=0 := hy
    exact ax x ▸ clear x ⟨al.trans_le hx.1,hx.2⟩
  obtain ⟨F,supF,hF,_⟩ := shrink_in_chart C al lb hp hle srcC closed.isOpen_compl (allowed C f axisC clearF)
  obtain ⟨G,supG,hG,_⟩ := shrink_in_chart D al lb hp hle srcD closed.isOpen_compl (allowed D g axisD clearG)
  have inCollar (x : ℝ) (hx : x ∈ Icc a b) : leafClock l α x ∈ Icc a c := by
    unfold leafClock
    split_ifs with h
    · exact ⟨hx.1,h.trans lc.le⟩
    · have hl : 0 ≤ x-l := sub_nonneg.mpr (le_of_not_ge h)
      have end_ : α*(b-l) = c-l := div_mul_cancel₀ _ (sub_ne_zero.mpr lb.ne')
      have upper := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 l) hp.le
      exact ⟨by linarith [mul_nonneg hp.le hl],by linarith⟩
  refine ⟨F.trans G.symm,fun t x hx => ?_,fun x hx => ?_⟩
  · change (G.homeomorph t).symm (F.homeomorph t x) = x
    rw [supF t x (by simpa using hx)]
    exact (G.homeomorph t).symm_apply_eq.mpr (supG t x (by simpa using hx)).symm
  · apply (G.homeomorph 1).symm_apply_eq.mpr
    calc
      F.homeomorph 1 (f x) = f (leafClock l α x) := by simpa only [axisC] using hF x hx
      _ = g (leafClock l α x) := collar (inCollar x hx)
      _ = G.homeomorph 1 (g x) := by simpa only [axisD] using (hG x hx).symm

end
end KnotRemanence.MarkedPlane
#print axioms KnotRemanence.MarkedPlane.align_smooth_leaf_edges
