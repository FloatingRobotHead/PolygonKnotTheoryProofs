import TrexagonCompat
import RulingPhysicalSides

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

structure RulingFrame (K : AnalyticKnot) (a d : ℝ) where
  U : Space
  W : Space
  independent : LinearIndependent ℝ ![K.curve d-K.curve a,U,W]

namespace RulingFrame
variable {K : AnalyticKnot} {a d : ℝ} (F : RulingFrame K a d)

private def basis := basisOfLinearIndependentOfCardEqFinrank F.independent
  (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)

def coord (i : Fin 3) : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (F.basis.coord i)

private theorem coord_axes (i j : Fin 3) :
    F.coord i ((![K.curve d-K.curve a,F.U,F.W] : Fin 3 → Space) j) = if j=i then 1 else 0 := by
  have h : (F.basis : Fin 3 → Space)=![K.curve d-K.curve a,F.U,F.W] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  rw [←h]; simp [coord,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]

def site (j : Fin 3) (s : ℝ) := F.coord j (K.curve s-K.curve a)

theorem site_smooth (j : Fin 3) : ContDiff ℝ 1 (F.site j) :=
  (F.coord j).contDiff.comp ((K.analytic.contDiff (n:=1)).sub contDiff_const)

private theorem at_hit {s p : ℝ} (eq : K.curve s-K.curve a=p • (K.curve d-K.curve a)) (j : Fin 3) :
    F.site j s=p*(if (0:Fin 3)=j then 1 else 0) := by
  change F.coord j (K.curve s-K.curve a)=_
  rw [eq,map_smul]; exact congrArg (fun v : ℝ => p*v) (F.coord_axes j 0)

private theorem hit_deriv {s p v l : ℝ}
    (tan : deriv K.curve s=v • (K.curve d-K.curve a)+l • (F.U+p • F.W)) (j : Fin 3) :
    deriv (F.site j) s = v*(if (0:Fin 3)=j then 1 else 0) +
      l*((if (1:Fin 3)=j then 1 else 0)+p*(if (2:Fin 3)=j then 1 else 0)) := by
  have diff := (F.coord j).hasFDerivAt.comp_hasDerivAt s
    ((K.analytic s trivial).differentiableAt.hasDerivAt.sub_const (K.curve a))
  change HasDerivAt (F.site j) _ s at diff
  rw [diff.deriv,tan,map_add,map_smul,map_smul,map_add,map_smul]
  change v*F.coord j (K.curve d-K.curve a)+l*(F.coord j F.U+p*F.coord j F.W)=_
  rw [show F.coord j (K.curve d-K.curve a)=_ from F.coord_axes j 0,
    show F.coord j F.U=_ from F.coord_axes j 1,show F.coord j F.W=_ from F.coord_axes j 2]

theorem original_shortcut_sides_with_fraction_derivative {i p li ld vi vd : ℝ}
    (ai : a < i) (id' : i<d) (hp : p ∈ Ioo 0 1) (lin : li ≠ 0) (ldn : ld ≠ 0)
    (hit : K.curve i=edge (K.curve a) (K.curve d) p)
    (di : deriv K.curve i=vi • (K.curve d-K.curve a)+li • (F.U+p • F.W))
    (dd : deriv K.curve d=vd • (K.curve d-K.curve a)+ld • (F.U+F.W)) :
    ∃ (u fraction : ℝ → ℝ), u d=i ∧ fraction d=p ∧ DifferentiableAt ℝ u d ∧
      DifferentiableAt ℝ fraction d ∧
      ∀ᶠ s in 𝓝[≠] d, a<u s ∧ u s<s ∧ fraction s ∈ Ioo 0 1 ∧
        F.coord 0 (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))=0 ∧
        F.coord 1 (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))=0 ∧
        0<(s-d)*(ld*F.coord 2 (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))) := by
  have siteI := F.at_hit (s:=i) (p:=p) (by rw [hit]; unfold edge; module)
  have siteD := F.at_hit (s:=d) (p:=1) (by simp)
  have derivI := F.hit_deriv di
  have derivD := F.hit_deriv (p:=1) (by simpa using! dd)
  obtain ⟨u,f,u0,f0,du,df,project,_unique,height⟩ :=
    projected_shortcut_crossing_with_fraction_derivative (F.site 0) (F.site 1) (F.site 2) hp lin
      (F.site_smooth 0) (F.site_smooth 1) (F.site_smooth 2)
      (by simpa using! siteI 0) (by simpa using! siteI 1) (by simpa using! siteI 2)
      (by simpa using! siteD 0) (by simpa using! siteD 1) (by simpa using! siteD 2)
      (by simpa using! derivI 1) (by simpa using! derivI 2) (by simpa using! derivD 1) (by simpa using! derivD 2)
  let H (s : ℝ) := f s*(F.site 2 s-p*F.site 1 s)-(F.site 2 (u s)-p*F.site 1 (u s))
  have h0 : H d=0 := by simp [H,u0,siteI,siteD]
  have positive := physical_side_sign hp ldn h0 height
  have above := continuousAt_const.eventually_lt du.continuousAt (u0.symm ▸ ai)
  have below := du.continuousAt.eventually_lt (continuousAt_id (x:=d)) (show u d < d by rwa [u0])
  refine ⟨u,f,u0,f0,du,df,?_⟩
  filter_upwards [project.filter_mono nhdsWithin_le_nhds,positive,
    above.filter_mono nhdsWithin_le_nhds,below.filter_mono nhdsWithin_le_nhds] with s pr sign l r
  have coords (j : Fin 3) : F.coord j (edge (K.curve a) (K.curve s) (f s)-K.curve (u s)) =
      f s*F.site j s-F.site j (u s) := by
    rw [show edge (K.curve a) (K.curve s) (f s)-K.curve (u s)=
      f s • (K.curve s-K.curve a)-(K.curve (u s)-K.curve a) by unfold edge; module,
      map_sub,map_smul]; rfl
  refine ⟨l,r,pr.1,by rw [coords,pr.2.1,sub_self],by rw [coords,pr.2.2,sub_self],?_⟩
  rw [coords]
  have eq : H s=f s*F.site 2 s-F.site 2 (u s) := by dsimp [H]; linear_combination -p*pr.2.2
  rwa [←eq]

theorem original_shortcut_sides {i p li ld vi vd : ℝ}
    (ai : a < i) (id' : i<d) (hp : p ∈ Ioo 0 1) (lin : li ≠ 0) (ldn : ld ≠ 0)
    (hit : K.curve i=edge (K.curve a) (K.curve d) p)
    (di : deriv K.curve i=vi • (K.curve d-K.curve a)+li • (F.U+p • F.W))
    (dd : deriv K.curve d=vd • (K.curve d-K.curve a)+ld • (F.U+F.W)) :
    ∃ (u fraction : ℝ → ℝ), u d=i ∧ fraction d=p ∧ DifferentiableAt ℝ u d ∧
      ∀ᶠ s in 𝓝[≠] d, a<u s ∧ u s<s ∧ fraction s ∈ Ioo 0 1 ∧
        F.coord 0 (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))=0 ∧
        F.coord 1 (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))=0 ∧
        0<(s-d)*(ld*F.coord 2 (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))) := by
  obtain ⟨u,f,hu,hf,du,_df,sides⟩ :=
    F.original_shortcut_sides_with_fraction_derivative ai id' hp lin ldn hit di dd
  exact ⟨u,f,hu,hf,du,sides⟩

end RulingFrame
end
end Trefoil.Nondevelopable
