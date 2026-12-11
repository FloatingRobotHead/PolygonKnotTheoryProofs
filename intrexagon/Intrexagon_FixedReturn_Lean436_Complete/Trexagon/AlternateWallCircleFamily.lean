import TrexagonCompat
import AlternateWallCircle
import Mathlib.Topology.CompactOpen

namespace Trefoil.Tangle
open Set Topology
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩

theorem triangleCircle_continuous_family {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    (A B C : X → Time → Space)
    (ac : Continuous (fun p : X × Time => A p.1 p.2))
    (bc : Continuous (fun p : X × Time => B p.1 p.2))
    (cc : Continuous (fun p : X × Time => C p.1 p.2))
    (ab : ∀ x, A x 1=B x 0) (bcross : ∀ x, B x 1=C x 0) (ca : ∀ x, C x 1=A x 0) :
    Continuous (fun p : X × AddCircle (3:ℝ) => triangleCircle (A p.1) (B p.1) (C p.1) p.2) := by
  let clip : ℝ → Time := projIcc 0 1 zero_le_one
  have ct : Continuous clip := continuous_projIcc
  have c0 : clip 0=0 := projIcc_of_mem _ (0:Time).property
  have c1 : clip 1=1 := projIcc_of_mem _ (1:Time).property
  let arcs (P : X → Time → Space) (h : Continuous (fun p : X × Time => P p.1 p.2)) (u : Time) : C(X,Space) :=
    ⟨fun x => P x u,h.comp (continuous_id.prodMk continuous_const)⟩
  have arcContinuous (P) (h) : Continuous (arcs P h) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (h.comp continuous_swap)
  let suffix (t : ℝ) := if 1≤t then arcs B bc (clip (t-1)) else arcs A ac (clip t)
  let F (t : ℝ) := if 2≤t then arcs C cc (clip (t-2)) else suffix t
  have cs : Continuous suffix :=
    ((arcContinuous B bc).comp (ct.comp (continuous_id.sub continuous_const))).if_le
      ((arcContinuous A ac).comp ct) continuous_const continuous_id (by
        intro t ht; change (1:ℝ)=t at ht; subst t; apply ContinuousMap.ext; intro x
        simpa [arcs,c0,c1] using! (ab x).symm)
  have cf : Continuous F :=
    ((arcContinuous C cc).comp (ct.comp (continuous_id.sub continuous_const))).if_le cs
      continuous_const continuous_id (by
        intro t ht; change (2:ℝ)=t at ht; subst t
        norm_num [suffix,c0,c1]; apply ContinuousMap.ext; intro x; exact (bcross x).symm)
  have closed : F 0=F 3 := by norm_num [F,suffix,c0,c1]; apply ContinuousMap.ext; intro x; exact (ca x).symm
  let f : AddCircle (3:ℝ) → C(X,Space) := AddCircle.liftIco 3 0 F
  have hf : Continuous f := AddCircle.liftIco_zero_continuous closed cf.continuousOn
  have whole : Continuous (fun p : X × AddCircle (3:ℝ) => f p.2 p.1) :=
    continuous_eval.comp ((hf.comp continuous_snd).prodMk continuous_fst)
  apply whole.congr
  rintro ⟨x,w⟩
  let e := AddCircle.equivIco (3:ℝ) 0
  let t := (e w).val
  have ht : t∈Ico (0:ℝ) 3 := by simpa [t,e] using! (e w).property
  have repr : (t : AddCircle (3:ℝ))=w := e.symm_apply_apply w
  change f w x=triangleCircle (A x) (B x) (C x) w
  rw [←repr]
  unfold f triangleCircle
  rw [AddCircle.liftIco_zero_coe_apply ht,AddCircle.liftIco_zero_coe_apply ht]
  by_cases h2 : 2≤t <;> by_cases h1 : 1≤t <;> simp [F,suffix,h2,h1,arcs,clip]

end
end Trefoil.Tangle
