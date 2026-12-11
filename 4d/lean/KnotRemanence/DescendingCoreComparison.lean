module

public import KnotRemanence.DescendingPlanarCore
public import KnotRemanence.DescendingParameters
public import Mathlib.Topology.Homeomorph.Quotient

@[expose] public section
namespace KnotRemanence
open Set Topology
noncomputable section

variable {A B : Type*} {P : PlanarPairedCurve A} {Q : PlanarPairedCurve B}
variable {sP : A → Bool} {sQ : B → Bool}

/-- A correspondence of the marked singular visits. Ordinary crossings
are free to use different labels and different locations. -/
structure SingularVisitAlignment (P : PlanarPairedCurve A) (Q : PlanarPairedCurve B)
    (sP : A → Bool) (sQ : B → Bool) where
  parameters : ℝ ≃ₜ ℝ
  increasing : StrictMono parameters
  labels : {i : A // sP i = true} ≃ {j : B // sQ j = true}
  paired : ∀ i e, parameters (P.endpoints (i.1,e)) = Q.endpoints ((labels i).1,e)

theorem SingularVisitAlignment.image_core_subset
    (H : SingularVisitAlignment P Q sP sQ) (r x : ℝ)
    (hx : x ∈ P.planarCore sP r) :
    H.parameters x ∈ Q.planarCore sQ (H.parameters r) := by
  rcases hx with hx | ⟨⟨j,e⟩,he⟩
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    refine Or.inl (mem_iUnion.mpr ⟨H.labels j,?_⟩)
    refine ⟨⟨H.increasing.monotone hj.1.1,?_⟩,?_⟩
    · rw [← H.paired]
      exact H.increasing.monotone hj.1.2
    · apply mem_iInter.mpr
      intro k
      apply mem_iInter.mpr
      intro f
      apply mem_iInter.mpr
      intro hk
      apply mem_iInter.mpr
      intro hkj
      let i := H.labels.symm ⟨k,hk⟩
      have hki : H.parameters (P.endpoints (i.1,f)) = Q.endpoints (k,f) := by
        rw [H.paired]
        simp [i]
      have hlt : P.endpoints (i.1,f) < P.endpoints (j.1,false) :=
        H.increasing.lt_iff_lt.mp (by rwa [hki,H.paired])
      have hlow := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hj.2 i.1) f) i.2) hlt
      have hle : H.parameters (P.endpoints (i.1,f)) ≤ H.parameters x :=
        H.increasing.monotone hlow
      rwa [hki] at hle
  · exact Or.inr ⟨(H.labels j,e),(H.paired j e).symm.trans (congrArg H.parameters he)⟩

def SingularVisitAlignment.symm (H : SingularVisitAlignment P Q sP sQ) :
    SingularVisitAlignment Q P sQ sP where
  parameters := H.parameters.symm
  increasing := by
    intro x y h
    apply H.increasing.lt_iff_lt.mp
    simpa only [H.parameters.apply_symm_apply] using h
  labels := H.labels.symm
  paired j e := by
    apply H.parameters.injective
    rw [H.parameters.apply_symm_apply,H.paired,H.labels.apply_symm_apply]

theorem SingularVisitAlignment.core_mem_iff (H : SingularVisitAlignment P Q sP sQ)
    (r x : ℝ) : x ∈ P.planarCore sP r ↔ H.parameters x ∈ Q.planarCore sQ (H.parameters r) := by
  refine ⟨H.image_core_subset r x,fun h => ?_⟩
  have h' := H.symm.image_core_subset (H.parameters r) (H.parameters x) h
  simpa only [SingularVisitAlignment.symm,H.parameters.symm_apply_apply] using h'

theorem SingularVisitAlignment.core_fibers_forward (H : SingularVisitAlignment P Q sP sQ)
    (hc : P.FirstVisitClear sP) (hq : Q.FirstVisitClear sQ) (r : ℝ)
    {x y : ℝ} (hx : x ∈ P.planarCore sP r) (h : P.curve x = P.curve y) :
    Q.curve (H.parameters x) = Q.curve (H.parameters y) := by
  rw [Q.planarCore_fibers sQ hq _ (H.image_core_subset r x hx)]
  rcases (P.planarCore_fibers sP hc r hx).mp h with hxy | ⟨j,e,hj,hx',hy'⟩
  · exact Or.inl (congrArg H.parameters hxy)
  · let i : {i : A // sP i = true} := ⟨j,hj⟩
    exact Or.inr ⟨(H.labels i).1,e,(H.labels i).2,
      (congrArg H.parameters hx').trans (H.paired i e),
      (congrArg H.parameters hy').trans (H.paired i (!e))⟩

/-- The projected cores for aligned chord data are homeomorphic with
their marked vertices respected, regardless of the ordinary crossings. -/
def SingularVisitAlignment.coreHomeomorph [Finite A] [Finite B]
    (H : SingularVisitAlignment P Q sP sQ) (hc : P.FirstVisitClear sP)
    (hq : Q.FirstVisitClear sQ) (r : ℝ) :
    (P.curve '' P.planarCore sP r) ≃ₜ (Q.curve '' Q.planarCore sQ (H.parameters r)) := by
  let E := H.parameters.subtype (H.core_mem_iff r)
  let T := Homeomorph.Quotient.congr (rX := P.planarCoreSetoid sP hc r)
    (rY := Q.planarCoreSetoid sQ hq (H.parameters r)) E (fun x y => by
      change (P.planarCoreSetoid sP hc r).r x y ↔
        (Q.planarCoreSetoid sQ hq (H.parameters r)).r (E x) (E y)
      have hPX := P.planarCore_fibers sP hc r (y := y.1) x.2
      have hQX := Q.planarCore_fibers sQ hq (H.parameters r) (y := H.parameters y.1)
        (H.image_core_subset r x.1 x.2)
      change (P.curve x.1 = P.curve y.1 ↔ (P.planarCoreSetoid sP hc r).r x y) at hPX
      change (Q.curve (H.parameters x.1) = Q.curve (H.parameters y.1) ↔
        (Q.planarCoreSetoid sQ hq (H.parameters r)).r (E x) (E y)) at hQX
      rw [← hPX,← hQX]
      refine ⟨H.core_fibers_forward hc hq r x.2,fun h => ?_⟩
      have h' := H.symm.core_fibers_forward hq hc (H.parameters r)
        (H.image_core_subset r x.1 x.2) h
      simpa only [SingularVisitAlignment.symm,H.parameters.symm_apply_apply] using h')
  exact (P.planarCoreHomeomorph sP hc r).symm.trans
    (T.trans (Q.planarCoreHomeomorph sQ hq (H.parameters r)))

/-- Matching the chord labels and the order of their ends supplies the
increasing parameter alignment used by the core comparison. -/
theorem SingularVisitAlignment.of_endpoint_order [Finite A]
    (labels : {j : A // sP j = true} ≃ {j : B // sQ j = true})
    (h : ∀ (i j : {j : A // sP j = true}) (f g : Bool),
      P.endpoints (i.1,f) < P.endpoints (j.1,g) →
      Q.endpoints ((labels i).1,f) < Q.endpoints ((labels j).1,g)) :
    Nonempty (SingularVisitAlignment P Q sP sQ) := by
  let J := {j : A // sP j = true} × Bool
  let x (i : J) := P.endpoints (i.1.1,i.2)
  let y (i : J) := Q.endpoints ((labels i.1).1,i.2)
  have hx : Function.Injective x := by
    rintro ⟨i,f⟩ ⟨j,g⟩ hh
    have hh' : (i.1,f) = (j.1,g) := P.injective_endpoints hh
    have hfg : f = g := congrArg Prod.snd hh'
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hh')) hfg
  obtain ⟨e,he,hm⟩ := exists_finite_parameter_alignment x y hx
    (fun i j => h i.1 j.1 i.2 j.2)
  exact ⟨⟨e,he,labels,fun i f => hm (i,f)⟩⟩

end
end KnotRemanence
