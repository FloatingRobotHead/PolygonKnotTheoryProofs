import TrexagonCompat
import Trefoil.SpanningArcCrossing

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology ComplexConjugate
noncomputable section

private noncomputable def reflectDisk : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE

private theorem reflected_strand (k : ℝ) (z : Time) :
    conj (crossingStrand k z)=crossingStrand (-k) z := by
  apply Complex.ext <;> simp [crossingStrand]

private theorem reflected_band (k : ℝ) (p : Time × Time) :
    reflectDisk (chordBand (-k) p)=chordBand k p := by
  refine Prod.ext ?_ ?_
  · rfl
  change conj ((p.2.val:ℂ)*crossingStrand (-k) p.1)=_
  rw [map_mul,Complex.conj_ofReal,reflected_strand,neg_neg]; rfl

private theorem reflected_turn (hand : Bool) (z : Time) : conj (halfTurn hand z)=halfTurn (!hand) z := by
  cases hand <;> simp [halfTurn,←Complex.exp_conj] <;> exact map_ofNat _ 2

private theorem reflected_model {k : ℝ} {hand : Bool}
    (rel : Relative 0 (crossingStrand k) 0 (halfTurn hand) {0,1}) :
    Relative 0 (crossingStrand (-k)) 0 (halfTurn (!hand)) {0,1} := by
  obtain ⟨H,lv,start,act,side,ends⟩ := rel
  let J := (Homeomorph.refl (Time × Time)).prodCongr Complex.conjCLE.toHomeomorph
  let G := (J.trans H).trans J
  have value (u : Time × Time) (z : ℂ) : G (u,z)=((H (u,conj z)).1,conj (H (u,conj z)).2) := rfl
  refine ⟨G,fun y => lv (J y),?_,?_,?_,?_⟩
  · intro z x; rw [value,start]; simp
  · intro z; constructor
    · rw [value]; simp only [ContinuousMap.zero_apply,map_zero]
      rw [show H ((1,z),0)=((1,z),0) from (act z).1]; simp
    · rw [value,reflected_strand,neg_neg,(act z).2,reflected_turn]
  · intro u z far
    rw [value,side _ _ (by simpa using! far)]; simp
  · intro z hz t w
    rw [value,ends _ hz]; simp

private theorem reflected_closure (D : (ℝ × ℂ) ≃ₜ Space) (S : Set Space) (j : ℝ) :
    let F := reflectDisk.toHomeomorph.trans D
    railClosure F (cylinderExterior F S) (-j)=railClosure D (cylinderExterior D S) j := by
  let F := reflectDisk.toHomeomorph.trans D
  have exterior : F '' cylinderExterior F S=D '' cylinderExterior D S := by
    ext x; constructor
    · rintro ⟨p,⟨hs,hp⟩,rfl⟩
      refine ⟨reflectDisk p,⟨hs,?_⟩,rfl⟩
      change p.1≤0 ∨ 1≤p.1 ∨ 1≤‖conj p.2‖
      simpa using! hp
    · rintro ⟨⟨z,w⟩,⟨hs,hp⟩,rfl⟩
      have eq : F (z,conj w)=D (z,w) := congrArg D (Prod.ext rfl (Complex.conj_conj w))
      refine ⟨(z,conj w),⟨?_,?_⟩,eq⟩
      · change F (z,conj w)∈S; rw [eq]; exact hs
      · change z≤0 ∨ 1≤z ∨ 1≤‖conj w‖
        simpa using! hp
  change railClosure F _ _=_
  simp only [railClosure,exterior]
  congr 1
  apply iUnion_congr; intro e
  apply congrArg range; funext z
  exact congrArg D (reflected_band _ _)

set_option maxHeartbeats 2400000 in

theorem crossing_on_original_exterior_from_positive (D : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    (cs : IsCompact S) (W : Space ≃ₜ Space) {k j r : ℝ} (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (pos : Relative 0 (crossingStrand k) 0 (halfTurn true) {0,1})
    (neg : Relative 0 (crossingStrand j) 0 (halfTurn false) {0,1})
    (trace : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → (D (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand k z))
    (rp : 0<r) (clear : ∀ x∈bandSmoothing (D ∘ chordBand k) S, ‖W x‖≠r)
    (P : SpanningBandIntersection (D.trans W) k r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖W (D p)‖) L ((P.arc 0).1.val,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic S (railClosure D (cylinderExterior D S) j) := by
  let F := reflectDisk.toHomeomorph.trans D
  have band : F ∘ chordBand (-k)=D ∘ chordBand k := funext (fun p => congrArg D (reflected_band k p))
  have mirrorTrace (z : Time) (w : ℂ) (hw : ‖w‖≤1) :
      F (z.val,w)∈S ↔ w=0 ∨ w=crossingStrand (-k) z := by
    change D (z.val,conj w)∈S ↔ _
    rw [trace _ _ (by simpa using! hw),←reflected_strand]
    constructor
    · rintro (h|h)
      · exact .inl (by simpa using! congrArg conj h)
      · exact .inr (by simpa using! congrArg conj h)
    · rintro (rfl|rfl) <;> simp
  have wb : (F.trans W) ∘ chordBand (-k)=(D.trans W) ∘ chordBand k :=
    funext (fun p => congrArg (fun x => W (D x)) (reflected_band k p))
  let P' : SpanningBandIntersection (F.trans W) (-k) r :=
    { P with intersection := by simpa only [←Function.comp_assoc,wb] using! P.intersection }
  let x : ℝ × ℂ := ((P.arc 0).1.val,0)
  have linear : reflectDisk x=x := Prod.ext rfl (map_zero conj)
  have dd : HasStrictFDerivAt (fun p => ‖W (F p)‖) (L.comp reflectDisk.toContinuousLinearMap) x := by
    exact (show HasStrictFDerivAt (fun p => ‖W (D p)‖) L (reflectDisk x) from by rw [linear]; exact der).comp x
      reflectDisk.hasStrictFDerivAt
  have col : reflectDisk ((1,0) : ℝ × ℂ)=(1,0) := Prod.ext rfl (map_zero conj)
  have slope : (L.comp reflectDisk.toContinuousLinearMap) (1,0)≠0 := by
    change L (reflectDisk (1,0))≠0
    rwa [col]
  have avoid : ∀ x∈bandSmoothing (F ∘ chordBand (-k)) S, ‖W x‖≠r := by
    rw [band]; exact clear
  have iso : AmbientIsotopic S (railClosure F (cylinderExterior F S) (-j)) := by
    apply crossing_on_original_exterior_of_spanning_arc F cs W (k:=-k) (j:=-j) (r:=r)
      (L:=L.comp reflectDisk.toContinuousLinearMap) (P:=P')
    · exact neg_ne_zero.mpr nk
    · simpa only [abs_neg] using! sk
    · simpa only [abs_neg] using! sj
    · exact reflected_model (k:=k) (hand:=true) pos
    · exact reflected_model (k:=j) (hand:=false) neg
    · exact mirrorTrace
    · exact rp
    · exact avoid
    · exact dd
    · exact slope
  rw [←reflected_closure D S j]
  exact iso

end
end Trefoil.Tangle
