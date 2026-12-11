import TrexagonCompat
import RegularBoundaryRepair

namespace Trefoil.Tangle
open Set
noncomputable section

theorem extend_pair_matching_fibers (p q : C(Time × Time,ℂ))
    (inside : ∀ v, ‖p v‖ < 1 ∧ ‖q v‖ < 1) (apart : ∀ v, p v ≠ q v)
    (G : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ)
    (levelG : ∀ v, (G v).1=v.1)
    (startG : ∀ z w, G ((0,z),w)=((0,z),w))
    (rimG : ∀ v w, 1 ≤ ‖w‖ → G (v,w)=(v,w))
    (fibers : Set Time)
    (marksG : ∀ z ∈ fibers, ∀ t,
      G ((t,z),p (0,z))=((t,z),p (t,z)) ∧
      G ((t,z),q (0,z))=((t,z),q (t,z))) :
    ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
      (∀ v, (H v).1=v.1) ∧
      (∀ z w, H ((0,z),w)=((0,z),w)) ∧
      (∀ t z, H ((t,z),p (0,z))=((t,z),p (t,z)) ∧
        H ((t,z),q (0,z))=((t,z),q (t,z))) ∧
      (∀ v w, 1 ≤ ‖w‖ → H (v,w)=(v,w)) ∧
      (∀ z ∈ fibers, ∀ t w, H ((t,z),w)=G ((t,z),w)) := by
  have inverseLevel (v) : (G.symm v).1=v.1 := by
    have h := levelG (G.symm v)
    rw [G.apply_symm_apply] at h
    exact h.symm
  have inverseStart (z : Time) (w : ℂ) : G.symm ((0,z),w)=((0,z),w) := by
    calc
      _ = G.symm (G ((0,z),w)) := congrArg G.symm (startG z w).symm
      _ = _ := G.symm_apply_apply _
  let P : C(Time × Time,ℂ) := ⟨fun v => (G.symm (v,p v)).2,
    continuous_snd.comp (G.symm.continuous.comp (continuous_id.prodMk p.continuous))⟩
  let Q : C(Time × Time,ℂ) := ⟨fun v => (G.symm (v,q v)).2,
    continuous_snd.comp (G.symm.continuous.comp (continuous_id.prodMk q.continuous))⟩
  have pair (v : Time × Time) (w : ℂ) :
      (v,(G.symm (v,w)).2)=G.symm (v,w) :=
    Prod.ext (inverseLevel (v,w)).symm rfl
  have imageP (v) : G (v,P v)=(v,p v) := by
    change G (v,(G.symm (v,p v)).2)=_
    rw [pair,G.apply_symm_apply]
  have imageQ (v) : G (v,Q v)=(v,q v) := by
    change G (v,(G.symm (v,q v)).2)=_
    rw [pair,G.apply_symm_apply]
  have insideInverse (v : Time × Time) (w : ℂ) (hw : ‖w‖ < 1) :
      ‖(G.symm (v,w)).2‖ < 1 := by
    apply lt_of_not_ge
    intro hlarge
    have fixed := rimG v (G.symm (v,w)).2 hlarge
    rw [pair,G.apply_symm_apply] at fixed
    have same := congrArg Prod.snd fixed
    rw [←same] at hlarge
    exact (not_le.mpr hw) hlarge
  have bounded (v) : ‖P v‖ < 1 ∧ ‖Q v‖ < 1 :=
    ⟨insideInverse v (p v) (inside v).1,insideInverse v (q v) (inside v).2⟩
  have distinct (v) : P v ≠ Q v := by
    intro eq
    have h : (v,p v)=(v,q v) := (imageP v).symm.trans
      ((congrArg (fun w : ℂ => G (v,w)) eq).trans (imageQ v))
    exact apart v (congrArg Prod.snd h)
  have initialP (z) : P (0,z)=p (0,z) := congrArg Prod.snd (inverseStart z (p (0,z)))
  have initialQ (z) : Q (0,z)=q (0,z) := congrArg Prod.snd (inverseStart z (q (0,z)))
  have fixedFibers (z : Time) (hz : z ∈ fibers) (t : Time) :
      P (t,z)=P (0,z) ∧ Q (t,z)=Q (0,z) := by
    rw [initialP,initialQ]
    constructor
    · change (G.symm ((t,z),p (t,z))).2=p (0,z)
      rw [←(marksG z hz t).1,G.symm_apply_apply]
    · change (G.symm ((t,z),q (t,z))).2=q (0,z)
      rw [←(marksG z hz t).2,G.symm_apply_apply]
  obtain ⟨J,levelJ,startJ,marksJ,rimJ,fixedJ⟩ := extend_two_strands P Q bounded distinct
  refine ⟨J.trans G,fun v => (levelG (J v)).trans (levelJ v),?_,?_,?_,?_⟩
  · intro z w
    change G (J ((0,z),w))=((0,z),w)
    rw [startJ,startG]
  · intro t z
    change G (J ((t,z),p (0,z)))=((t,z),p (t,z)) ∧
      G (J ((t,z),q (0,z)))=((t,z),q (t,z))
    rw [←initialP z,←initialQ z,(marksJ t z).1,(marksJ t z).2]
    exact ⟨imageP (t,z),imageQ (t,z)⟩
  · intro v w hw
    change G (J (v,w))=(v,w)
    rw [rimJ v w hw,rimG v w hw]
  · intro z hz t w
    change G (J ((t,z),w))=G ((t,z),w)
    rw [fixedJ z (fixedFibers z hz)]

end
end Trefoil.Tangle
