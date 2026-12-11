import TrexagonCompat
import NondevelopableComparisonPersistence
import NondevelopableBoundaryCollarMetric

namespace Trefoil.Tangle
open Set
noncomputable section

theorem Relative.symm {p q P Q : C(Time,ℂ)} {ends : Set Time}
    (h : Relative p q P Q ends) : Relative P Q p q ends := by
  obtain ⟨H,level,start,marks,rim,faces⟩ := h
  refine ⟨H.symm,?_,?_,?_,?_,?_⟩
  · intro v
    rw [←level (H.symm v),H.apply_symm_apply]
  · intro z x
    exact H.symm_apply_eq.mpr (start z x).symm
  · intro z
    exact ⟨H.symm_apply_eq.mpr (marks z).1.symm,H.symm_apply_eq.mpr (marks z).2.symm⟩
  · intro v x hx
    exact H.symm_apply_eq.mpr (rim v x hx).symm
  · intro z hz t x
    exact H.symm_apply_eq.mpr (faces z hz t x).symm

theorem Relative.trans {p q P Q u v : C(Time,ℂ)} {ends : Set Time}
    (h : Relative p q P Q ends) (g : Relative P Q u v ends) : Relative p q u v ends := by
  obtain ⟨H,levelH,startH,marksH,rimH,facesH⟩ := h
  obtain ⟨G,levelG,startG,marksG,rimG,facesG⟩ := g
  refine ⟨H.trans G,?_,?_,?_,?_,?_⟩
  · intro v
    change (G (H v)).1=v.1
    rw [levelG,levelH]
  · intro z x
    change G (H ((0,z),x))=((0,z),x)
    rw [startH,startG]
  · intro z
    constructor
    · change G (H ((1,z),p z))=((1,z),u z)
      rw [(marksH z).1,(marksG z).1]
    · change G (H ((1,z),q z))=((1,z),v z)
      rw [(marksH z).2,(marksG z).2]
  · intro z x hx
    change G (H (z,x))=(z,x)
    rw [rimH z x hx,rimG z x hx]
  · intro z hz t x
    change G (H ((t,z),x))=((t,z),x)
    rw [facesH z hz,facesG z hz]

end
end Trefoil.Tangle

namespace Trefoil.Nondevelopable
open Set Filter
open scoped Topology
noncomputable section

noncomputable def collarImage (χ₀ χ₁ : C(ℝ,ℝ)) (ρ₀ ρ₁ : ℝ) (e : C(Time,ℂ))
    (q : ℂ × ℂ) : C(Time,ℂ) :=
  ⟨fun u => e u+(χ₀ (u:ℝ)*diskCutoff ρ₀ (e u)) • q.1+
      (χ₁ (u:ℝ)*diskCutoff ρ₁ (e u)) • q.2,
    by dsimp [diskCutoff]; fun_prop⟩

theorem collarImage_continuous (χ₀ χ₁ : C(ℝ,ℝ)) (ρ₀ ρ₁ : ℝ) (e : C(Time,ℂ)) :
    Continuous (collarImage χ₀ χ₁ ρ₀ ρ₁ e) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  dsimp [collarImage,diskCutoff]
  fun_prop

@[simp] theorem collarImage_zero (χ₀ χ₁ : C(ℝ,ℝ)) (ρ₀ ρ₁ : ℝ) (e : C(Time,ℂ)) :
    collarImage χ₀ χ₁ ρ₀ ρ₁ e (0,0)=e := by
  ext u
  simp [collarImage]

open private elbow_ends elbow_small from NondevelopableComparisonTangle

theorem small_collar_to_actual (χ₀ χ₁ : C(ℝ,ℝ)) {ρ₀ ρ₁ : ℝ}
    (r₀ : 0<ρ₀) (r₁ : 0<ρ₁)
    (χ00 : χ₀ 0=1) (χ01 : χ₀ 1=0) (χ10 : χ₁ 0=0) (χ11 : χ₁ 1=1)
    (p₀ p₁ : ℂ) («over» : Bool)
    (small₀ : ‖p₀‖<1) (small₁ : ‖p₁‖<1) (left : p₀.re<0) (right : 0<p₁.re)
    (margin₀ : ρ₀≤‖p₀‖) (margin₁ : ρ₁≤‖p₁‖) :
    let p := elbow p₀ 0 p₁
    let q := elbow 0 (turnMark «over») 0
    ∀ᶠ m in 𝓝 ((0:ℂ),(0:ℂ)),
      (∀ u, ‖collarImage χ₀ χ₁ ρ₀ ρ₁ p m u‖<1 ∧
        ‖collarImage χ₀ χ₁ ρ₀ ρ₁ q m u‖<1) ∧
      ∀ P Q : C(Time,ℂ),
        Tangle.Relative P Q p (elbow m.1 (turnMark «over») m.2) {0,1} →
        Tangle.Relative (collarImage χ₀ χ₁ ρ₀ ρ₁ p m)
          (collarImage χ₀ χ₁ ρ₀ ρ₁ q m) P Q {0,1} := by
  dsimp only
  let p := elbow p₀ 0 p₁
  let q := elbow 0 (turnMark «over») 0
  have left' : 0<(q 0-p 0).re := by
    simpa only [p,q,(elbow_ends ..).1,zero_sub,Complex.neg_re,neg_pos] using! left
  have right' : (q 1-p 1).re<0 := by
    simpa only [p,q,(elbow_ends ..).2,zero_sub,Complex.neg_re,neg_lt_zero] using! right
  have normTurn : ‖turnMark «over»‖<1 := by cases «over» <;> norm_num [turnMark,norm_div]
  have inside (u) : ‖p u‖<1 ∧ ‖q u‖<1 :=
    ⟨elbow_small small₀ (by norm_num) small₁ u,
      elbow_small (by norm_num) normTurn (by norm_num) u⟩
  have test (u) (zero : (q u-p u).re=0) :
      if «over» then 0<(q u-p u).im else (q u-p u).im<0 := by
    have crossing := elbow_crossing «over» (a:=p₀) (b:=p₁) (A:=0) (B:=0)
      (by simpa using! left) (by simpa using! right) u
    have middle := crossing.2 (crossing.1.mp zero)
    change (if «over» then 0<(elbow 0 (turnMark «over») 0 u-elbow p₀ 0 p₁ u).im
      else (elbow 0 (turnMark «over») 0 u-elbow p₀ 0 p₁ u).im<0)
    rw [middle]
    cases «over» <;> norm_num [turnMark]
  have initial := crossing_type_persists
    (collarImage χ₀ χ₁ ρ₀ ρ₁ p) (collarImage χ₀ χ₁ ρ₀ ρ₁ q)
    (collarImage_continuous ..) (collarImage_continuous ..) «over» (z:=(0,0))
    (by simpa [collarImage] using! inside) (by simpa [collarImage] using! left')
    (by simpa [collarImage] using! right') (by simpa [collarImage] using! test)
  have cutoff₀ : diskCutoff ρ₀ p₀=0 := by
    simp [diskCutoff,max_eq_right (sub_nonpos.mpr margin₀)]
  have cutoff₁ : diskCutoff ρ₁ p₁=0 := by
    simp [diskCutoff,max_eq_right (sub_nonpos.mpr margin₁)]
  have zero₀ : diskCutoff ρ₀ 0=1 := by simp [diskCutoff,max_eq_left r₀.le,r₀.ne']
  have zero₁ : diskCutoff ρ₁ 0=1 := by simp [diskCutoff,max_eq_left r₁.le,r₁.ne']
  filter_upwards [initial] with m hm
  refine ⟨hm.1,?_⟩
  intro P Q actual
  have p0 : collarImage χ₀ χ₁ ρ₀ ρ₁ p m 0=p₀ := by
    simp [collarImage,p,(elbow_ends ..).1,χ00,χ10,cutoff₀]
  have p1 : collarImage χ₀ χ₁ ρ₀ ρ₁ p m 1=p₁ := by
    simp [collarImage,p,(elbow_ends ..).2,χ01,χ11,cutoff₁]
  have q0 : collarImage χ₀ χ₁ ρ₀ ρ₁ q m 0=m.1 := by
    simp [collarImage,q,(elbow_ends ..).1,χ00,χ10,zero₀]
  have q1 : collarImage χ₀ χ₁ ρ₀ ρ₁ q m 1=m.2 := by
    simp [collarImage,q,(elbow_ends ..).2,χ01,χ11,zero₁]
  have relative := hm.2.2.2
  rw [p0,p1,q0,q1] at relative
  exact relative.trans actual.symm

end
end Trefoil.Nondevelopable
