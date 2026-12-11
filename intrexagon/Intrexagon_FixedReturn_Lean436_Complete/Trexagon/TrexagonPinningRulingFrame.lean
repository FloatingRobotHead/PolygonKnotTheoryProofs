import TrexagonCompat
import TrexagonPinnedPhysicalSwitch
import NondevelopableComparisonSpatial

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Trefoil Trefoil.Nondevelopable
open private coord_axes from RulingWallFrame
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ}

private noncomputable def wallScreen (b c k : ℝ) (hk : k ≠ 0) : (Fin 3 → ℝ) ≃ₜ XYZ where
  toFun v := (k*(v 2-b*v 1),v 0-c,k*v 1)
  invFun p := ![p.2.1+c,p.2.2/k,(p.1 + b*p.2.2)/k]
  left_inv v := by
    funext i
    fin_cases i
    · change v 0-c+c = v 0
      ring
    · change (k*v 1)/k=v 1
      field_simp <;> ring
    · change (k*(v 2-b*v 1)+b*(k*v 1))/k=v 2
      field_simp <;> ring
  right_inv p := by
    apply Prod.ext
    · change k*((p.1+b*p.2.2)/k - b*(p.2.2/k))=p.1
      field_simp <;> ring
    · apply Prod.ext
      · change p.2.1+c-c=p.2.1
        ring
      · change k*(p.2.2/k)=p.2.2
        field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : XYZ => p.2.1+c)
      fun_prop
    · change Continuous (fun p : XYZ => p.2.2/k)
      fun_prop
    · change Continuous (fun p : XYZ => (p.1+b*p.2.2)/k)
      fun_prop

noncomputable def rulingFrame (F : RulingFrame K a t) (b c k : ℝ) (hk : k ≠ 0) : Space ≃ₜ XYZ :=
  ((Homeomorph.subRight (K.curve a)).trans F.coordinatesEquiv.toHomeomorph).trans
    (wallScreen b c k hk)

noncomputable def rulingHeight (F : RulingFrame K a t) (b k : ℝ) : Space →L[ℝ] ℝ :=
  k • (F.coord 2 - b • F.coord 1)

theorem rulingFrame_height (F : RulingFrame K a t) (b c k : ℝ) (hk : k ≠ 0) (p : Space) :
    (rulingFrame F b c k hk p).1 = rulingHeight F b k p - rulingHeight F b k (K.curve a) := by
  change k*(F.coord 2 (p-K.curve a)-b*F.coord 1 (p-K.curve a))=_
  simp only [rulingHeight,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,map_sub]
  ring

theorem rulingFrame_axis (F : RulingFrame K a t) (b c k : ℝ) (hk : k ≠ 0) (p : Space) :
    (rulingFrame F b c k hk p).2.1 = F.coord 0 p + (-F.coord 0 (K.curve a)-c) := by
  change F.coord 0 (p-K.curve a)-c=_
  rw [map_sub]
  ring

theorem rulingFrame_edge (F : RulingFrame K a t) (b c k : ℝ) (hk : k ≠ 0) (s : ℝ) :
    rulingFrame F b c k hk (edge (K.curve a) (K.curve t) s) = (0,(s-c,0)) := by
  have e : edge (K.curve a) (K.curve t) s - K.curve a = s • (K.curve t-K.curve a) := by
    unfold edge
    module
  have axis (i : Fin 3) :
      F.coord i (edge (K.curve a) (K.curve t) s - K.curve a) = s*(if (0 : Fin 3)=i then 1 else 0) := by
    rw [e,map_smul]
    exact congrArg (fun x : ℝ => s*x) (coord_axes F i 0)
  change (k*(F.coord 2 _-b*F.coord 1 _),F.coord 0 _-c,k*F.coord 1 _) = _
  simp [axis]

theorem rulingFrame_physical_return (F : RulingFrame K a t) (b c k : ℝ) (hk : k ≠ 0) :
    (fun s => (rulingFrame F b c k hk).symm (0,(s-c,0))) = edge (K.curve a) (K.curve t) := by
  funext s
  exact (rulingFrame F b c k hk).injective ((Homeomorph.apply_symm_apply _ _).trans
    (rulingFrame_edge F b c k hk s).symm)

theorem rulingHeight_tangent (F : RulingFrame K a t) (b k j p l : ℝ)
    (tan : ∃ v : ℝ, deriv K.curve j=v • (K.curve t-K.curve a)+l • (F.U+p • F.W)) :
    rulingHeight F b k (deriv K.curve j) = (k*l)*(p-b) := by
  obtain ⟨v,sv⟩ := tan
  rw [sv]
  have coordinates (i : Fin 3) :
      F.coord i (v • (K.curve t-K.curve a)+l • (F.U+p • F.W)) =
        v*(if (0:Fin 3)=i then 1 else 0)+l*((if (1:Fin 3)=i then 1 else 0)+p*(if (2:Fin 3)=i then 1 else 0)) := by
    simp only [map_add,map_smul,smul_eq_mul]
    rw [show F.coord i (K.curve t-K.curve a)=_ from coord_axes F i 0,
      show F.coord i F.U=_ from coord_axes F i 1,show F.coord i F.W=_ from coord_axes F i 2]
  change k*(F.coord 2 _-b*(F.coord 1 _))=_
  rw [coordinates,coordinates]
  simp only [show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
    show (0 : Fin 3) ≠ 1 by decide,show (2 : Fin 3) ≠ 1 by decide,if_false,if_true]
  ring

noncomputable def reverseScreen : XYZ ≃ₜ XYZ where
  toFun p := (-p.1,(-p.2.1,p.2.2))
  invFun p := (-p.1,(-p.2.1,p.2.2))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def reversedRulingFrame (F : RulingFrame K a t) (c b k : ℝ) (hk : k ≠ 0) : Space ≃ₜ XYZ :=
  (rulingFrame F c b k hk).trans reverseScreen

theorem reversedRulingFrame_height (F : RulingFrame K a t) (c b k : ℝ) (hk : k ≠ 0) (p : Space) :
    (reversedRulingFrame F c b k hk p).1 =
      (-rulingHeight F c k) p + rulingHeight F c k (K.curve a) := by
  change -(rulingFrame F c b k hk p).1 = _
  rw [rulingFrame_height]
  simp only [ContinuousLinearMap.neg_apply]
  ring

theorem reversedRulingFrame_axis (F : RulingFrame K a t) (c b k : ℝ) (hk : k ≠ 0) (p : Space) :
    (reversedRulingFrame F c b k hk p).2.1 =
      (-F.coord 0) p + (F.coord 0 (K.curve a)+b) := by
  change -(rulingFrame F c b k hk p).2.1 = _
  rw [rulingFrame_axis]
  simp only [ContinuousLinearMap.neg_apply]
  ring

theorem reversedRulingFrame_edge (F : RulingFrame K a t) (c b k : ℝ) (hk : k ≠ 0) (s : ℝ) :
    reversedRulingFrame F c b k hk (edge (K.curve t) (K.curve a) s) = (0,(s-(1-b),0)) := by
  have flip : edge (K.curve t) (K.curve a) s = edge (K.curve a) (K.curve t) (1-s) := by
    unfold edge
    module
  change reverseScreen (rulingFrame F c b k hk _) = _
  rw [flip,rulingFrame_edge]
  change (-(0:ℝ),(-((1-s)-b),0)) = _
  simp only [neg_zero]
  congr 2
  ring

theorem reversedRulingFrame_physical_return (F : RulingFrame K a t) (c b k : ℝ) (hk : k ≠ 0) :
    (fun s => (reversedRulingFrame F c b k hk).symm (0,(s-(1-b),0))) = edge (K.curve t) (K.curve a) := by
  funext s
  exact (reversedRulingFrame F c b k hk).injective ((Homeomorph.apply_symm_apply _ _).trans
    (reversedRulingFrame_edge F c b k hk s).symm)

theorem reversedRulingFrame_tangent (F : RulingFrame K a t) (b c k j l : ℝ)
    (tan : ∃ v : ℝ, deriv K.curve j=v • (K.curve t-K.curve a)+l • (F.U+b • F.W)) :
    (-rulingHeight F c k) (-(deriv K.curve j)) = (k*l)*(b-c) := by
  simpa using! rulingHeight_tangent F c k j b l tan

structure SpectatorSlice (A B : Space) (src : ℝ → Space) (i f : ℝ) (H : Space →L[ℝ] ℝ) : Prop where
  smooth : ContDiff ℝ 1 src
  injective : InjOn src (Icc 0 1)
  site : i ∈ Ioo 0 1
  fraction : f ∈ Ioo 0 1
  start : src 0 = A
  finish : src 1 = B
  active : src i = edge A B f
  velocity : 0 < H (deriv src i)
  meet : ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1,
    src s = edge A B t → s=i ∧ t=f
  early : ∀ s ∈ Icc 0 i, H (src s-A) ≤ 0
  late : ∀ s ∈ Icc i 1, 0 ≤ H (src s-A)

theorem SpectatorSlice.physicalSlab {A B : Space} {src : ℝ → Space} {i f : ℝ} {H : Space →L[ℝ] ℝ}
    (S : SpectatorSlice A B src i f H) (frame : Space ≃ₜ XYZ) (X : Space →L[ℝ] ℝ) (h₀ x₀ : ℝ)
    (hc : ∀ p, (frame p).1 = H p + h₀) (xc : ∀ p, (frame p).2.1 = X p + x₀)
    (chord : ∀ t, frame (edge A B t) = (0,(t-f,0))) :
    Nonempty (PhysicalSlabData src (edge A B) i) := by
  have aeq : frame A = (0,(-f,0)) := by simpa [edge] using! chord 0
  have beq : frame B = (0,(1-f,0)) := by simpa [edge] using! chord 1
  have base : H A + h₀ = 0 := (hc A).symm.trans (congrArg Prod.fst aeq)
  have gain (p) : (frame p).1 = H (p-A) := by rw [hc,map_sub]; linarith
  have retEq : (fun u => frame.symm (0,(u-f,0))) = edge A B := by
    funext u
    exact frame.injective ((frame.apply_symm_apply _).trans (chord u).symm)
  rw [←retEq]
  apply prepare_physical_switch frame src S.smooth S.injective H X h₀ x₀ hc xc
    S.site.1 S.site.2 S.fraction.1 S.fraction.2 (S.start ▸ aeq) (S.finish ▸ beq)
    (by rw [S.active,chord,sub_self]; rfl) S.velocity
  · intro s hs t ht eq
    exact S.meet s hs t ht (frame.injective (eq.trans (chord t).symm))
  · intro s hs
    rw [gain]
    exact S.early s hs
  · intro s hs
    rw [gain]
    exact S.late s hs

theorem ruling_spectator_slab (F : RulingFrame K a t) (b c k : ℝ) (hk : k≠0)
    (src : ℝ → Space) (site : ℝ)
    (S : SpectatorSlice (K.curve a) (K.curve t) src site c (rulingHeight F b k)) :
    Nonempty (PhysicalSlabData src (edge (K.curve a) (K.curve t)) site) := by
  apply S.physicalSlab (rulingFrame F b c k hk) (F.coord 0)
    (-(rulingHeight F b k (K.curve a))) (-F.coord 0 (K.curve a)-c)
  · intro p
    simpa [sub_eq_add_neg] using! rulingFrame_height F b c k hk p
  · exact rulingFrame_axis F b c k hk
  · exact rulingFrame_edge F b c k hk

theorem reversed_ruling_spectator_slab (F : RulingFrame K a t) (c b k : ℝ) (hk : k≠0)
    (src : ℝ → Space) (site : ℝ)
    (S : SpectatorSlice (K.curve t) (K.curve a) src site (1-b) (-rulingHeight F c k)) :
    Nonempty (PhysicalSlabData src (edge (K.curve t) (K.curve a)) site) :=
  S.physicalSlab (reversedRulingFrame F c b k hk) (-F.coord 0)
    (rulingHeight F c k (K.curve a)) (F.coord 0 (K.curve a)+b)
    (reversedRulingFrame_height F c b k hk) (reversedRulingFrame_axis F c b k hk)
    (reversedRulingFrame_edge F c b k hk)

end
end TrexagonTransfer.MarkedBandBall.DirectPin
