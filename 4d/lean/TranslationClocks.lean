import KnotRemanence.DescendingParameters
namespace KnotRemanence
open Set Filter Topology
noncomputable section

private theorem move_tail {c a b t : ℝ} (ha : c < a) (hb : c < b) (ht : a ≤ t) :
    moveParameterAfter c a b ha hb t = t + (b-a) := by
  change c+layerAbscissa (a-c) (b-c) (t-c) = _
  rw [layerAbscissa,layerRamp_of_le (sub_pos.mpr ha) (sub_le_sub_right ht c)]
  ring

private theorem ordered_clock_germs {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y) :
    ∃ (e : ℝ ≃ₜ ℝ) (q : ℝ), StrictMono e ∧
      (∀ j, ∀ᶠ u in 𝓝 (x j), e u = y j + (u-x j)) ∧
      ∀ u, (∀ i, x i ≤ u) → e u = u+q := by
  induction n with
  | zero =>
    exact ⟨Homeomorph.refl _,0,strictMono_id,fun i => Fin.elim0 i,fun _ _ => (add_zero _).symm⟩
  | succ n ih =>
    obtain ⟨e,q,he,germs,tail⟩ := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)
      (hx.comp Fin.strictMono_castSucc) (hy.comp Fin.strictMono_castSucc)
    let l := Fin.last n
    let a := e (x l)
    let b := y l
    have below (j : Fin n) : x j.castSucc < x l := hx (Fin.castSucc_lt_last j)
    have old (j : Fin n) : e (x j.castSucc) = y j.castSucc := by simpa using (germs j).self_of_nhds
    obtain ⟨m,ma,mb,mc⟩ : ∃ m : ℝ, m<a ∧ m<b ∧ ∀ j : Fin n, y j.castSucc ≤ m := by
      cases n with
      | zero => exact ⟨min a b - 1,by linarith [min_le_left a b],by linarith [min_le_right a b],fun j => Fin.elim0 j⟩
      | succ n =>
        let j := Fin.last n
        exact ⟨y j.castSucc,(old j) ▸ he (below j),hy (Fin.castSucc_lt_last j),
          fun i => hy.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))⟩
    obtain ⟨c,mc',cd⟩ := exists_between (lt_min ma mb)
    have ca := cd.trans_le (min_le_left a b)
    have cb := cd.trans_le (min_le_right a b)
    let eps := min (a-c) (b-c)/2
    have epsPos : 0<eps := half_pos (lt_min (sub_pos.mpr ca) (sub_pos.mpr cb))
    have ca' : c<a-eps := by dsimp [eps]; linarith [min_le_left (a-c) (b-c)]
    have cb' : c<b-eps := by dsimp [eps]; linarith [min_le_right (a-c) (b-c)]
    let f := moveParameterAfter c (a-eps) (b-eps) ca' cb'
    have valueA : a = x l+q := tail _ (fun i => (below i).le)
    have above : ∀ᶠ u in 𝓝 (x l), ∀ i : Fin n, (x ∘ Fin.castSucc) i ≤ u := by
      apply Filter.eventually_all.mpr
      intro i; filter_upwards [Ioi_mem_nhds (below i)] with u hu using hu.le
    refine ⟨e.trans f,q+(b-a),(moveParameterAfter_monotone ca' cb').comp he,?_,?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · have event : ∀ᶠ u in 𝓝 (x l), a-eps<e u := e.continuous.continuousAt
            (Ioi_mem_nhds (show a-eps<e (x l) by change a-eps<a;linarith))
        filter_upwards [above,event] with u hu hu'
        change f (e u) = b + (u-x l)
        rw [show f (e u)=e u+((b-eps)-(a-eps)) from move_tail ca' cb' hu'.le,tail _ hu,valueA]
        ring
      · have event : ∀ᶠ u in 𝓝 (x i.castSucc), e u<c := e.continuous.continuousAt
            (Iio_mem_nhds (show e (x i.castSucc)<c from (old i) ▸ ((mc i).trans_lt mc')))
        filter_upwards [event,germs i] with u hu hg
        change f (e u)=_
        rw [moveParameterAfter_fixed ca' cb' hu.le]
        exact hg
    · intro u hu
      have hu' : a-eps ≤ e u := by have := he.monotone (hu l); change e (x l)-eps ≤ e u;linarith
      change f (e u)=_
      rw [show f (e u)=e u+((b-eps)-(a-eps)) from move_tail ca' cb' hu',tail _ (fun j => hu _)]
      ring

/-- Align ordered marked parameters by an increasing homeomorphism which is
an exact translation near each marked parameter. -/
theorem finite_translation_clock {J : Type*} [Finite J] (x y : J → ℝ)
    (hx : Function.Injective x) (ord : ∀ i j, x i < x j → y i < y j) :
    ∃ e : ℝ ≃ₜ ℝ, StrictMono e ∧ ∀ i, ∀ᶠ u in 𝓝 (x i), e u = y i + (u-x i) := by
  classical
  letI := Fintype.ofFinite J
  let S := Finset.univ.image x
  let g₀ : J → S := fun i => ⟨x i,Finset.mem_image_of_mem x (Finset.mem_univ _)⟩
  have hg : Function.Bijective g₀ := by
    refine ⟨fun _ _ h => hx (congrArg Subtype.val h),?_⟩
    rintro ⟨z,hz⟩; obtain ⟨i,_,he⟩ := Finset.mem_image.mp hz
    exact ⟨i,Subtype.ext he⟩
  let g := Equiv.ofBijective g₀ hg
  let E := S.orderIsoOfFin rfl
  let X : Fin S.card → ℝ := fun i => (E i).val
  let Y : Fin S.card → ℝ := fun i => y (g.symm (E i))
  have hh (z : S) : x (g.symm z) = z.val := congrArg Subtype.val (g.apply_symm_apply z)
  have hX : StrictMono X := fun _ _ hir => E.strictMono hir
  have hY : StrictMono Y := by
    intro i j h; apply ord; rw [hh,hh]; exact hX h
  obtain ⟨e,_,he,hm,_⟩ := ordered_clock_germs X Y hX hY
  refine ⟨e,he,fun i => ?_⟩
  have ev := hm (E.symm (g i))
  dsimp only [X,Y] at ev
  simpa only [E.apply_symm_apply,g.symm_apply_apply,show (g i).val = x i from rfl] using ev

#print axioms finite_translation_clock
end
end KnotRemanence
