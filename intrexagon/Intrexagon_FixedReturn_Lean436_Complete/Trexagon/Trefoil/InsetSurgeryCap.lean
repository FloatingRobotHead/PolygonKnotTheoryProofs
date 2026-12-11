import TrexagonCompat
import Trefoil.PrescribedBandTrim

namespace Trefoil.Tangle.BandTrim
open Set Topology
noncomputable section

private noncomputable def clip : ℝ → Time := projIcc 0 1 zero_le_one

private theorem clip_le {x : ℝ} (hx : x≤0) : clip x=0 := by
  exact Subtype.ext (by simp [clip,projIcc, min_eq_right, max_eq_left,hx,hx.trans zero_le_one])

private theorem clip_ge {x : ℝ} (hx : 1≤x) : clip x=1 := by
  exact Subtype.ext (by simp [clip,projIcc,min_eq_left,max_eq_right,hx,zero_le_one])

private theorem clip_val {x : ℝ} (hx : x∈Icc (0:ℝ) 1) : (clip x).val=x :=
  congrArg Subtype.val (projIcc_of_mem _ hx)

noncomputable def detour (t : Time) : Time × Time :=
  (clip (min (3*t.val) (3-3*t.val)),clip (3*t.val-1))

theorem detour_continuous : Continuous detour :=
  (continuous_projIcc.comp (show Continuous (fun t : Time => min (3*t.val) (3-3*t.val)) by fun_prop)).prodMk
    (continuous_projIcc.comp (show Continuous (fun t : Time => 3*t.val-1) by fun_prop))

private theorem first {t : Time} (ht : 3*t.val≤1) :
    (detour t).1.val=3*t.val ∧ (detour t).2=0 := by
  unfold detour
  simp only
  rw [min_eq_left (by linarith : 3*t.val≤3-3*t.val)]
  exact ⟨clip_val ⟨by linarith [t.property.1],ht⟩,clip_le (by linarith)⟩

private theorem middle {t : Time} (lo : 1≤3*t.val) (hi : 3*t.val≤2) :
    (detour t).1=1 ∧ (detour t).2.val=3*t.val-1 := by
  exact ⟨clip_ge (le_min lo (by linarith)),clip_val ⟨by linarith,by linarith⟩⟩

private theorem last {t : Time} (ht : 2≤3*t.val) :
    (detour t).1.val=3-3*t.val ∧ (detour t).2=1 := by
  unfold detour
  simp only
  rw [min_eq_right (by linarith : 3-3*t.val≤3*t.val)]
  exact ⟨clip_val ⟨by linarith [t.property.2],by linarith⟩,clip_ge (by linarith)⟩

private theorem recovery (t : Time) :
    (detour t).1.val + (3-2*(detour t).1.val)*(detour t).2.val = 3*t.val := by
  by_cases early : 3*t.val≤1
  · rw [(first early).1,(first early).2]; simp
  by_cases late : 2≤3*t.val
  · rw [(last late).1,(last late).2]; simp; ring
  · obtain ⟨h,g⟩ := middle (le_of_not_ge early) (le_of_not_ge late)
    rw [h,g]; change 1+(3-2*1)*(3*t.val-1)=3*t.val; ring

theorem detour_embedding : IsEmbedding detour := by
  apply (detour_continuous.isClosedEmbedding ?_).isEmbedding
  intro t u eq
  have same := (recovery t).symm.trans ((congrArg
    (fun p : Time × Time => p.1.val+(3-2*p.1.val)*p.2.val) eq).trans (recovery u))
  exact Subtype.ext (by linarith)

@[simp] theorem detour_zero : detour 0=(0,0) :=
  Prod.ext (Subtype.ext (by simpa using! (first (t:=0) (by norm_num)).1)) (first (t:=0) (by norm_num)).2

@[simp] theorem detour_one : detour 1=(0,1) :=
  Prod.ext (Subtype.ext (by simpa using! (last (t:=1) (by norm_num)).1)) (last (t:=1) (by norm_num)).2

theorem detour_range (p : Time × Time) :
    p∈range detour ↔ p.2=0 ∨ p.1=1 ∨ p.2=1 := by
  constructor
  · rintro ⟨t,rfl⟩
    by_cases low : 3*t.val≤1
    · exact .inl (first low).2
    by_cases high : 2≤3*t.val
    · exact .inr (.inr (last high).2)
    · exact .inr (.inl (middle (le_of_not_ge low) (le_of_not_ge high)).1)
  · rcases p with ⟨z,u⟩
    rintro (hu|hz|hu)
    · change u=0 at hu
      subst u
      let t : Time := ⟨z.val/3,by constructor <;> linarith [z.property.1,z.property.2]⟩
      have h : 3*t.val=z.val := by dsimp [t]; ring
      have v := first (h ▸ z.property.2 : 3*t.val≤1)
      exact ⟨t,Prod.ext (Subtype.ext (v.1.trans h)) v.2⟩
    · change z=1 at hz
      subst z
      let t : Time := ⟨(1+u.val)/3,by constructor <;> linarith [u.property.1,u.property.2]⟩
      have h : 3*t.val=1+u.val := by dsimp [t]; ring
      have v := middle (t:=t) (by linarith [u.property.1]) (by linarith [u.property.2])
      exact ⟨t,Prod.ext v.1 (Subtype.ext (by rw [v.2,h]; ring))⟩
    · change u=1 at hu
      subst u
      let t : Time := ⟨(3-z.val)/3,by constructor <;> linarith [z.property.1,z.property.2]⟩
      have h : 3*t.val=3-z.val := by dsimp [t]; ring
      have v := last (t:=t) (by linarith [z.property.2])
      exact ⟨t,Prod.ext (Subtype.ext (by rw [v.1,h]; ring)) v.2⟩

end
end Trefoil.Tangle.BandTrim
