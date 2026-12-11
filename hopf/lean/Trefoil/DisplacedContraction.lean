import TrexagonCompat
import Trefoil.RadialSplit
namespace Trefoil
open Set Filter Metric
open scoped Topology NNReal ENNReal

private theorem localized_affine (o : Space) {R T : Set Space} (hR : IsCompact R)
    (hT : IsClosed T) (clear : Disjoint R T) :
    ∃ (g : Space → Space) (C : ℝ≥0), LipschitzWith C g ∧
      (∀ x ∈ R, g x=x-o) ∧ (∀ x∈T,g x=0) := by
  classical
  obtain ⟨δ, δpos, gap⟩ := Metric.exists_pos_forall_lt_edist hR hT clear
  have δreal : 0 < (δ : ℝ) := δpos
  have lower (x) (hx : x∈R) (y) (hy : y∈T) : (δ:ℝ) ≤ dist x y := by
    have H := gap x hx y hy
    rw [edist_nndist, ENNReal.coe_lt_coe] at H
    exact (show (δ:ℝ) < dist x y from H).le
  have outside (x) (hx : x∈T) : x ∉ R := fun hr => Set.disjoint_left.mp clear hr hx
  obtain ⟨M, bound⟩ := (hR.image (continuous_id.sub continuous_const : Continuous (fun x : Space => x-o))).isBounded.exists_norm_le
  let C : ℝ≥0 := ⟨max 1 (M/δ), le_trans zero_le_one (le_max_left ..)⟩
  let restricted (x : Space) : Space := if x∈R then x-o else 0
  have lip : LipschitzOnWith C restricted (R∪T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have one : (1 : ℝ) ≤ C := le_max_left ..
    have estimate (v) (hv : v∈R) (w) (hw : w∈T) : ‖v-o‖ ≤ (C:ℝ)*dist v w :=
      (bound _ ⟨v,hv,rfl⟩).trans (calc
        M = (M/δ)*δ := (div_mul_cancel₀ _ δreal.ne').symm
        _ ≤ (C:ℝ)*δ := mul_le_mul_of_nonneg_right (le_max_right ..) δreal.le
        _ ≤ _ := mul_le_mul_of_nonneg_left (lower v hv w hw) C.property)
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · simpa [restricted, hx, hy] using! mul_le_mul_of_nonneg_right one (dist_nonneg (x:=x) (y:=y))
    · simpa [restricted, hx, outside _ hy, dist_zero_right] using! estimate x hx y hy
    · simpa [restricted, hy, outside _ hx, dist_zero_left, dist_comm] using! estimate y hy x hx
    · simpa [restricted, outside _ hx, outside _ hy] using! mul_nonneg C.property (dist_nonneg (x:=x) (y:=y))
  let E := WithLp.equiv 2 (Fin 3 → ℝ)
  have leE : LipschitzWith 1 (E : Space → (Fin 3 → ℝ)) := PiLp.lipschitzWith_ofLp _ _
  obtain ⟨g, lg, eqg⟩ := (leE.comp_lipschitzOnWith lip).extend_pi
  let I := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have leI : LipschitzWith I (E.symm : (Fin 3 → ℝ) → Space) :=
    fun x y => by
      have H := (PiLp.antilipschitzWith_ofLp 2 (fun _ : Fin 3 => ℝ)) (E.symm x) (E.symm y)
      simpa [E, I] using! H
  let D (x : Space) : Space := E.symm (g x)
  have ld : LipschitzWith (I * (1*C)) D := leI.comp lg
  have same (x) (hx : x∈R∪T) : D x = restricted x := by
    dsimp [D]
    rw [← eqg hx, Function.comp_apply, E.symm_apply_apply]
  exact ⟨D,_,ld,fun x hx => (same x (Or.inl hx)).trans (if_pos hx),
    fun x hx => (same x (Or.inr hx)).trans (if_neg (outside x hx))⟩

noncomputable def shifted (o : Space) (t : ℝ) (x : Space) := x+(-t) • (x-o)

def SphereSeparated (S T : Set Space) : Prop :=
  ∃ (H : Space ≃ₜ Space) (r : ℝ), 0<r ∧ MapsTo H S (ball 0 r) ∧
    MapsTo H T (closedBall 0 r)ᶜ

theorem radial_hit_of_nonsplit {S T : Set Space} (hs : IsCompact S) (ht : IsClosed T)
    (ne : S.Nonempty) (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T) :
    ¬ Disjoint (radial S) T := by
  intro clear
  obtain ⟨r,rp,U,inside,off,H,c,d,z,f,eq⟩ := radial_split_separating_ball hs ht ne clear
  apply nonsep
  refine ⟨H 1,r,rp,?_,fun x hx => ?_⟩
  · intro x hx
    have h : H 1 x ∈ U ∪ T := eq ▸ mem_image_of_mem _ (Or.inl hx : x ∈ S ∪ T)
    rcases h with h|h
    · exact inside h
    · exact (Set.disjoint_left.mp apart hx ((H 1).injective (f 1 _ h).symm ▸ h)).elim
  · rw [f 1 _ hx]; exact fun m => Set.disjoint_left.mp off m hx

theorem displaced_radial_hit_clear {S T : Set Space} (hs : IsCompact S) (ht : IsCompact T)
    (ne : S.Nonempty) (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T) (o : Space) :
    ∃ δ>0, ∀ t∈Ioo (0:ℝ) δ,
      Disjoint S (shifted o t '' T) ∧ ∃ r∈Icc (0:ℝ) 1, ∃ x∈S, ∃ y∈T, r • x=shifted o t y := by
  obtain ⟨g,C,lip,station,mobile⟩ := localized_affine o ht hs.isClosed apart.symm
  refine ⟨1/((C:ℝ)+1),by positivity,?_⟩
  intro t ht'
  let k : ℝ≥0 := ⟨t,ht'.1.le⟩
  have small : k*C<1 := by
    apply NNReal.coe_lt_coe.mp
    change t*(C:ℝ)<1
    have u := (lt_div_iff₀ (show 0<(C:ℝ)+1 by positivity)).mp ht'.2
    linarith [ht'.1]
  have bound : LipschitzWith (k*C) (fun x => (-t) • g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht'.1.le]
    change t * ‖g x - g y‖ ≤ (t * (C:ℝ)) * dist x y
    rw [← dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip.dist_le_mul x y) ht'.1.le
  obtain ⟨H,_,_,_,fix,im⟩ := small_displacement_fixing small bound T S (fun x hx => by rw [mobile x hx,smul_zero])
  let U := shifted o t '' T
  have moved : H 1 '' T = U := im.trans (image_congr fun x hx => by simp [shifted,station x hx])
  have NS : ¬SphereSeparated S U := by
    rintro ⟨G,r,rp,left,right⟩
    apply nonsep
    exact ⟨(H 1).trans G,r,rp,fun x hx => by simpa [fix 1 x hx] using! left hx,
      fun x hx => right (moved ▸ mem_image_of_mem _ hx)⟩
  have disj : Disjoint S U := by
    apply Set.disjoint_left.mpr
    rintro x hx u
    obtain ⟨y,hy,e⟩ := moved.symm ▸ u
    exact Set.disjoint_left.mp apart hx ((H 1).injective (e.trans (fix 1 x hx).symm) ▸ hy)
  have cu : IsCompact U := ht.image (show Continuous (shifted o t) by unfold shifted; fun_prop)
  have hit := radial_hit_of_nonsplit hs cu.isClosed ne disj NS
  rw [Set.disjoint_left] at hit
  push_neg at hit
  obtain ⟨z,⟨⟨r,x⟩,⟨hr,hx⟩,rfl⟩,y,hy,e⟩ := hit
  exact ⟨disj,r,hr,x,hx,y,hy,e.symm⟩

theorem displaced_radial_hit {S T : Set Space} (hs : IsCompact S) (ht : IsCompact T)
    (ne : S.Nonempty) (apart : Disjoint S T) (nonsep : ¬SphereSeparated S T) (o : Space) :
    ∃ δ>0, ∀ t∈Ioo (0:ℝ) δ, ∃ r∈Icc (0:ℝ) 1, ∃ x∈S, ∃ y∈T, r • x=shifted o t y := by
  obtain ⟨δ,hδ,h⟩ := displaced_radial_hit_clear hs ht ne apart nonsep o
  exact ⟨δ,hδ,fun t ht => (h t ht).2⟩

theorem shifted_midpoint_weights (U Z F : Space) {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    0<t/2 ∧ 0<1-t ∧ t/2+t/2+(1-t)=1 ∧
      shifted ((1/2:ℝ) • (Z+U)) t F =
        (t/2) • Z + (t/2) • U + (1-t) • F := by
  refine ⟨by linarith [ht.1],by linarith [ht.2],by ring,?_⟩
  unfold shifted
  module

theorem limiting_disk_meets_plane_at_apex (h : Space →L[ℝ] ℝ) (F Z U : Space)
    (positiveZ : 0 < h (Z-F)) (positiveU : 0 < h (U-F))
    {z u : ℝ} (hz : 0 ≤ z) (hu : 0 ≤ u)
    (onPlane : h (z • (Z-F) + u • (U-F)) = 0) :
    F + z • (Z-F) + u • (U-F) = F := by
  rw [map_add, map_smul, map_smul] at onPlane
  change z * h (Z-F) + u * h (U-F) = 0 at onPlane
  have pz := mul_nonneg hz positiveZ.le
  have pu := mul_nonneg hu positiveU.le
  have zz : z=0 := (mul_eq_zero.mp (show z*h (Z-F)=0 by linarith)).resolve_right positiveZ.ne'
  have zu : u=0 := (mul_eq_zero.mp (show u*h (U-F)=0 by linarith)).resolve_right positiveU.ne'
  simp [zz,zu]

theorem prescribed_chord_height (h : Space →L[ℝ] ℝ) (O A B : Space)
    {r δ : ℝ} (hr : 0<r) (hd : δ≠0)
    (ha : h (A-O)=δ) (hb : h (B-O)=-(1-r)*δ/r) (s : ℝ) :
    h (edge A B s-O)=0 ↔ s=r := by
  have eq : edge A B s-O = (1-s) • (A-O) + s • (B-O) := by unfold edge; module
  rw [eq,map_add,map_smul,map_smul,ha,hb]
  change (1-s)*δ+s*(-(1-r)*δ/r)=0 ↔ s=r
  field_simp [hr.ne']
  constructor
  · intro hh
    have prod : (s-r)*δ=0 := by linarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hd)
  · rintro rfl
    ring

end Trefoil
