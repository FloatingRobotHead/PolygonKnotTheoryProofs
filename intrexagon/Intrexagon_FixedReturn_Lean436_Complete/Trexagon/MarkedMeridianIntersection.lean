import TrexagonCompat
import MarkedBandMeridians
import Mathlib.Geometry.Manifold.Instances.Sphere

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private noncomputable def swapXY : XYZ ≃ₜ XYZ where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem swap_wall (d : ℝ) (p : XYZ) :
    swapXY p ∈ frontier (box d) ↔ p ∈ frontier (box d) := by
  rw [wall_iff,wall_iff]
  have bx : swapXY p ∈ box d ↔ p ∈ box d := and_left_comm
  have ix : swapXY p ∈ inside d ↔ p ∈ inside d := and_left_comm
  exact and_congr bx (not_congr ix)

theorem rail_disk_chart {d : ℝ} (hd : 0 < d) :
    ∃ f : ℂ → XYZ, IsEmbedding f ∧ f '' closedBall 0 1 = railDisk d ∧
      f '' sphere 0 1 = railRim d := by
  obtain ⟨g,eg,hb,hw⟩ := disk_chart hd
  refine ⟨swapXY ∘ g,swapXY.isEmbedding.comp eg,?_,?_⟩
  · rw [image_comp,hb]
    ext p
    constructor
    · rintro ⟨q,⟨⟨hx,hy,hz⟩,eq⟩,rfl⟩
      exact ⟨⟨hy,hx,hz⟩,eq⟩
    · rintro ⟨⟨hx,hy,hz⟩,eq⟩
      exact ⟨swapXY p,⟨⟨hy,hx,hz⟩,eq⟩,rfl⟩
  · rw [image_comp,hw]
    ext p
    constructor
    · rintro ⟨q,⟨m,eq⟩,rfl⟩
      exact ⟨(swap_wall d q).mpr m,eq⟩
    · rintro ⟨m,eq⟩
      exact ⟨swapXY p,⟨(swap_wall d p).mpr m,eq⟩,rfl⟩

theorem standard_rims_meet_twice {d : ℝ} (hd : 0 < d) :
    rim d ∩ railRim d =
      {((1/2:ℝ), (1/2:ℝ), -d), ((1/2:ℝ), (1/2:ℝ), d)} := by
  have h : (1/2:ℝ) ∈ Ioo (-d) (1+d) := ⟨by linarith,by linarith⟩
  have hc : (1/2:ℝ) ∈ Icc (-d) (1+d) := ⟨h.1.le,h.2.le⟩
  ext ⟨x,y,z⟩
  constructor
  · rintro ⟨⟨w,hx⟩,_,hy⟩
    change x = 1/2 at hx
    change y = 1/2 at hy
    subst x
    subst y
    obtain ⟨⟨_,_,hz⟩,off⟩ := (wall_iff _ _).mp w
    by_cases bot : z = -d
    · exact Or.inl (by rw [bot])
    · exact Or.inr (by
        have top : z = d := by
          by_contra top
          exact off ⟨h,h,lt_of_le_of_ne hz.1 (Ne.symm bot),lt_of_le_of_ne hz.2 top⟩
        rw [top]; rfl)
  · rintro (hpt|hpt)
    · cases hpt
      have w := (wall_iff d ((1/2:ℝ), (1/2:ℝ), -d)).mpr
        ⟨⟨hc,hc,le_rfl,by dsimp; linarith⟩,fun q => (lt_irrefl _) q.2.2.1⟩
      exact ⟨⟨w,rfl⟩,w,rfl⟩
    · change (_,_,_) = (_,_,_) at hpt
      cases hpt
      have w := (wall_iff d ((1/2:ℝ), (1/2:ℝ), d)).mpr
        ⟨⟨hc,hc,by dsimp; linarith,le_rfl⟩,fun q => (lt_irrefl _) q.2.2.2⟩
      exact ⟨⟨w,rfl⟩,w,rfl⟩

theorem marked_meridians_meet_at_least_twice {d : ℝ} (hd : 0 < d)
    (H : frontier (box d) ≃ₜ frontier (box d))
    (fixed : ∀ k, H ⟨port d k,port_wall hd k⟩ = ⟨port d k,port_wall hd k⟩) :
    ∃ v w : frontier (box d), v ≠ w ∧ v.val ∈ railRim d ∧ w.val ∈ railRim d ∧
      (H v).val ∈ rim d ∧ (H w).val ∈ rim d := by
  let line (e : Bool) (t : Time) : frontier (box d) :=
    ⟨(wallX d e,t.val,0),face_line_wall hd e t.property⟩
  have cl (e) : Continuous (line e) :=
    (continuous_const.prodMk (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  have hit (e : Bool) : ∃ v : frontier (box d),
      v.val ∈ railRim d ∧ (H v).val.1 = wallX d e := by
    let f (t : Time) := (H.symm (line e t)).val.2.1
    have cf : Continuous f := continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp (H.symm.continuous.comp (cl e))))
    have ends (t : Bool) : H.symm ⟨port d (e,t),port_wall hd (e,t)⟩ =
        ⟨port d (e,t),port_wall hd (e,t)⟩ := H.symm_apply_eq.mpr (fixed (e,t)).symm
    have a : f 0 = 0 := congrArg (fun v : frontier (box d) => v.val.2.1) (ends false)
    have b : f 1 = 1 := congrArg (fun v : frontier (box d) => v.val.2.1) (ends true)
    obtain ⟨t,ht⟩ := intermediate_value_univ (0:Time) 1 cf
      (show (1/2:ℝ) ∈ Icc (f 0) (f 1) by rw [a,b]; norm_num)
    exact ⟨_,⟨(H.symm (line e t)).property,ht⟩,by rw [H.apply_symm_apply]⟩
  obtain ⟨g,eg,_,onto⟩ := rail_disk_chart hd
  let C := sphere (0:ℂ) 1
  let γ (z : C) : frontier (box d) :=
    ⟨g z.val, (show g z.val ∈ railRim d from onto ▸ mem_image_of_mem g z.property).1⟩
  have cγ : Continuous γ := (eg.continuous.comp continuous_subtype_val).subtype_mk _
  have ends (e : Bool) : ∃ z : C, (H (γ z)).val.1 = wallX d e := by
    obtain ⟨v,hv,he⟩ := hit e
    obtain ⟨z,hz,eq⟩ := (onto ▸ hv : v.val ∈ g '' sphere 0 1)
    exact ⟨⟨z,hz⟩,(congrArg (fun w : frontier (box d) => (H w).val.1) (Subtype.ext eq)).trans he⟩
  obtain ⟨a,ha⟩ := ends true
  obtain ⟨b,hb⟩ := ends false
  have dim : 1 < Module.rank ℝ ℂ := Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; decide)
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere dim 0 1)
  let x (z : C) := (H (γ z)).val.1
  have cx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp (H.continuous.comp cγ))
  have between : (1/2:ℝ) ∈ Icc (x a) (x b) := by
    change (1/2:ℝ) ∈ Icc (H (γ a)).val.1 (H (γ b)).val.1
    rw [ha,hb]
    constructor <;> dsimp [wallX] <;> linarith
  obtain ⟨z,hz⟩ := intermediate_value_univ a b cx between
  letI : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩
  let T := stereographic' 1 z
  have punctured : IsPreconnected ({z}ᶜ : Set C) := by
    have onto : T.symm '' T.target = T.source := T.symm_image_target_eq_source
    have ct : IsPreconnected T.target := by rw [show T.target = univ from stereographic'_target z]; exact isPreconnected_univ
    exact (stereographic'_source (n := 1) z) ▸ (onto ▸ (ct.image _ T.continuousOn_symm))
  have az : a ∈ ({z}ᶜ : Set C) := by
    rintro (rfl : a = z)
    change (H (γ a)).val.1 = 1/2 at hz
    rw [ha] at hz
    dsimp [wallX] at hz
    linarith
  have bz : b ∈ ({z}ᶜ : Set C) := by
    rintro (rfl : b = z)
    change (H (γ b)).val.1 = 1/2 at hz
    rw [hb] at hz
    dsimp [wallX] at hz
    linarith
  obtain ⟨w,hw,hx⟩ := punctured.intermediate_value az bz cx.continuousOn between
  refine ⟨γ z,γ w,?_,onto ▸ mem_image_of_mem g z.property,onto ▸ mem_image_of_mem g w.property,
    ⟨(H (γ z)).property,hz⟩,(H (γ w)).property,hx⟩
  intro equal
  have ez : z.val = w.val := eg.injective (congrArg Subtype.val equal)
  exact hw (Subtype.ext ez.symm)

end
end TrexagonTransfer.MarkedBandBall
