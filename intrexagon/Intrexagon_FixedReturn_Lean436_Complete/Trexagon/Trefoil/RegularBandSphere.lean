import TrexagonCompat
import Trefoil.RegularRailSphere
import Trefoil.Tube

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology NNReal
noncomputable section
open private fullStrand from Trefoil.FullBandSpanningArc
open private strand_in_disk from CrossingBands
open private sphere_width_mask from Trefoil.RegularRailSphere

noncomputable def bandCoreCoordinates (k : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1,p.2+(1/2:ℂ)*fullStrand k p.1)

private theorem railClosure_image (D : (ℝ × ℂ) ≃ₜ Space) (M : Space ≃ₜ Space) (O : Set (ℝ × ℂ)) (k : ℝ) :
    M '' railClosure D O k=railClosure (D.trans M) O k := by
  unfold railClosure
  rw [image_union,image_iUnion,image_image]; congr 1
  apply iUnion_congr; intro e; rw [←range_comp]; rfl

noncomputable def bandMaterialCoordinates (k : ℝ) (u : Time) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1,p.2+u.val • fullStrand k p.1)

private theorem strand_half_bound {k : ℝ} (sk : |k|<1/4) (z : Time) : ‖crossingStrand k z‖≤1/2 := by
  let x := 1-2*z.val
  have dom : -1≤x ∧ x≤1 := by dsimp [x]; constructor <;> linarith [z.property.1,z.property.2]
  have lo : 0≤1-x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr dom.2) (show 0≤1+x by linarith [dom.1])]
  have hi : 1-x^2≤1 := by linarith [sq_nonneg x]
  have kp : 0≤1/2-k := by linarith [(abs_lt.mp sk).2]
  have km : 0≤1/2+k := by linarith [(abs_lt.mp sk).1]
  have k2 : k^2≤1/4 := by nlinarith only [mul_nonneg kp km]
  have bound := mul_le_mul k2 (mul_le_of_le_one_left lo hi) (mul_nonneg lo lo) (by norm_num)
  have eq := Complex.sq_norm (crossingStrand k z)
  change ‖crossingStrand k z‖^2=x/2*(x/2)+(k*(1-x^2))*(k*(1-x^2)) at eq
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
  nlinarith only [eq,bound]

set_option maxHeartbeats 1200000 in

theorem isotopic_crossing_of_transverse_material_graph (u : C(ℝ,Time)) (D : (ℝ × ℂ) ≃ₜ Space)
    (O : Set (ℝ × ℂ)) (compact : IsCompact O) {k j r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (core : ∀ z : Time, ‖D (bandMaterialCoordinates k (u z.val) (z.val,0))‖=r ↔ z.val=c)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r)
    (outside : ∀ p∈O, (p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) ∧ ‖D p‖≠r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖D (bandMaterialCoordinates k (u p.1) p)‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic (railClosure D O k) (railClosure D O j) := by
  obtain ⟨mask,rangeV,one,vanish,bad⟩ := sphere_width_mask D hc ends
  let coeff (s : ℝ) := (1-mask s)*(u s).val
  have unit (s : ℝ) : coeff s∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (sub_nonneg.mpr (rangeV s).2) (u s).property.1,
      mul_le_one₀ (sub_le_self _ (rangeV s).1) (u s).property.1 (u s).property.2⟩
  let step (s : ℝ) := coeff s • fullStrand k s
  let shift : C(ℝ,ℝ × ℂ) := ⟨fun s => (0,step s),by dsimp [step,coeff]; fun_prop⟩
  have half (s : ℝ) : ‖step s‖≤1/2 := by
    dsimp only [step]; rw [norm_smul,Real.norm_of_nonneg (unit s).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unit s).2).trans (strand_half_bound sk _)
  have small (s : ℝ) : ‖shift s‖≤1/2 :=
    max_le (by norm_num : ‖(0:ℝ)‖≤1/2) (half s)
  let weight (p : ℝ × ℂ) := min (1/2:ℝ) (max 0 (1-‖p.2‖))
  have ls : LipschitzWith 1 (Prod.snd : ℝ × ℂ → ℂ) := LipschitzWith.of_dist_le_mul (fun x y => by
    simpa [Prod.dist_eq] using! le_max_right (dist x.1 y.1) (dist x.2 y.2))
  have lip : LipschitzWith 1 weight := by
    simpa only [zero_add,one_mul] using!
      ((((LipschitzWith.const (1:ℝ)).sub (lipschitzWith_one_norm.comp ls)).const_max 0).const_min (1/2))
  obtain ⟨H,_,_,act⟩ := Cap.fiber_shift_motion (ContinuousLinearMap.fst ℝ ℝ ℂ) shift (by intro s; rfl) small weight lip
  let A := (H 1).trans (H 1)
  let E := A.trans D
  have fixed (p : ℝ × ℂ) (out : p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) : A p=p := by
    have eq : H 1 p=p := by
      rw [act]
      rcases out with before|after|far
      · simp [shift,step,coeff,one _ (.inl before)]
      · simp [shift,step,coeff,one _ (.inr after)]
      · simp [weight,max_eq_left (sub_nonpos.mpr far)]
    change H 1 (H 1 p)=p
    rw [eq,eq]
  have once (p : ℝ × ℂ) (close : ‖p.2‖≤1/2) :
      H 1 p=(p.1,p.2+(1/2:ℝ) • step p.1) := by
    have w : weight p=1/2 := min_eq_left ((by linarith : 1/2≤1-‖p.2‖).trans (le_max_right ..))
    rw [act,w]; ext <;> simp [shift]
  have expr (p : ℝ × ℂ) (close : ‖p.2‖≤1/4) : A p=(p.1,p.2+step p.1) := by
    have next : ‖p.2+(1/2:ℝ) • step p.1‖≤1/2 := by
      have tri := norm_add_le p.2 ((1/2:ℝ) • step p.1)
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0≤(1/2:ℝ))] at tri
      linarith [half p.1]
    change H 1 (H 1 p)=_
    rw [once p (by linarith only [close]),once (p.1,p.2+(1/2:ℝ) • step p.1) next]
    congr 1
    change p.2+(1/2:ℝ) • step p.1+(1/2:ℝ) • step p.1=_
    module
  have center {p : ℝ × ℂ} (z : mask p.1=0) (small : ‖p.2‖≤1/4) :
      A p=bandMaterialCoordinates k (u p.1) p := by rw [expr p small]; simp [bandMaterialCoordinates,step,coeff,z]
  have axis (t : Time) : ‖E (t.val,0)‖=r ↔ t.val=c := by
    have small0 : ‖(0:ℂ)‖≤1/4 := by norm_num
    let w : Time := ⟨coeff t.val,unit t.val⟩
    have formula : A (t.val,0)=chordBand k (t,w) := by
      calc
        A (t.val,0) = (t.val,(0:ℂ)+step t.val) := expr (t.val,0) small0
        _ = chordBand k (t,w) := by
          simp only [zero_add,step,chordBand,fullStrand,w,Complex.real_smul,ContinuousMap.comp_apply,
            ContinuousMap.coe_mk,projIcc_val]
    change ‖D (A (t.val,0))‖=r ↔ _
    constructor
    · intro hit
      have zero := bad t w (by rwa [←formula])
      exact (core t).mp (by rwa [←center (p:=(t.val,0)) zero small0])
    · intro eq
      rw [center (p:=(t.val,0)) (show mask t.val=0 from eq ▸ vanish.self_of_nhds) small0]; exact (core t).mpr eq
  have localEq : ∀ᶠ p : ℝ × ℂ in 𝓝 (c,0), E p=D (bandMaterialCoordinates k (u p.1) p) := by
    have nb : ∀ᶠ p : ℝ × ℂ in 𝓝 (c,0), ‖p.2‖<1/4 :=
      continuous_snd.norm.continuousAt.eventually_lt_const (by norm_num)
    filter_upwards [continuous_fst.continuousAt (x:=(c,(0:ℂ))) vanish,nb] with p zero near
    exact congrArg D (center zero near.le)
  have prop := isotopic_crossing_of_transverse_rail E O compact nk sk sj lo hi rp hc axis
    (fun z hz u => by
      change ‖D (A (chordBand k (z,u)))‖≠r
      rw [fixed _ (by rcases hz with rfl|rfl; exacts [.inl le_rfl,.inr (.inl le_rfl)])]
      exact ends z hz u)
    (fun p hp => ⟨(outside p hp).1,by change ‖D (A p)‖≠r; rw [fixed _ (outside p hp).1]; exact (outside p hp).2⟩)
    (der.congr_of_eventuallyEq (localEq.mono (fun _ eq => congrArg norm eq.symm))) trans
  let M := E.symm.trans D
  have reduce (v : ℝ) : M '' railClosure E O v=railClosure D O v := by
    rw [railClosure_image]
    have eq : E.trans M=D := Homeomorph.ext (fun x => by simp [M])
    rw [eq]
  rw [←reduce k,←reduce j]
  exact OneHole.Extraction.CurvedModel.ambient_image M prop

set_option maxHeartbeats 1200000 in

theorem isotopic_crossing_of_transverse_material_line (u : Time) (D : (ℝ × ℂ) ≃ₜ Space)
    (O : Set (ℝ × ℂ)) (compact : IsCompact O) {k j r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (core : ∀ z : Time, ‖D (bandMaterialCoordinates k u (z.val,0))‖=r ↔ z.val=c)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r)
    (outside : ∀ p∈O, (p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) ∧ ‖D p‖≠r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖D (bandMaterialCoordinates k u p)‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic (railClosure D O k) (railClosure D O j) :=
  isotopic_crossing_of_transverse_material_graph (ContinuousMap.const ℝ u) D O compact
    nk sk sj lo hi rp hc core ends outside der trans

set_option maxHeartbeats 1200000 in

theorem isotopic_crossing_of_transverse_band_core (D : (ℝ × ℂ) ≃ₜ Space)
    (O : Set (ℝ × ℂ)) (compact : IsCompact O) {k j r c : ℝ}
    (nk : k≠0) (sk : |k|<1/4) (sj : |j|<1/4)
    (lo : Relative 0 (crossingStrand k) 0 (halfTurn false) {0,1})
    (hi : Relative 0 (crossingStrand j) 0 (halfTurn true) {0,1})
    (rp : 0<r) (hc : c∈Ioo (0:ℝ) 1)
    (core : ∀ z : Time, ‖D (bandCoreCoordinates k (z.val,0))‖=r ↔ z.val=c)
    (ends : ∀ z : Time, z=0 ∨ z=1 → ∀ u : Time, ‖D (chordBand k (z,u))‖≠r)
    (outside : ∀ p∈O, (p.1≤0 ∨ 1≤p.1 ∨ 1≤‖p.2‖) ∧ ‖D p‖≠r)
    {L : (ℝ × ℂ) →L[ℝ] ℝ} (der : HasStrictFDerivAt (fun p => ‖D (bandCoreCoordinates k p)‖) L (c,0))
    (trans : L (1,0)≠0) :
    AmbientIsotopic (railClosure D O k) (railClosure D O j) := by
  let u : Time := ⟨1/2,by constructor <;> norm_num⟩
  have eq : bandMaterialCoordinates k u=bandCoreCoordinates k := by
    funext p; simp [bandMaterialCoordinates,bandCoreCoordinates,u,Complex.real_smul]
  exact isotopic_crossing_of_transverse_material_line u D O compact nk sk sj lo hi rp hc
    (eq.symm ▸ core) ends outside (eq.symm ▸ der) trans

end
end Trefoil.Tangle
