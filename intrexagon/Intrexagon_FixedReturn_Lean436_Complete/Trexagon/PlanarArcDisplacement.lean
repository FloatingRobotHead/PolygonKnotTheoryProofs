import TrexagonCompat
import SingleArcRerouting
import Trefoil.FiberTrackMotion
import Trefoil.DiagramLift

namespace TrexagonTransfer.SourceText.FixedPL
open Set Metric Filter Topology Trefoil PlanarBand
open scoped Topology
noncomputable section

local instance : Fact ((0:ℝ) ≤ 1) := ⟨zero_le_one⟩

private abbrev Plane := ℝ × ℝ
private abbrev vert : Space := EuclideanSpace.single 2 (1:ℝ)
private abbrev ht : Space →L[ℝ] ℝ := EuclideanSpace.proj 2
private abbrev castPlane : Plane →L[ℝ] Space := plane.toContinuousLinearMap
private abbrev xy (x : Space) : Plane := (x 0,x 1)
private theorem cxy : Continuous xy :=
  (EuclideanSpace.proj 0).continuous.prodMk (EuclideanSpace.proj 1).continuous
private theorem xy_plane (p : Plane) : xy (castPlane p) = p := rfl
private theorem ht_plane (p : Plane) : ht (castPlane p) = 0 := rfl
private theorem xy_add_vert (x : Space) (c : ℝ) : xy (x + c • vert) = xy x := by
  ext <;> simp [xy,vert,PiLp.single_apply]
private theorem ht_add_vert (x : Space) (c : ℝ) : ht (x + c • vert) = ht x + c := by
  simp [ht,vert,PiLp.single_apply]

private noncomputable def liftMap (B : C(Plane,ℝ)) (d : ℝ) : Space ≃ₜ Space where
  toFun x := x + (d*B (xy x)) • vert
  invFun x := x + (-d*B (xy x)) • vert
  left_inv x := by simp [xy_add_vert,add_assoc,←add_smul]
  right_inv x := by
    change (x + (-d * B (xy x)) • vert) + (d * B (xy (x + (-d * B (xy x)) • vert))) • vert = x
    rw [xy_add_vert,add_assoc,←add_smul]; simp
  continuous_toFun := continuous_id.add ((continuous_const.mul (B.continuous.comp cxy)).smul continuous_const)
  continuous_invFun := continuous_id.add ((continuous_const.mul (B.continuous.comp cxy)).smul continuous_const)

private theorem clift (B : C(Plane,ℝ)) : Continuous (fun v : ℝ × Space => liftMap B v.1 v.2) :=
  continuous_snd.add ((continuous_fst.mul ((B.continuous.comp cxy).comp continuous_snd)).smul continuous_const)

private theorem cliftInv (B : C(Plane,ℝ)) : Continuous (fun v : ℝ × Space => (liftMap B v.1).symm v.2) :=
  continuous_snd.add ((continuous_fst.neg.mul ((B.continuous.comp cxy).comp continuous_snd)).smul continuous_const)

private theorem time_profile (f : Time → Plane) (ef : IsEmbedding f) :
    ∃ B : C(Plane,ℝ), ∀ t : Time, B (f t) = t.val := by
  let j : C(Time,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨B,ext⟩ := j.exists_extension' (ef.continuous.isClosedEmbedding ef.injective)
  exact ⟨B,fun t => congrFun ext t⟩

theorem displace_planar_path (f g : Time → Plane) (ef : IsEmbedding f) (eg : IsEmbedding g)
    {l r : Time} (same : EqOn g f (Icc l r)ᶜ)
    (A O : Bool → Set Space) (compact : ∀ i, IsCompact (A i))
    (op : ∀ i, IsOpen (O i)) (inside : ∀ i, A i ⊆ O i)
    (clear : ∀ t ∈ Icc l r, ∀ u : Time, ∀ i,
      castPlane (f t) + u.val • (castPlane (g t) - castPlane (f t)) ∉ A i) :
    ∃ H : Space ≃ₜ Space, (∀ t, H (castPlane (f t)) = castPlane (g t)) ∧
      ∀ i, MapsTo H (A i) (O i) := by
  obtain ⟨F,pf⟩ := time_profile f ef
  obtain ⟨G,pg⟩ := time_profile g eg
  let delta (t : Time) := castPlane (g t) - castPlane (f t)
  have cd : Continuous delta := (castPlane.continuous.comp eg.continuous).sub (castPlane.continuous.comp ef.continuous)
  let track (d : ℝ) (y : Time × Time) := liftMap F d (castPlane (f y.1)) + y.2.val • delta y.1
  have ct : Continuous (fun z : ℝ × (Time × Time) => track z.1 z.2) := by
    have ci : Continuous (fun z : ℝ × (Time × Time) => (z.1,castPlane (f z.2.1))) :=
      continuous_fst.prodMk ((castPlane.continuous.comp ef.continuous).comp
        (continuous_fst.comp continuous_snd))
    have cf := (clift F).comp ci
    exact cf.add
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul (cd.comp (continuous_fst.comp continuous_snd)))
  let K := (Icc l r) ×ˢ (univ : Set Time)
  have ck : IsCompact K := isCompact_Icc.prod isCompact_univ
  let R := A false ∪ A true
  have cr : IsCompact R := (compact false).union (compact true)
  have avoid : ∀ᶠ d : ℝ in 𝓝 0, ∀ y ∈ K, ∀ x ∈ R, track d y ≠ liftMap F d x := by
    have all := (ck.prod cr).eventually_forall_of_forall_eventually (x₀:=(0:ℝ))
      (P:=fun d (z : (Time × Time) × Space) => track d z.1 ≠ liftMap F d z.2) (by
        intro z hz
        have dis : track 0 z.1 ≠ liftMap F 0 z.2 := by
          have swept : castPlane (f z.1.1) + z.1.2.val • delta z.1.1 ∉ R :=
            fun hit => hit.elim (clear _ hz.1.1 _ false) (clear _ hz.1.1 _ true)
          simpa [track,liftMap] using! (fun eq => swept (eq ▸ hz.2) :
            castPlane (f z.1.1) + z.1.2.val • delta z.1.1 ≠ z.2)
        exact (isOpen_ne_fun
          (ct.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
          ((clift F).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).mem_nhds dis)
    filter_upwards [all] with d atD y hy x hx
    exact atD (y,x) ⟨hy,hx⟩
  have keeps (i : Bool) : ∀ᶠ d : ℝ in 𝓝 0, ∀ x ∈ A i, (liftMap G d).symm (liftMap F d x) ∈ O i := by
    apply (compact i).eventually_forall_of_forall_eventually
    intro x hx
    apply (((cliftInv G).comp (continuous_fst.prodMk (clift F))).continuousAt (x := ((0:ℝ),x))).eventually
    exact (op i).mem_nhds (by simpa [liftMap] using! inside i hx)
  have small := avoid.and ((keeps false).and (keeps true))
  have avail := (small.filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and
    (self_mem_nhdsWithin : ∀ᶠ d : ℝ in 𝓝[>] (0:ℝ), d ∈ Ioi 0)
  obtain ⟨d,⟨miss,safe⟩,dp⟩ := avail.exists
  let param (h : ℝ) : Time := projIcc 0 1 zero_le_one (h/d)
  have cp : Continuous param := continuous_projIcc.comp (continuous_id.div_const d)
  let D : C(ℝ,Space) := ⟨delta ∘ param,cd.comp cp⟩
  have atD (t : Time) : D (d*t.val) = delta t := by
    change delta (projIcc 0 1 zero_le_one ((d*t.val)/d)) = _
    rw [mul_div_cancel_left₀ _ dp.ne',projIcc_of_mem _ t.property]
  have hor (h : ℝ) : ht (D h)=0 := by simp only [D,ContinuousMap.coe_mk,Function.comp_apply,delta,map_sub,ht_plane,sub_self]
  obtain ⟨M,_,bound⟩ := (isCompact_range cd).isBounded.subset_ball_lt 0 (0:Space)
  have boundD (h : ℝ) : ‖D h‖ ≤ M := (show ‖delta (param h)‖ < M by
    simpa only [mem_ball,dist_zero_right] using! bound (mem_range_self (f:=delta) (param h))).le
  let swept := track d '' K
  have compactSweep : IsCompact swept := by
    have hi : Continuous (fun y : Time × Time => (d,y)) := continuous_const.prodMk continuous_id
    have hc := ct.comp hi
    exact ck.image hc
  let obstacle := liftMap F d '' R
  have compactOb : IsCompact obstacle := cr.image (liftMap F d).continuous
  have clear' : Disjoint swept obstacle := disjoint_left.mpr (by
    rintro _ ⟨y,hy,rfl⟩ ⟨x,hx,eq⟩
    exact miss y hy x hx eq.symm)
  obtain ⟨H,_,_,_,fix,_,moves⟩ := Cap.fiber_tracks_relative_along ht D hor boundD compactSweep compactOb.isClosed clear'
  let Q := ((liftMap F d).trans (H 1)).trans (liftMap G d).symm
  refine ⟨Q,fun t => ?_,fun i x hx => ?_⟩
  · have liftf : liftMap F d (castPlane (f t)) = castPlane (f t) + (d*t.val) • vert := by
      change castPlane (f t) + (d*F (xy (castPlane (f t)))) • vert = _
      rw [xy_plane,pf]
    have liftg : liftMap G d (castPlane (g t)) = castPlane (g t) + (d*t.val) • vert := by
      change castPlane (g t) + (d*G (xy (castPlane (g t)))) • vert = _
      rw [xy_plane,pg]
    let x := liftMap F d (castPlane (f t))
    have dx : D (ht x) = delta t := by
      rw [show x = _ from liftf,ht_add_vert,ht_plane,zero_add,atD]
    change (liftMap G d).symm (H 1 x) = _
    apply (liftMap G d).symm_apply_eq.mpr
    change H 1 x = liftMap G d (castPlane (g t))
    by_cases window : t ∈ Icc l r
    · have tracked (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : x+u • D (ht x) ∈ swept := by
        rw [dx]
        exact ⟨(t,⟨u,hu⟩),⟨window,mem_univ _⟩,rfl⟩
      rw [moves x tracked 1,dx,show ((1:Time):ℝ)=1 from rfl,one_smul,liftg]
      change liftMap F d (castPlane (f t)) + (castPlane (g t) - castPlane (f t)) = _
      rw [liftf]; abel
    · have eq := same window
      have nil : D (ht x)=0 := dx.trans (by simp [delta,eq])
      rw [fix 1 x (Or.inr nil),liftg,eq]
      exact liftf
  · have inR : x ∈ R := by cases i <;> first | exact Or.inl hx | exact Or.inr hx
    change (liftMap G d).symm (H 1 (liftMap F d x)) ∈ _
    rw [fix 1 _ (Or.inl ⟨x,inR,rfl⟩)]
    cases i
    · exact safe.1 x hx
    · exact safe.2 x hx

end
end TrexagonTransfer.SourceText.FixedPL
