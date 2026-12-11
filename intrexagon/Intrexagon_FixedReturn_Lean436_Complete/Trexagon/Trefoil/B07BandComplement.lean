import TrexagonCompat
import Trefoil.SectionBProgress

namespace TrexagonTransfer
open Set Metric Filter Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open scoped Topology OnePoint
noncomputable section

private theorem convex_region_minus_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E →ₗ[ℝ] ℝ) {V K : Set E} (cv : Convex ℝ V) (flat : ∀ x∈K, z x=0)
    {a b c : E} (ha : a∈V) (above : 0<z a) (hb : b∈V) (below : z b<0)
    (hc : c∈V) (zc : z c=0) (clear : c∉K) : IsPreconnected (V \ K) := by
  let half (h : E →ₗ[ℝ] ℝ) := {x | x∈V \ K ∧ 0≤h x}
  have one (h : E →ₗ[ℝ] ℝ) (hz : ∀ x∈K, h x=0) {m : E} (hm : m∈V) (pos : 0<h m) :
      IsPreconnected (half h) := by
    have member : m∈half h := ⟨⟨hm,fun hk => pos.ne' (hz _ hk)⟩,pos.le⟩
    have star : StarConvex ℝ m (half h) := by
      rintro y ⟨⟨hy,off⟩,nonneg⟩ u v hu hv total
      rcases eq_or_lt_of_le hu with h0|positive
      · have h1 : v=1 := by linarith
        simpa [←h0,h1] using! (show y∈half h from ⟨⟨hy,off⟩,nonneg⟩)
      have strictly : 0<h (u • m+v • y) := by
        simp only [map_add,map_smul,smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (mul_pos positive pos) (mul_nonneg hv nonneg)
      exact ⟨⟨cv hm hy hu hv total,fun hk => strictly.ne' (hz _ hk)⟩,strictly.le⟩
    have path : IsPathConnected (half h) :=
      ⟨m,member,fun {y} hy => JoinedIn.of_segment_subset (star.segment_subset hy)⟩
    exact path.isConnected.isPreconnected
  have up := one z flat ha above
  have down := one (-z) (by intro x hx; simp [flat x hx]) hb (by simpa using! below)
  have joined := IsPreconnected.union c (show c∈half z from ⟨⟨hc,clear⟩,zc.ge⟩)
    (show c∈half (-z) from ⟨⟨hc,clear⟩,by simp [zc]⟩) up down
  convert! joined using 1
  ext x
  exact ⟨fun hx => (le_total 0 (z x)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,by simpa using! h⟩),
    fun h => h.elim (fun m => m.1) (fun m => m.1)⟩

private theorem local_deletion {X : Type*} [TopologicalSpace X] {U D : Set X}
    (conn : IsPreconnected U) (sub : D⊆U) (dense : U⊆closure D)
    (pieces : ∀ x∈U, ∃ V : Set X, IsOpen V ∧ x∈V ∧ IsPreconnected (V ∩ D)) :
    IsPreconnected D := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro a b ca cb cover dis
  let P := closure (D∩a)
  let Q := closure (D∩b)
  have allU : U⊆P∪Q := by
    have d : D⊆(D∩a)∪(D∩b) := fun x hx => (cover hx).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)
    exact dense.trans ((closure_mono d).trans (closure_union ..).le)
  have apart : U∩(P∩Q)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx,xp,xq⟩
    obtain ⟨V,op,here,joined⟩ := pieces x hx
    obtain ⟨p,pv,pd,pa⟩ := _root_.mem_closure_iff.mp xp V op here
    obtain ⟨q,qv,qd,qb⟩ := _root_.mem_closure_iff.mp xq V op here
    have empty : (V∩D)∩(a∩b)=∅ := subset_empty_iff.mp (by
      rw [←dis]
      exact fun _ h => ⟨h.1.2,h.2⟩)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp joined a b ca cb
      (fun _ h => cover h.2) empty) with left|right
    · exact dis.subset (show q∈D∩(a∩b) from ⟨qd,left ⟨qv,qd⟩,qb⟩)
    · exact dis.subset (show p∈D∩(a∩b) from ⟨pd,pa,right ⟨pv,pd⟩⟩)
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp conn P Q isClosed_closure
    isClosed_closure allU apart).imp (fun l => sub.trans (l.trans (ca.closure_subset_iff.mpr inter_subset_right)))
      (fun h => sub.trans (h.trans (cb.closure_subset_iff.mpr inter_subset_right)))

private noncomputable def height3 : Space →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜:=ℝ) (2 : Fin 3)).toLinearMap

private theorem circle_flat {x : Space} (hx : x∈roundCircle) : height3 x=0 ∧ ‖x‖=1 := by
  obtain ⟨t,rfl⟩ := hx
  refine ⟨rfl,?_⟩
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_three]
  simp [Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]

private theorem circle_passage {x : Space} (hx : x∈roundCircle) {V : Set Space} (nh : V∈𝓝 x) :
    (∃ a∈V, 0<height3 a) ∧ (∃ b∈V, height3 b<0) ∧ (∃ c∈V, height3 c=0 ∧ c∉roundCircle) := by
  let n : Space := !₂[0,0,(1:ℝ)]
  have nz : height3 n=1 := rfl
  obtain ⟨flat,unit⟩ := circle_flat hx
  have up : Continuous (fun t : ℝ => x+t • n) := by fun_prop
  have down : Continuous (fun t : ℝ => x-t • n) := by fun_prop
  have outward : Continuous (fun t : ℝ => (1+t) • x) := by fun_prop
  have eventual : ∀ᶠ t : ℝ in 𝓝 0, x+t • n∈V ∧ x-t • n∈V ∧ (1+t) • x∈V := by
    have a : ∀ᶠ t in 𝓝 (0:ℝ), x+t • n∈V := up.continuousAt (by simpa using! nh)
    have b : ∀ᶠ t in 𝓝 (0:ℝ), x-t • n∈V := down.continuousAt (by simpa using! nh)
    have c : ∀ᶠ t in 𝓝 (0:ℝ), (1+t) • x∈V := outward.continuousAt (by simpa using! nh)
    exact a.and (b.and c)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu,hd,ho⟩ := (Filter.Eventually.and pos (eventual.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨_,hu,by simpa [flat,nz] using! ht⟩,⟨_,hd,by simpa [flat,nz] using! ht⟩,
    ⟨_,ho,by simp [flat],?_⟩⟩
  intro hit
  have norm1 := (circle_flat hit).2
  rw [norm_smul,Real.norm_of_nonneg (by linarith),unit,mul_one] at norm1
  linarith

theorem compact_roundCircle : IsCompact roundCircle := by
  have eq : roundCircle = (fun t : ℝ => (!₂[Real.cos t,Real.sin t,(0:ℝ)] : Space)) '' Icc 0 (2*Real.pi) := by
    apply Set.Subset.antisymm _ (image_subset_range ..)
    rintro _ ⟨t,rfl⟩
    obtain ⟨k,hk,_⟩ := existsUnique_sub_zsmul_mem_Ico (show 0<2*Real.pi by positivity) t 0
    refine ⟨t-k • (2*Real.pi),⟨hk.1,by simpa using! hk.2.le⟩,?_⟩
    simp [zsmul_eq_mul,Real.cos_sub_int_mul_two_pi,Real.sin_sub_int_mul_two_pi]
  rw [eq]
  exact (isCompact_Icc.image (show Continuous (fun t : ℝ => (!₂[Real.cos t,Real.sin t,(0:ℝ)] : Space)) by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi; intro i; fin_cases i <;> simp [Function.comp_def] <;> fun_prop))

theorem delete_roundCircle {U : Set Space} (op : IsOpen U) (conn : IsPreconnected U) :
    IsPreconnected (U \ roundCircle) := by
  apply local_deletion conn diff_subset
  · intro x hx
    by_cases knot : x∈roundCircle
    · apply _root_.mem_closure_iff.mpr
      intro V ov xv
      obtain ⟨c,⟨cv,cu⟩,_,cc⟩ := (circle_passage knot (inter_mem (ov.mem_nhds xv) (op.mem_nhds hx))).2.2
      exact ⟨c,cv,cu,cc⟩
    · exact subset_closure ⟨hx,knot⟩
  · intro x hx
    by_cases knot : x∈roundCircle
    · obtain ⟨d,dp,inc⟩ := Metric.isOpen_iff.mp op x hx
      let V := ball x d
      have here : x∈V := mem_ball_self dp
      obtain ⟨⟨a,ha,za⟩,⟨b,hb,zb⟩,c,hc,zc,off⟩ := circle_passage knot (isOpen_ball.mem_nhds here)
      have same : V∩(U \ roundCircle)=V \ roundCircle :=
        Set.ext (fun _ => ⟨fun m => ⟨m.1,m.2.2⟩,fun m => ⟨m.1,inc m.1,m.2⟩⟩)
      refine ⟨V,isOpen_ball,here,same ▸ ?_⟩
      exact convex_region_minus_flat height3 (convex_ball ..) (fun _ h => (circle_flat h).1)
        ha za hb zb hc zc off
    · have openD := op.inter compact_roundCircle.isClosed.isOpen_compl
      obtain ⟨d,dp,inc⟩ := Metric.isOpen_iff.mp openD x ⟨hx,knot⟩
      refine ⟨ball x d,isOpen_ball,mem_ball_self dp,?_⟩
      rw [inter_eq_left.mpr (show ball x d⊆U \ roundCircle from inc)]
      exact (convex_ball x d).isPreconnected

theorem material_complement_connected (J : (ℝ × ℂ) ≃ₜ Space) :
    IsPreconnected (range (J ∘ coord))ᶜ := by
  let h : (ℝ × ℂ) →ₗ[ℝ] ℝ := Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ)
  have material : IsPreconnected ((univ : Set (ℝ × ℂ)) \ range coord) := by
    apply convex_region_minus_flat h convex_univ (by rintro _ ⟨p,rfl⟩; rfl)
      (a:=(0,Complex.I)) (b:=(0,-Complex.I)) (c:=(-1,0)) (mem_univ _) (by change 0 < Complex.I.im; norm_num)
      (mem_univ _) (by change (-Complex.I).im < 0; norm_num) (mem_univ _) rfl
    rintro ⟨p,hp⟩
    have neg : p.1.val = -1 := congrArg Prod.fst hp
    linarith [p.1.property.1]
  have img := (J.isPreconnected_image).2 (show IsPreconnected (range coord)ᶜ by simpa only [compl_eq_univ_diff] using! material)
  rwa [Set.image_compl_eq J.bijective,←Set.range_comp] at img

theorem banded_complement_connected (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    (unk : IsUnknot S) : IsPreconnected ((range (J ∘ coord) ∪ S)ᶜ) := by
  let U := (range (J ∘ coord))ᶜ
  have bandc : Continuous (J ∘ coord) := J.continuous.comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)))
  have op : IsOpen U := (isCompact_range bandc).isClosed.isOpen_compl
  obtain ⟨H,_,_,_,onto⟩ := unk
  let F := H 1
  have h := delete_roundCircle (F.isOpenMap U op) (F.isPreconnected_image.2 (material_complement_connected J))
  have eqS : F '' S = roundCircle := onto
  rw [←eqS,←Set.image_diff F.injective,F.isPreconnected_image] at h
  simpa only [compl_union,diff_eq, U] using! h

theorem banded_complement_dense (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space}
    (unk : IsUnknot S) : Dense ((range (J ∘ coord) ∪ S)ᶜ) := by
  have dc : Dense roundCircleᶜ := by
    apply dense_iff_inter_open.mpr
    rintro V ov ⟨x,hx⟩
    by_cases on : x∈roundCircle
    · obtain ⟨c,cv,_,off⟩ := (circle_passage on (ov.mem_nhds hx)).2.2
      exact ⟨c,cv,off⟩
    · exact ⟨x,hx,on⟩
  have dm : Dense (range coord)ᶜ := by
    apply dense_iff_inter_open.mpr
    rintro V ov ⟨x,hx⟩
    by_cases on : x∈range coord
    · obtain ⟨p,rfl⟩ := on
      let f (t : ℝ) : ℝ × ℂ := (p.1.val,(p.2.val:ℂ)+t*Complex.I)
      have cf : Continuous f := by unfold f; fun_prop
      have at0 : f 0=coord p := by simp [f,coord]
      have ev : ∀ᶠ t : ℝ in 𝓝 0, f t∈V := cf.continuousAt (ov.mem_nhds (at0 ▸ hx))
      have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
      obtain ⟨t,ht,here⟩ := (Filter.Eventually.and pos (ev.filter_mono nhdsWithin_le_nhds)).exists
      refine ⟨f t,here,?_⟩
      rintro ⟨q,eq⟩
      have im := congrArg (fun y : ℝ × ℂ => y.2.im) eq
      exact ht.ne (by simpa [coord,f] using! im)
    · exact ⟨x,hx,on⟩
  obtain ⟨H,_,_,_,onto⟩ := unk
  let F := H 1
  have ds := F.symm.surjective.denseRange.dense_image F.symm.continuous dc
  rw [Set.image_compl_eq F.symm.bijective,←(show F '' S=roundCircle from onto),
    F.image_symm, F.preimage_image] at ds
  have db := J.surjective.denseRange.dense_image J.continuous dm
  rw [Set.image_compl_eq J.bijective,←Set.range_comp] at db
  have bandc : Continuous (J ∘ coord) := J.continuous.comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)))
  rw [compl_union]
  exact db.inter_of_isOpen_left ds (isCompact_range bandc).isClosed.isOpen_compl

end
end TrexagonTransfer
