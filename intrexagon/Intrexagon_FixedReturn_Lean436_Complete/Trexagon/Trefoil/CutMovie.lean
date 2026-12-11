import TrexagonCompat
import Trefoil.SimultaneousCuts

namespace Trefoil
open Set Filter Metric
open scoped Topology

namespace ResolvedSweep
variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)
noncomputable def events := ⋃ i ∈ (D.sites : Set ℝ), secantEvents K a (D.cut i).1 (D.cut i).2 L R
theorem events_finite : D.events.Finite := D.sites.finite_toSet.biUnion D.finiteEvents

noncomputable def retainedParams (s : ℝ) := {x ∈ Icc a s | ∀ i ∈ D.sites, x ∉ Ioo (D.cut i).1 (D.cut i).2}
theorem compact_params (s : ℝ) : IsCompact (D.retainedParams s) := by
  have eq : D.retainedParams s = Icc a s ∩ ⋂ i ∈ D.sites, (Ioo (D.cut i).1 (D.cut i).2)ᶜ := by
    ext x; simp [retainedParams]
  rw [eq]; exact isCompact_Icc.inter_right (isClosed_biInter (fun _ _ => isOpen_Ioo.isClosed_compl))

noncomputable def segments := ⋃ i ∈ (D.sites : Set ℝ), cutEdge K (D.cut i)
theorem compact_segments : IsCompact D.segments := D.sites.finite_toSet.isCompact_biUnion
  (fun i _ => isCompact_Icc.image (show Continuous (edge (K.curve (D.cut i).1) (K.curve (D.cut i).2)) by unfold edge; fun_prop))

theorem endpoint_kept (i) (hi : i∈D.sites) {x} (endpt : x=(D.cut i).1 ∨ x=(D.cut i).2) :
    ∀ j ∈ D.sites, x ∉ Ioo (D.cut j).1 (D.cut j).2 := by
  have ord := D.order i hi
  have lr := ord.2.1.trans ord.2.2.1
  have h : x∈Icc (D.cut i).1 (D.cut i).2 := by
    rcases endpt with rfl|rfl
    · exact left_mem_Icc.mpr lr.le
    · exact right_mem_Icc.mpr lr.le
  intro j hj inside
  by_cases same : i=j
  · subst j; rcases endpt with rfl|rfl
    · exact lt_irrefl _ inside.1
    · exact lt_irrefl _ inside.2
  exact Set.disjoint_left.mp (D.apart hi hj same) (D.localArc i hi ⟨x,h,rfl⟩)
    (D.localArc j hj ⟨x,Ioo_subset_Icc_self inside,rfl⟩)

theorem segment_intersection (ha : a∈Ico 0 1) (Ra : R<a+1) {b} (hb : b∈Icc L R)
    {w : ℝ} (hw : w∈Icc (0:ℝ) 1) (seg : edge (K.curve a) (K.curve b) w ∈ D.segments) :
    ∃ i ∈ D.sites, ∃ v ∈ Ioo (0:ℝ) 1, w ∈ Ioo (0:ℝ) 1 ∧
      edge (K.curve (D.cut i).1) (K.curve (D.cut i).2) v=edge (K.curve a) (K.curve b) w := by
  obtain ⟨i,hi,v,hv,eq⟩ := mem_iUnion₂.mp seg
  have o := D.order i hi
  let l := (D.cut i).1
  let r := (D.cut i).2
  have lr : l<r := o.2.1.trans o.2.2.1
  have rb : r<b := o.2.2.2.trans_le hb.1
  have bturn := hb.2.trans_lt Ra
  have ept (x : ℝ) (hx : x=l ∨ x=r) (e : K.curve x=edge (K.curve a) (K.curve b) w) : False := by
    have ax : a<x := hx.elim (fun h => h ▸ o.1) (fun h => h ▸ o.1.trans lr)
    have xb : x<b := hx.elim (fun h => h ▸ lr.trans rb) (fun h => h ▸ rb)
    rcases hw.1.eq_or_lt with z|lo
    · exact distinct_in_turn K ha le_rfl ax (xb.trans bturn) (by simpa [←z,edge] using! e)
    rcases hw.2.eq_or_lt with z|up
    · exact distinct_in_turn K ha ax.le xb bturn (by simpa [z,edge] using! e.symm)
    obtain ⟨j,hj,inJ⟩ := D.retained b hb x ⟨ax,xb⟩ w ⟨lo,up⟩ e
    exact D.endpoint_kept i hi hx j hj inJ
  rcases hv.1.eq_or_lt with z|lo
  · exact (ept l (Or.inl rfl) (by simpa [←z,edge,l] using! eq)).elim
  rcases hv.2.eq_or_lt with z|up
  · exact (ept r (Or.inr rfl) (by simpa [z,edge,r] using! eq)).elim
  have away := Set.disjoint_left.mp (D.clear i hi) ⟨v,⟨lo,up⟩,eq⟩
  rcases hw.1.eq_or_lt with z|wl
  · exfalso; apply away; left; exact ⟨a,left_mem_Icc.mpr o.1.le,by simp [←z,edge]⟩
  rcases hw.2.eq_or_lt with z|wh
  · exfalso; apply away; right; exact ⟨b,⟨rb.le,hb.2⟩,by simp [z,edge]⟩
  exact ⟨i,hi,v,⟨lo,up⟩,⟨wl,wh⟩,eq⟩

private theorem segment_clear (ha : a∈Ico 0 1) (Ra : R<a+1) {b} (hb : b∈Icc L R)
    (regular : b ∉ D.events) : Disjoint D.segments (edge (K.curve a) (K.curve b) '' Icc 0 1) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨w,hw,rfl⟩
  obtain ⟨i,hi,v,hv,m,e⟩ := D.segment_intersection ha Ra hb hw h
  exact regular (mem_iUnion₂.mpr ⟨i,hi,hb,v,hv,w,m,e⟩)

end ResolvedSweep

namespace Slide.SourceFan
variable {K : AnalyticKnot} {a b : ℝ}

theorem compact_clearance (F : SourceFan K a b) {S : Set Space} (comp : IsCompact S)
    (miss : Disjoint S (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∃ δ > 0, ∀ x ∈ S, F.D (x-F.O)≠0 → |F.angle x-F.h b|<δ →
      |F.scale x-clipScale (F.scale x)|<δ → ‖F.err x‖<δ → False := by
  let G (p : Parameters) := F.O+p.2.1 • (F.V p.1+p.2.2)
  have cg : Continuous G := by dsimp [G]; fun_prop
  let T := (fun k : ℝ => (F.h b,k,(0:Space))) '' Icc 0 1
  have ct : IsCompact T := isCompact_Icc.image (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have safe : T ⊆ G ⁻¹' Sᶜ := by
    rintro _ ⟨k,hk,rfl⟩ m
    apply Set.disjoint_left.mp miss m
    refine ⟨k,hk,?_⟩
    dsimp [G,h]; rw [F.point b ⟨F.lb.le,F.br.le⟩,F.origin]; dsimp [edge]; module
  obtain ⟨δ,dp,near⟩ := ct.exists_thickening_subset_open (comp.isClosed.isOpen_compl.preimage cg) safe
  refine ⟨δ,dp,?_⟩
  intro x hx nz ah sc err
  have close : (F.angle x,F.scale x,F.err x) ∈ thickening δ T := by
    apply mem_thickening_iff.mpr
    refine ⟨(F.h b,clipScale (F.scale x),0),⟨_,(projIcc 0 1 zero_le_one _).property,rfl⟩,?_⟩
    simpa only [Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_zero_right] using! And.intro ah (And.intro sc err)
  have recover : G (F.angle x,F.scale x,F.err x)=x := by
    dsimp only [G,Fan.err]
    rw [show F.V (F.angle x)+((F.scale x)⁻¹ • (x-F.O)-F.V (F.angle x))=(F.scale x)⁻¹ • (x-F.O) by abel,
      smul_smul,mul_inv_cancel₀ (show F.scale x≠0 from div_ne_zero nz (F.depth_pos _).ne'),one_smul]; abel
  exact near close (show G (F.angle x,F.scale x,F.err x)∈S from recover.symm ▸ hx)

theorem shrink_left (F : SourceFan K a b) {m : ℝ} (hm : m<b) : ∃ G : SourceFan K a b, m≤G.l := by
  let s := max m F.l
  have ls : F.l≤s := le_max_right ..
  have sb : s<b := max_lt hm F.lb
  have sr : s∈Icc F.l F.r := ⟨ls,(sb.trans F.br).le⟩
  refine ⟨{ F with
    l := s
    al := F.al.trans_le ls
    lb := sb
    ordered := F.ordered.mono (Icc_subset_Icc_left ls)
    point := fun x hx => F.point x ((Icc_subset_Icc_left ls) hx)
    angular := fun q hq => F.angular q ⟨?_,hq.2⟩},le_max_left ..⟩
  exact (F.ordered.monotoneOn (left_mem_Icc.mpr (F.lb.trans F.br).le) sr ls).trans hq.1

end Slide.SourceFan

namespace ResolvedSweep
variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)

noncomputable def family (s : ℝ) := multiShortcut K a s D.sites D.cut

noncomputable def withSegments (T : Set Space) (s : ℝ) := cutExterior K a s D.sites D.cut ∪ T

theorem marked_motion_fixing_segments (ha : a∈Ico 0 1) {b} (hb : b∈Icc L R)
    (F : Slide.SourceFan K a b) (T : Set Space) (comp : IsCompact T)
    (miss : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∀ᶠ s in 𝓝 b, Slide.SourceFan.MarkedReturnMotion T (K.curve '' D.retainedParams b)
      (K.curve '' D.retainedParams s) (K.curve a) (K.curve b) (K.curve s) := by
  classical
  let ends := insert a (D.sites.image (fun i => (D.cut i).2))
  have ne : ends.Nonempty := ⟨a,Finset.mem_insert_self ..⟩
  have below {x} (hx : x∈ends) : x<b := by
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact F.al.trans F.lb
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact (D.order i hi).2.2.2.trans_le hb.1
  obtain ⟨G,hG⟩ := F.shrink_left (below (ends.max'_mem ne))
  have upper (i) (hi : i∈D.sites) : (D.cut i).2 ≤ G.l :=
    (ends.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))).trans hG
  let U := D.retainedParams G.l
  let S := K.curve '' U ∪ T
  have pars {s} (hs : s∈Icc G.l G.r) : D.retainedParams s = U ∪ Icc G.l s := by
    ext x; constructor
    · rintro ⟨hx,h⟩; rcases le_total x G.l with k|k
      · exact Or.inl ⟨⟨hx.1,k⟩,h⟩
      · exact Or.inr ⟨k,hx.2⟩
    · rintro (⟨hx,h⟩|hx)
      · exact ⟨⟨hx.1,hx.2.trans hs.1⟩,h⟩
      · exact ⟨⟨G.al.le.trans hx.1,hx.2⟩,fun i hi inside => (not_lt_of_ge ((upper i hi).trans hx.1)) inside.2⟩
  have safe (x) (hx : x∈U) (w) (hw : w∈Ioo (0:ℝ) 1) (e : K.curve x=edge (K.curve a) (K.curve b) w) : False := by
    by_cases eq : x=a
    · subst x
      have h : w • (K.curve b-K.curve a)=0 := by
        calc
          _ = edge (K.curve a) (K.curve b) w-K.curve a := by dsimp [edge]; module
          _ = 0 := by rw [←e,sub_self]
      exact (sub_ne_zero.mpr (Cap.distinct_anchor K ha ⟨G.al.trans G.lb,G.br.trans G.ra⟩))
        ((smul_eq_zero.mp h).resolve_left hw.1.ne')
    obtain ⟨j,hj,k⟩ := D.retained b hb x ⟨lt_of_le_of_ne hx.1.1 (Ne.symm eq),hx.1.2.trans_lt G.lb⟩ w hw e
    exact hx.2 j hj k
  obtain ⟨d,dp,cd⟩ := Slide.remote_clearance_on G ha (D.compact_params G.l) (fun x hx => hx.1) safe
  obtain ⟨e,ep,ce⟩ := G.compact_clearance comp miss
  have motion := G.marked_motion_fixing_exterior S (lt_min dp ep) (by
    rintro x (⟨u,hu,rfl⟩|h) nz ang sc er
    · exact cd u hu nz (ang.trans_le (min_le_left ..)) (sc.trans_le (min_le_left ..)) (er.trans_le (min_le_left ..))
    · exact ce x h nz (ang.trans_le (min_le_right ..)) (sc.trans_le (min_le_right ..)) (er.trans_le (min_le_right ..)))
  filter_upwards [motion,isOpen_Ioo.mem_nhds (show b∈Ioo G.l G.r from ⟨G.lb,G.br⟩)] with s m hs
  obtain ⟨H,f,g,zero,fixed,eq,ret⟩ := m
  refine ⟨H,f,g,zero,fun t x hx => fixed t x (Or.inr hx),?_,ret⟩
  rw [pars ⟨G.lb.le,G.br.le⟩,pars (Ioo_subset_Icc_self hs)]
  simp only [image_union,eq,EqOn.image_eq_self (show EqOn (H 1) id (K.curve '' U)
    from fun x hx => fixed 1 x (Or.inl hx))]

theorem motion_fixing_segments (ha : a∈Ico 0 1) {b} (hb : b∈Icc L R)
    (F : Slide.SourceFan K a b) (T : Set Space) (comp : IsCompact T)
    (miss : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∀ᶠ s in 𝓝 b, Slide.SourceFan.RelativeMotion T (D.withSegments T b) (D.withSegments T s) := by
  filter_upwards [D.marked_motion_fixing_segments ha hb F T comp miss] with s m
  obtain ⟨H,f,g,zero,fixed,src,ret⟩ := m
  refine ⟨H,f,g,zero,fixed,?_⟩
  have rev (t k : ℝ) : edge (K.curve t) (K.curve a) k=edge (K.curve a) (K.curve t) (1-k) := by
    unfold edge; module
  have chord : H 1 '' returnEdge K a b=returnEdge K a s := by
    simp only [returnEdge,image_image]
    apply image_congr; intro k hk
    rw [rev b,rev s]; exact ret _ ⟨by linarith [hk.2],by linarith [hk.1]⟩
  change H 1 '' ((K.curve '' D.retainedParams b ∪ returnEdge K a b) ∪ T)=
    ((K.curve '' D.retainedParams s ∪ returnEdge K a s) ∪ T)
  simp only [image_union,src,chord,EqOn.image_eq_self (fixed 1)]

theorem motion_with_segments (ha : a∈Ico 0 1) {b} (hb : b∈Icc L R)
    (F : Slide.SourceFan K a b) (T : Set Space) (comp : IsCompact T)
    (miss : Disjoint T (edge (K.curve a) (K.curve b) '' Icc 0 1)) :
    ∀ᶠ s in 𝓝 b, AmbientIsotopic (D.withSegments T b) (D.withSegments T s) :=
  (D.motion_fixing_segments ha hb F T comp miss).mono (fun _ m => m.ambient)

theorem regular_motion (ha : a∈Ico 0 1) (Ra : R<a+1) {b} (hb : b∈Icc L R)
    (F : Slide.SourceFan K a b) (reg : b∉D.events) :
    ∀ᶠ s in 𝓝 b, AmbientIsotopic (D.family b) (D.family s) :=
  D.motion_with_segments ha hb F D.segments D.compact_segments (D.segment_clear ha Ra hb reg)

theorem local_model {b : ℝ} (event : b ∈ D.events) :
    ∃ (i : ℝ) (_ : i ∈ D.sites), b ∈ secantEvents K a (D.cut i).1 (D.cut i).2 L R ∧
      (∀ j ∈ D.sites, b ∈ secantEvents K a (D.cut j).1 (D.cut j).2 L R → j=i) ∧
      ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)),
        height b = 0 ∧ Continuous (fun v : ℝ × (ℝ × ℂ) => box v.1 v.2) ∧
        Continuous (fun v : ℝ × Space => (box v.1).symm v.2) ∧
        (∀ᶠ s in 𝓝 b, MapsTo (box s) Tangle.cylinder (D.room i) ∧
          ∀ z : Time, ∀ y : ℂ, ‖y‖≤1 →
          (box s (z.val,y) ∈ D.family s ↔ y=0 ∨ y=Tangle.crossingStrand (height s) z)) ∧
        (∀ᶠ s in 𝓝[≠] b, Tangle.Relative 0 (Tangle.crossingStrand (height s)) 0
          (Tangle.halfTurn (decide (b<s))) {0,1}) := by
  classical
  obtain ⟨i,hi,ev⟩ := mem_iUnion₂.mp event
  obtain ⟨hb,v,hv,w,hw,hit⟩ := ev
  have e : b∈secantEvents K a (D.cut i).1 (D.cut i).2 L R := ⟨hb,v,hv,w,hw,hit⟩
  have only (j) (hj : j∈D.sites) (h : b∈secantEvents K a (D.cut j).1 (D.cut j).2 L R) : j=i :=
    by_contra fun ne => Set.disjoint_left.mp (D.separateTimes hj hi ne) h e
  let S := K.curve '' Icc a (D.cut i).1 ∪ K.curve '' Icc (D.cut i).2 R
  have con : Continuous K.curve := (K.analytic.contDiff (n := 1)).continuous
  have closed : IsClosed S := ((isCompact_Icc.image con).union (isCompact_Icc.image con)).isClosed
  have boxRegion := (D.openRoom i).inter closed.isOpen_compl
  obtain ⟨box,h,z0,cf,ci,geom,model⟩ := Tangle.local_chord_box_at K hv hw hit (D.transverse i hi b e) boxRegion
    ⟨D.localEdge i hi ⟨v,Ioo_subset_Icc_self hv,rfl⟩,Set.disjoint_left.mp (D.clear i hi) ⟨v,hv,rfl⟩⟩
  refine ⟨i,hi,e,only,box,h,z0,cf,ci,?_,model⟩
  filter_upwards [geom,isOpen_Iio.mem_nhds (D.interiorTimes i hi e).2] with s H sR
  refine ⟨fun p hp => (H.1 hp).1,?_⟩
  intro z y hy
  let X := box s (z.val,y)
  have loc := H.1 (show (z.val,y)∈Tangle.cylinder from ⟨z.property,by simpa using! hy⟩)
  have off : X ∉ K.curve '' D.retainedParams s := by
    rintro ⟨x,hx,ex⟩
    apply loc.2
    rcases le_or_gt x (D.cut i).1 with lt|lt
    · exact Or.inl ⟨x,⟨hx.1.1,lt⟩,ex⟩
    · exact Or.inr ⟨x,⟨le_of_not_gt (fun h => hx.2 i hi ⟨lt,h⟩),hx.1.2.trans sR.le⟩,ex⟩
  have slots : X ∈ D.segments ↔ X ∈ cutEdge K (D.cut i) := by
    constructor
    · intro h; obtain ⟨j,hj,m⟩ := mem_iUnion₂.mp h
      by_cases eq : j=i
      · rwa [←eq]
      · exact (Set.disjoint_left.mp (D.apart hj hi eq) (D.localEdge j hj m) loc.1).elim
    · exact fun m => mem_iUnion₂.mpr ⟨i,hi,m⟩
  have flip (A B : Space) : edge A B '' Icc 0 1 ⊆ edge B A '' Icc 0 1 := by
    rintro _ ⟨t,ht,rfl⟩; exact ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,by dsimp [edge]; module⟩
  have reversed := Subset.antisymm (flip (K.curve s) (K.curve a)) (flip (K.curve a) (K.curve s))
  change ((X ∈ K.curve '' D.retainedParams s ∨ X ∈ edge (K.curve s) (K.curve a) '' Icc 0 1) ∨ X∈D.segments) ↔ _
  rw [reversed,slots]
  obtain ⟨c,d⟩ := H.2 z y hy
  change X ∈ cutEdge K (D.cut i) ↔ _ at c
  tauto

end ResolvedSweep
end Trefoil
