import TrexagonCompat
import Trefoil.MatchedCrossingExterior
import MarkedChordLoss

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology
noncomputable section
open private strand_in_disk from CrossingBands
open private segment_clear from Trefoil.CutMovie

private noncomputable def tails (f : ℝ → Space) (l r : ℝ) :=
  f '' Icc 0 l ∪ f '' Icc r 1

private noncomputable def exteriorPieces {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) (s : ℝ) : Set Space :=
  let fixed := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
  let ret := edge (K.curve E.a) (K.curve s)
  (K.curve '' E.D.retainedParams s ∪ spectatorEdges E.D C.i) ∪
    tails fixed (C.v+C.shift s-C.radius) (C.v+C.shift s+C.radius) ∪
    tails ret ((C.w-C.radius)/C.scale s) ((C.w+C.radius)/C.scale s)

private theorem inside_mark {v d g : ℝ} (hd : 0<d) (hg : 0<g) (u : ℝ) :
    u∈Ioo ((v-d)/g) ((v+d)/g) ↔
      ∃ z : Time, z.val∈Ioo (0:ℝ) 1 ∧ u=(v+d*(1-2*z.val))/g := by
  constructor
  · rintro ⟨l,h⟩
    have lo := (div_lt_iff₀ hg).mp l
    have hi := (lt_div_iff₀ hg).mp h
    let t := (v+d-u*g)/(2*d)
    have pos : 0<2*d := by linarith
    have a : 0<t := div_pos (by linarith) pos
    have b : t<1 := (div_lt_one pos).mpr (by linarith)
    refine ⟨⟨t,a.le,b.le⟩,⟨a,b⟩,(eq_div_iff hg.ne').mpr ?_⟩
    change u*g=v+d*(1-2*t)
    dsimp [t]; field_simp <;> ring
  · rintro ⟨z,⟨l,h⟩,rfl⟩
    constructor <;> apply (div_lt_div_iff_of_pos_right hg).mpr <;>
      nlinarith [mul_pos hd l, mul_pos hd (sub_pos.mpr h)]

private theorem tails_mem {f : ℝ → Space} (inj : Function.Injective f) {l r u : ℝ}
    (hu : u∈Icc (0:ℝ) 1) : f u∈tails f l r ↔ u∉Ioo l r := by
  constructor
  · rintro (⟨v,hv,eq⟩|⟨v,hv,eq⟩) hit
    · exact (not_lt_of_ge ((inj eq) ▸ hv.2)) hit.1
    · exact (not_lt_of_ge ((inj eq) ▸ hv.1)) hit.2
  · intro h
    rcases le_or_gt u l with le|lt
    · exact .inl ⟨u,⟨hu.1,le⟩,rfl⟩
    · exact .inr ⟨u,⟨le_of_not_gt (fun t => h ⟨lt,t⟩),hu.2⟩,rfl⟩

private theorem remove_middle {α : Type*} (M F G U V : Set α)
    (mf : Disjoint M U) (mg : Disjoint M V) (fg : Disjoint F V) (gf : Disjoint G U) :
    ((M ∪ F) ∪ G) \ (U ∪ V) = (M ∪ (F \ U)) ∪ (G \ V) := by
  ext x
  constructor
  · rintro ⟨((m|f)|g),out⟩
    · exact .inl (.inl m)
    · exact .inl (.inr ⟨f,fun h => out (.inl h)⟩)
    · exact .inr ⟨g,fun h => out (.inr h)⟩
  · rintro ((m|⟨f,u⟩)|⟨g,v⟩)
    · exact ⟨.inl (.inl m),fun h => h.elim (Set.disjoint_left.mp mf m) (Set.disjoint_left.mp mg m)⟩
    · exact ⟨.inl (.inr f),fun h => h.elim u (Set.disjoint_left.mp fg f)⟩
    · exact ⟨.inr g,fun h => h.elim (Set.disjoint_left.mp gf g) v⟩

set_option maxHeartbeats 1400000 in

private theorem exterior_eq_pieces {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b,
      C.box s '' cylinderExterior (C.box s) (E.D.family s)=exteriorPieces C s := by
  obtain ⟨aL,lp,pb,bq,qr,ra⟩ := E.times
  have pos : ∀ᶠ s in 𝓝 E.b, 0<C.scale s := C.scale.continuous.continuousAt.eventually_const_lt
    (by rw [C.atEvent.2.2]; norm_num)
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  have near := (C.cylinder_trace.and (C.marks.and (pos.and (small.and
    (isOpen_Ioo.mem_nhds (show E.b∈Ioo E.p E.q from ⟨pb,bq⟩))))))
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s data ne
  obtain ⟨trace,marks,gp,sk,win⟩ := data
  let D := C.box s
  let A := K.curve E.a
  let B := K.curve s
  let f := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
  let g := edge A B
  let v := C.v+C.shift s
  let lo := (C.w-C.radius)/C.scale s
  let hi := (C.w+C.radius)/C.scale s
  let M := K.curve '' E.D.retainedParams s ∪ spectatorEdges E.D C.i
  let S := E.D.family s
  have hs : s∈Icc E.L E.R := ⟨(lp.trans win.1).le,(win.2.trans qr).le⟩
  have as := aL.trans_le hs.1
  have short :=  hs.2.trans_lt ra
  have ba := Cap.distinct_anchor K E.anchor ⟨as,short⟩
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have fi : Function.Injective f := chord_parameter_injective (OneHole.Extraction.curve_distinct_short K (li.trans ir)
    (by linarith [hs.1,hs.2] : (E.D.cut C.i).2 < (E.D.cut C.i).1+1)).symm
  have gi : Function.Injective g := chord_parameter_injective ba.symm
  have segments : E.D.segments = spectatorEdges E.D C.i ∪ f '' Icc 0 1 := by
    ext x
    constructor
    · rintro h
      obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp h
      by_cases eq : j=C.i
      · subst j; exact .inr mem
      · exact .inl (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨eq,hj⟩,mem⟩)
    · rintro (h|h)
      · obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp h
        exact mem_iUnion₂.mpr ⟨j,Finset.mem_of_mem_erase hj,mem⟩
      · exact mem_iUnion₂.mpr ⟨C.i,C.site,h⟩
  have rev : returnEdge K E.a s=g '' Icc 0 1 := by
    change edge B A '' Icc 0 1=edge A B '' Icc 0 1
    exact (segment_eq_image ℝ B A).symm.trans ((segment_symm ℝ B A).trans (segment_eq_image ℝ A B))
  have family : S=(M ∪ f '' Icc 0 1) ∪ g '' Icc 0 1 := by
    change (K.curve '' E.D.retainedParams s ∪ returnEdge K E.a s) ∪ E.D.segments=_
    rw [segments,rev]; dsimp only [M]; ac_rfl
  have regular : s∉E.D.events := fun hit => ne ((E.isolated _ win).mp hit)
  have free := segment_clear E.D E.anchor ra hs regular
  rw [segments] at free
  have fMiss (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : f u∉M := by
    rintro (⟨t,ht,eq⟩|spect)
    · apply Set.disjoint_left.mp (E.D.clear C.i C.site) ⟨u,hu,rfl⟩
      change f u∈_
      rw [←eq]
      rcases le_or_gt t (E.D.cut C.i).1 with low|low
      · exact .inl ⟨t,⟨ht.1.1,low⟩,rfl⟩
      · exact .inr ⟨t,⟨le_of_not_gt (fun h => ht.2 C.i C.site ⟨low,h⟩),ht.1.2.trans hs.2⟩,rfl⟩
    · obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp spect
      obtain ⟨ji,jS⟩ := Finset.mem_erase.mp hj
      exact Set.disjoint_left.mp (E.D.apart jS C.site ji) (E.D.localEdge j jS mem)
        (E.D.localEdge C.i C.site ⟨u,Ioo_subset_Icc_self hu,rfl⟩)
  have gMiss (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) : g u∉M := by
    rintro (⟨t,ht,eq⟩|spect)
    · have mid : t∈Ioo E.a s := by
        refine ⟨lt_of_le_of_ne ht.1.1 ?_,lt_of_le_of_ne ht.1.2 ?_⟩
        · rintro rfl
          exact hu.1.ne (gi (show g 0=g u by simpa [g,A,edge] using! eq))
        · rintro rfl
          exact hu.2.ne (gi (show g u=g 1 by simpa [g,B,edge] using! eq.symm))
      obtain ⟨j,hj,bad⟩ := E.D.retained s hs t mid u hu eq
      exact ht.2 j hj bad
    · exact Set.disjoint_left.mp free (.inl spect) ⟨u,Ioo_subset_Icc_self hu,rfl⟩
  have apart := disjoint_union_left.mp free |>.2
  let unit := Icc (0:ℝ) 1
  let fixedMiddle := Ioo (v-C.radius) (v+C.radius)
  let returnMiddle := Ioo lo hi
  have fm (u : ℝ) : u∈fixedMiddle ↔ ∃ z : Time, z.val∈Ioo (0:ℝ) 1 ∧ u=C.fixedMark s z := by
    simpa [fixedMiddle,fixedMark,v] using! inside_mark (v:=v) C.positive one_pos u
  have gm (u : ℝ) : u∈returnMiddle ↔ ∃ z : Time, z.val∈Ioo (0:ℝ) 1 ∧ u=C.movingMark s z :=
    inside_mark C.positive gp u
  have fsub : fixedMiddle ⊆ Ioo (0:ℝ) 1 := by
    intro u hu; obtain ⟨z,_,rfl⟩ := (fm u).mp hu; exact (marks z).1
  have gsub : returnMiddle ⊆ Ioo (0:ℝ) 1 := by
    intro u hu; obtain ⟨z,_,rfl⟩ := (gm u).mp hu; exact (marks z).2.1
  have pieces : S ∩ (D '' openCrossingCylinder) = f '' fixedMiddle ∪ g '' returnMiddle := by
    ext x
    constructor
    · rintro ⟨inS,⟨⟨t,w⟩,⟨ht,hw⟩,rfl⟩⟩
      let z : Time := ⟨t,Ioo_subset_Icc_self ht⟩
      rcases (trace z w (mem_ball_zero_iff.mp hw).le).mp inS with eq|eq
      · subst w
        exact .inl ⟨_,(fm _).mpr ⟨z,ht,rfl⟩,(marks z).2.2.1.symm⟩
      · rw [eq]
        exact .inr ⟨_,(gm _).mpr ⟨z,ht,rfl⟩,(marks z).2.2.2.symm⟩
    · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
      · obtain ⟨z,hz,rfl⟩ := (fm u).mp hu
        exact ⟨family ▸ .inl (.inr ⟨_,Ioo_subset_Icc_self (marks z).1,rfl⟩),
          ⟨(z.val,(0:ℂ)),⟨hz,mem_ball_self one_pos⟩,(marks z).2.2.1⟩⟩
      · obtain ⟨z,hz,rfl⟩ := (gm u).mp hu
        exact ⟨family ▸ .inr ⟨_,Ioo_subset_Icc_self (marks z).2.1,rfl⟩,
          ⟨(z.val,crossingStrand (C.height s) z),⟨hz,mem_ball_zero_iff.mpr (strand_in_disk sk _)⟩,(marks z).2.2.2⟩⟩
  have ext : D '' cylinderExterior D S = S \ (S ∩ D '' openCrossingCylinder) := by
    ext x
    constructor
    · rintro ⟨p,⟨h,out⟩,rfl⟩; refine ⟨h,?_⟩
      rintro ⟨_,⟨q,hq,eq⟩⟩
      obtain rfl := D.injective eq
      rcases hq with ⟨⟨a,b⟩,w⟩
      exact out.elim (fun k => (not_lt_of_ge k) a) (fun k => k.elim
        (fun k => (not_lt_of_ge k) b) (fun k => (not_lt_of_ge k) (mem_ball_zero_iff.mp w)))
    · rintro ⟨h,out⟩
      refine ⟨D.symm x,⟨by simpa using! h,?_⟩,D.apply_symm_apply _⟩
      change (D.symm x).1≤0 ∨ 1≤(D.symm x).1 ∨ 1≤‖(D.symm x).2‖
      by_contra! inside
      exact out ⟨h,_,⟨⟨inside.1,inside.2.1⟩,mem_ball_zero_iff.mpr inside.2.2⟩,D.apply_symm_apply _⟩
  change D '' cylinderExterior D S = (M ∪ tails f _ _) ∪ tails g _ _
  rw [ext,pieces,family]
  have cut (f : ℝ → Space) (inf : Function.Injective f) (l r : ℝ)
      (hl : l∈Ioo (0:ℝ) 1) (hr : r∈Ioo (0:ℝ) 1) :
      f '' unit \ f '' Ioo l r=tails f l r := by
    ext x
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,miss⟩
      exact (tails_mem inf hu).mpr (fun m => miss ⟨u,m,rfl⟩)
    · rintro h
      have full : x∈f '' unit := by
        rcases h with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
        · exact ⟨_,⟨hu.1,hu.2.trans hl.2.le⟩,rfl⟩
        · exact ⟨_,⟨hr.1.le.trans hu.1,hu.2⟩,rfl⟩
      obtain ⟨u,hu,rfl⟩ := full
      exact ⟨⟨_,hu,rfl⟩,fun ⟨v,hv,eq⟩ => (tails_mem inf hu).mp h ((inf eq) ▸ hv)⟩
  have f0 := (marks (1:Time)).1
  have f1 := (marks (0:Time)).1
  have g0 := (marks (1:Time)).2.1
  have g1 := (marks (0:Time)).2.1
  norm_num only [show ((1:Time):ℝ)=1 from rfl,show ((0:Time):ℝ)=0 from rfl,mul_one,mul_zero,sub_zero,show (1:ℝ)-2 = -1 by norm_num,mul_neg_one,←sub_eq_add_neg] at f0 f1 g0 g1
  rw [←cut f fi _ _ f0 f1,←cut g gi _ _ g0 g1]
  have mf : Disjoint M (f '' fixedMiddle) := Set.disjoint_right.mpr (by
    rintro _ ⟨u,hu,rfl⟩; exact fMiss u (fsub hu))
  have mg : Disjoint M (g '' returnMiddle) := Set.disjoint_right.mpr (by
    rintro _ ⟨u,hu,rfl⟩; exact gMiss u (gsub hu))
  have fg := apart.mono_right (image_mono (gsub.trans Ioo_subset_Icc_self))
  have gf := apart.symm.mono_right (image_mono (fsub.trans Ioo_subset_Icc_self))
  change ((M ∪ f '' unit) ∪ g '' unit) \ (f '' fixedMiddle ∪ g '' returnMiddle) =
    (M ∪ (f '' unit \ f '' fixedMiddle)) ∪ (g '' unit \ g '' returnMiddle)
  exact remove_middle _ _ _ _ _ mf mg fg gf

theorem exterior_motion_on_regular_samples {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, ∀ᶠ t in 𝓝[≠] E.b,
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' (C.box s '' cylinderExterior (C.box s) (E.D.family s)) =
          C.box t '' cylinderExterior (C.box t) (E.D.family t) := by
  filter_upwards [exterior_eq_pieces C,C.common_exterior.filter_mono nhdsWithin_le_nhds] with s ps near
  filter_upwards [exterior_eq_pieces C,near.filter_mono nhdsWithin_le_nhds] with t pt motion
  obtain ⟨H,cf,ci,z,fixed,src,f,g⟩ := motion
  refine ⟨H,cf,ci,z,?_⟩
  rw [ps,pt]
  simp only [exteriorPieces,tails,image_union,src,EqOn.image_eq_self (fixed 1),
    f.2.2.1,f.2.2.2,g.2.2.1,g.2.2.2]

end
end Trefoil.Tangle.MarkedCrossingChart
