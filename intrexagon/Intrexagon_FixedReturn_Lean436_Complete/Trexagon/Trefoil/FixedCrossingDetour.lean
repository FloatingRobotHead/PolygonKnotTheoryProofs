import TrexagonCompat
import Trefoil.PhysicalExteriorTransport
import Trefoil.RelativeCrossingClosure

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology
noncomputable section
open private inside_mark tails exteriorPieces exterior_eq_pieces from Trefoil.PhysicalExteriorTransport
open private strand_in_disk from CrossingBands

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K}

private noncomputable def depth (C : MarkedCrossingChart E) (u : ℝ) : ℝ :=
  max 0 (1/8-|u-C.v|/(2*C.radius))

private theorem depth_cont (C : MarkedCrossingChart E) : Continuous C.depth := by
  change Continuous (fun u : ℝ => max 0 (1/8-|u-C.v|/(2*C.radius)))
  fun_prop

private theorem depth_size (C : MarkedCrossingChart E) (u : ℝ) : C.depth u∈Icc (0:ℝ) (1/8) := by
  refine ⟨le_max_left ..,max_le (by norm_num) (sub_le_self _ ?_)⟩
  exact div_nonneg (abs_nonneg _) (by linarith [C.positive])

private theorem depth_center (C : MarkedCrossingChart E) : C.depth C.v=1/8 := by
  norm_num [depth]

private theorem depth_zero (C : MarkedCrossingChart E) {u : ℝ}
    (out : C.radius/2≤|u-C.v|) : C.depth u=0 := by
  apply max_eq_left
  have bound : 1/8≤|u-C.v|/(2*C.radius) := (le_div_iff₀ (by linarith [C.positive])).mpr (by linarith [C.positive])
  linarith

private noncomputable def offset (C : MarkedCrossingChart E) (hand : Bool) (u : ℝ) :=
  if hand then -C.depth u else C.depth u

private theorem offset_cont (C : MarkedCrossingChart E) (hand : Bool) : Continuous (C.offset hand) := by
  cases hand
  · exact C.depth_cont
  · exact C.depth_cont.neg

private noncomputable def bentStrand (C : MarkedCrossingChart E) (hand : Bool) (s : ℝ) : C(Time,ℂ) :=
  ⟨fun z => ⟨0,C.offset hand (C.fixedMark s z)⟩,by
    apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : Time => (0,C.offset hand (C.fixedMark s z)))
    have mark : Continuous (C.fixedMark s) := by
      change Continuous (fun z : Time => C.v+C.shift s+C.radius*(1-2*z.val)); fun_prop
    exact continuous_const.prodMk ((C.offset_cont hand).comp mark)⟩

private theorem bent_size (C : MarkedCrossingChart E) (hand : Bool) (s : ℝ) (z : Time) :
    ‖C.bentStrand hand s z‖≤1/8 := by
  have eq : C.bentStrand hand s z = (C.offset hand (C.fixedMark s z):ℝ) * Complex.I := by
    apply Complex.ext <;> simp [bentStrand,Complex.mul_re,Complex.mul_im]
  rw [eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  cases hand <;> simpa [offset,abs_of_nonneg (C.depth_size _).1] using! (C.depth_size (C.fixedMark s z)).2

private theorem detour_model (C : MarkedCrossingChart E) (hand : Bool) :
    ∀ᶠ s in 𝓝 E.b, Relative (C.bentStrand hand s) (crossingStrand (C.height s)) 0 (halfTurn hand) {0,1} := by
  have cs : Continuous (fun s => C.height s+C.depth (C.v+C.shift s)) :=
    C.height.continuous.add (C.depth_cont.comp (continuous_const.add C.shift.continuous))
  have «over» := (cs.continuousAt (x:=E.b)).eventually_const_lt
    (show 0<C.height E.b+C.depth (C.v+C.shift E.b) by rw [C.atEvent.1,C.atEvent.2.1,add_zero,C.depth_center]; norm_num)
  have cn : Continuous (fun s => C.height s-C.depth (C.v+C.shift s)) :=
    C.height.continuous.sub (C.depth_cont.comp (continuous_const.add C.shift.continuous))
  have under := (cn.continuousAt (x:=E.b)).eventually_lt_const
    (show C.height E.b-C.depth (C.v+C.shift E.b)<0 by rw [C.atEvent.1,C.atEvent.2.1,add_zero,C.depth_center]; norm_num)
  have drift := (C.shift.continuous.abs.continuousAt (x:=E.b)).eventually_lt_const
    (show |C.shift E.b|<C.radius/2 by rw [C.atEvent.2.1,abs_zero]; linarith [C.positive])
  have small := (C.height.continuous.abs.continuousAt (x:=E.b)).eventually_lt_const
    (show |C.height E.b|<1/4 by rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [«over»,under,drift,small] with s sign neg sh size
  have sh' := abs_lt.mp sh
  have left : C.depth (C.fixedMark s 0)=0 := by
    apply C.depth_zero
    change C.radius/2 ≤ |C.v+C.shift s+C.radius*(1-2*(0:ℝ))-C.v|
    rw [le_abs]; left; linarith [sh'.1]
  have right : C.depth (C.fixedMark s 1)=0 := by
    apply C.depth_zero
    change C.radius/2 ≤ |C.v+C.shift s+C.radius*(1-2*(1:ℝ))-C.v|
    rw [le_abs]; right; linarith [sh'.2]
  apply identify_ordinary_crossing
  · intro z; exact ⟨(C.bent_size hand s z).trans_lt (by norm_num),strand_in_disk size z⟩
  · constructor <;> apply Complex.ext <;> norm_num [bentStrand,offset,left,crossingStrand,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  · constructor <;> apply Complex.ext <;> norm_num [bentStrand,offset,right,crossingStrand,Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
  · intro z hz; change 0<(1-2*z.val)/2-0; linarith
  · intro z hz; change (1-2*z.val)/2-0<0; linarith
  · intro z hz
    cases hand
    · change C.height s*(1-(1-2*z.val)^2)-C.depth (C.v+C.shift s+C.radius*(1-2*z.val))<0
      rw [hz]; norm_num; linarith
    · change 0<C.height s*(1-(1-2*z.val)^2)-(-C.depth (C.v+C.shift s+C.radius*(1-2*z.val)))
      rw [hz]; norm_num; linarith

private noncomputable def detour (C : MarkedCrossingChart E) (hand : Bool) (n : Space) (u : ℝ) :=
  edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2) u + C.offset hand u • n

private noncomputable def fixedSegments (C : MarkedCrossingChart E) (hand : Bool) (n : Space) :=
  spectatorEdges E.D C.i ∪ C.detour hand n '' Icc 0 1

private theorem compact_fixedSegments (C : MarkedCrossingChart E) (hand : Bool) (n : Space) : IsCompact (C.fixedSegments hand n) := by
  apply IsCompact.union
  · exact (E.D.sites.erase C.i).finite_toSet.isCompact_biUnion
      (fun j _ => isCompact_Icc.image (by unfold edge; fun_prop))
  · apply isCompact_Icc.image
    exact (show Continuous (edge _ _) by unfold edge; fun_prop).add ((C.offset_cont hand).smul continuous_const)

private theorem embed_bent (C : MarkedCrossingChart E) (hand : Bool) {n : Space}
    (normal : ∀ (s z y : ℝ), C.box s (z,⟨0,y⟩)=C.box s (z,0)+y • n) :
    ∀ᶠ s in 𝓝 E.b, ∀ z : Time,
      C.box s (z.val,C.bentStrand hand s z)=C.detour hand n (C.fixedMark s z) := by
  filter_upwards [C.marks] with s marks
  intro z
  exact (normal s z.val _).trans (congrArg (fun x => x+C.offset hand (C.fixedMark s z) • n) (marks z).2.2.1)

private theorem detour_misses_return (C : MarkedCrossingChart E) (hand : Bool) {n : Space}
    (normal : ∀ (s z y : ℝ), C.box s (z,⟨0,y⟩)=C.box s (z,0)+y • n) :
    Disjoint (C.fixedSegments hand n) (edge (K.curve E.a) (K.curve E.b) '' Icc 0 1) := by
  let f := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
  let g := edge (K.curve E.a) (K.curve E.b)
  have fp : C.v∈Ioo (0:ℝ) 1 := by
    have h := (C.marks.self_of_nhds (⟨1/2,by constructor <;> norm_num⟩:Time)).1
    simpa [C.atEvent.2.1] using! h
  have gp : C.w∈Ioo (0:ℝ) 1 := by
    have h := (C.marks.self_of_nhds (⟨1/2,by constructor <;> norm_num⟩:Time)).2.1
    simpa [C.atEvent.2.2] using! h
  obtain ⟨X,uniq,_⟩ := E.crossing
  have atX : f C.v=X := mem_singleton_iff.mp (uniq ▸ (show f C.v∈E.D.segments ∩ g '' Icc 0 1 from
    ⟨mem_iUnion₂.mpr ⟨C.i,C.site,_,Ioo_subset_Icc_self fp,rfl⟩,_,Ioo_subset_Icc_self gp,C.crossing.symm⟩))
  have only {x} (cut : x∈E.D.segments) (ret : x∈g '' Icc 0 1) : x=f C.v :=
    (mem_singleton_iff.mp (uniq ▸ (show x∈E.D.segments ∩ g '' Icc 0 1 from ⟨cut,ret⟩))).trans atX.symm
  apply Set.disjoint_left.mpr
  rintro x (spect|⟨u,hu,rfl⟩) ret
  · obtain ⟨j,hj,mem⟩ := mem_iUnion₂.mp spect
    obtain ⟨ji,jS⟩ := Finset.mem_erase.mp hj
    have eq := only (mem_iUnion₂.mpr ⟨j,jS,mem⟩) ret
    exact Set.disjoint_left.mp (E.D.apart jS C.site ji) (E.D.localEdge j jS mem)
      (eq ▸ E.D.localEdge C.i C.site ⟨_,Ioo_subset_Icc_self fp,rfl⟩)
  · by_cases no : C.depth u=0
    · have plain : C.detour hand n u=f u := by simp [detour,offset,no,f]
      rw [plain] at ret
      have eq := only (mem_iUnion₂.mpr ⟨C.i,C.site,u,hu,rfl⟩) ret
      have o := E.D.order C.i C.site
      have ne := OneHole.Extraction.curve_distinct_short K (o.2.1.trans o.2.2.1)
        (show (E.D.cut C.i).2<(E.D.cut C.i).1+1 by linarith [o.1,o.2.2.2,E.times.2.1,E.times.2.2.1,
          E.times.2.2.2.1,E.times.2.2.2.2.1,E.times.2.2.2.2.2])
      obtain rfl : u=C.v := chord_parameter_injective ne.symm eq
      rw [C.depth_center] at no; norm_num at no
    · have narrow := lt_of_not_ge (fun h => no (C.depth_zero h))
      have middle : u∈Ioo ((C.v-C.radius)/1) ((C.v+C.radius)/1) := by
        obtain ⟨a,b⟩ := abs_lt.mp narrow
        simp only [div_one]; constructor <;> linarith [C.positive]
      obtain ⟨z,_,uz⟩ := (inside_mark C.positive one_pos u).mp middle
      have mark : u=C.fixedMark E.b z := by simpa [fixedMark,C.atEvent.2.1] using! uz
      have knot : C.detour hand n u∈E.D.family E.b := by
        obtain ⟨v,hv,eq⟩ := ret
        exact .inl (.inr ⟨1-v,⟨by linarith [hv.2],by linarith [hv.1]⟩,(show
          edge (K.curve E.b) (K.curve E.a) (1-v)=g v by dsimp [g,edge]; module).trans eq⟩)
      rw [mark,←(C.embed_bent hand normal).self_of_nhds z] at knot
      have hits := (C.cylinder_trace.self_of_nhds z _ ((C.bent_size hand E.b z).trans (by norm_num))).mp knot
      have down : (C.bentStrand hand E.b z).im=C.offset hand u := by rw [mark]; rfl
      rcases hits with eq|eq <;> have h := congrArg Complex.im eq <;>
        rw [down] at h <;> cases hand <;> simp [offset,crossingStrand,C.atEvent.1] at h <;> contradiction

private theorem tails_and_graph (f h : ℝ → Space) (leg : Time → Space) (v r g : ℝ)
    (rp : 0<r) (gp : 0<g)
    (same : ∀ u, u≤(v-r)/g ∨ (v+r)/g≤u → f u=h u)
    (marked : ∀ z : Time, let u := (v+r*(1-2*z.val))/g
      u∈Ioo (0:ℝ) 1 ∧ leg z=h u) :
    tails f ((v-r)/g) ((v+r)/g) ∪ range leg=h '' Icc 0 1 := by
  have bounds := And.intro (marked 1).1 (marked 0).1
  change (v+r*(1-2*(1:ℝ)))/g∈Ioo (0:ℝ) 1 ∧ (v+r*(1-2*(0:ℝ)))/g∈Ioo (0:ℝ) 1 at bounds
  rw [show v+r*(1-2*(1:ℝ))=v-r by ring,show v+r*(1-2*(0:ℝ))=v+r by ring] at bounds
  ext x
  constructor
  · rintro ((⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)|⟨z,rfl⟩)
    · exact ⟨u,⟨hu.1,hu.2.trans bounds.1.2.le⟩,(same _ (.inl hu.2)).symm⟩
    · exact ⟨u,⟨bounds.2.1.le.trans hu.1,hu.2⟩,(same _ (.inr hu.1)).symm⟩
    · exact ⟨_,Ioo_subset_Icc_self (marked z).1,(marked z).2.symm⟩
  · rintro ⟨u,hu,rfl⟩
    rcases le_or_gt u ((v-r)/g) with low|low
    · exact .inl (.inl ⟨u,⟨hu.1,low⟩,same _ (.inl low)⟩)
    rcases le_or_gt ((v+r)/g) u with high|high
    · exact .inl (.inr ⟨u,⟨high,hu.2⟩,same _ (.inr high)⟩)
    obtain ⟨z,_,eq⟩ := (inside_mark rp gp u).mp ⟨low,high⟩
    exact .inr ⟨z,(marked z).2.trans (congrArg h eq.symm)⟩

private theorem detour_closure (C : MarkedCrossingChart E) (hand : Bool) {n : Space}
    (normal : ∀ (s z y : ℝ), C.box s (z,⟨0,y⟩)=C.box s (z,0)+y • n) :
    ∀ᶠ s in 𝓝[≠] E.b, graphClosure (C.box s) (cylinderExterior (C.box s) (E.D.family s))
      (C.bentStrand hand s) (crossingStrand (C.height s))=E.D.withSegments (C.fixedSegments hand n) s := by
  have drift : ∀ᶠ s in 𝓝 E.b, |C.shift s|<C.radius/2 := C.shift.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.shift E.b|<C.radius/2; rw [C.atEvent.2.1,abs_zero]; linarith [C.positive])
  have pos : ∀ᶠ s in 𝓝 E.b, 0<C.scale s := C.scale.continuous.continuousAt.eventually_const_lt
    (by change 0<C.scale E.b; rw [C.atEvent.2.2]; norm_num)
  filter_upwards [exterior_eq_pieces C,((C.embed_bent hand normal).and (C.marks.and (drift.and pos))).filter_mono nhdsWithin_le_nhds] with s pieces data
  obtain ⟨bent,marks,sh,gp⟩ := data
  let fixed := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
  let ret := edge (K.curve E.a) (K.curve s)
  let l := C.v+C.shift s-C.radius
  let r := C.v+C.shift s+C.radius
  let L := (C.w-C.radius)/C.scale s
  let R := (C.w+C.radius)/C.scale s
  have stay (u) (out : u≤l ∨ r≤u) : fixed u=C.detour hand n u := by
    have small := abs_lt.mp sh
    have away : C.radius/2≤|u-C.v| := by
      rw [le_abs]
      rcases out with h|h
      · right; dsimp [l] at h; linarith [small.2]
      · left; dsimp [r] at h; linarith [small.1]
    simp [fixed,detour,offset,C.depth_zero away]
  have sec : tails fixed l r ∪ range (fun z : Time => C.box s (z.val,C.bentStrand hand s z)) =
      C.detour hand n '' Icc 0 1 := by
    simpa only [div_one] using! tails_and_graph fixed (C.detour hand n) _ (C.v+C.shift s) C.radius 1 C.positive one_pos
      (fun u h => stay u (by simpa only [div_one] using! h)) (fun z => by simpa only [div_one] using! And.intro (marks z).1 (bent z))
  have back := tails_and_graph ret ret (fun z : Time => C.box s (z.val,crossingStrand (C.height s) z))
    C.w C.radius (C.scale s) C.positive gp (fun _ _ => rfl) (fun z => ⟨(marks z).2.1,(marks z).2.2.2⟩)
  have rev : returnEdge K E.a s=ret '' Icc 0 1 :=
    (segment_eq_image ℝ (K.curve s) (K.curve E.a)).symm.trans
      ((segment_symm ..).trans (segment_eq_image ..))
  rw [graphClosure,pieces]
  let U := K.curve '' E.D.retainedParams s
  let V := spectatorEdges E.D C.i
  change (((((U ∪ V) ∪ tails fixed l r) ∪ tails ret L R) ∪ _) ∪ _) = (U ∪ returnEdge K E.a s) ∪ (V ∪ _)
  rw [rev,←sec,←back]
  dsimp only [L,R]
  ac_rfl

theorem resolution_on_original_exterior (C : MarkedCrossingChart E) (hand : Bool) (fan : Slide.SourceFan K E.a E.b) :
    ∃ U ∈ 𝓝[≠] E.b, ∀ s∈U, ∀ t∈U, ∀ j : ℝ,
      Relative 0 (crossingStrand j) 0 (halfTurn hand) {0,1} →
      Relative 0 (crossingStrand (C.height t)) 0 (halfTurn hand) {0,1} →
      AmbientIsotopic (railClosure (C.box s) (cylinderExterior (C.box s) (E.D.family s)) j)
        (E.D.family t) := by
  obtain ⟨n,normal⟩ := C.normalAxis
  have hb : E.b∈Icc E.L E.R := ⟨(E.times.2.1.trans E.times.2.2.1).le,
    (E.times.2.2.2.1.trans E.times.2.2.2.2.1).le⟩
  have motions := E.D.motion_with_segments E.anchor hb fan _ (C.compact_fixedSegments hand n) (C.detour_misses_return hand normal)
  have near := (C.detour_closure hand normal).and (((C.detour_model hand).and motions).filter_mono nhdsWithin_le_nhds)
  refine ⟨_,near.and (C.original_exterior_near.filter_mono nhdsWithin_le_nhds),?_⟩
  rintro s ⟨sData,_⟩ t ⟨tData,orig⟩ j pos atTime
  have localMove (u k : ℝ) (p : Relative 0 (crossingStrand k) 0 (halfTurn hand) {0,1})
      (d : Relative (C.bentStrand hand u) (crossingStrand (C.height u)) 0 (halfTurn hand) {0,1}) :
      AmbientIsotopic (railClosure (C.box u) (cylinderExterior (C.box u) (E.D.family u)) k)
        (graphClosure (C.box u) (cylinderExterior (C.box u) (E.D.family u))
          (C.bentStrand hand u) (crossingStrand (C.height u))) := by
    rw [railClosure_eq_graphClosure]
    exact (p.ambient_graph_closure _ _ (fun _ (h : _ ∈ cylinderExterior (C.box u) (E.D.family u)) => h.2)).trans
      (d.ambient_graph_closure _ _ (fun _ (h : _ ∈ cylinderExterior (C.box u) (E.D.family u)) => h.2)).symm
  have first := localMove s j pos sData.2.1
  have last := localMove t _ atTime tData.2.1
  rw [sData.1] at first
  rw [tData.1,orig.2.1] at last
  exact ((first.trans sData.2.2.symm).trans tData.2.2).trans last.symm

end
end Trefoil.Tangle.MarkedCrossingChart
