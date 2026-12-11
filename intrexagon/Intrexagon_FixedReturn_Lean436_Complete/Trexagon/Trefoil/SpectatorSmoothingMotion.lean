import TrexagonCompat
import Trefoil.SingleSiteChartTrace
import Trefoil.ArcReplacement

namespace Trefoil.Tangle.MarkedCrossingChart
open Set Filter Metric
open scoped Topology
noncomputable section

variable {K : AnalyticKnot} {E : OneHole.CrossingWindow K}

noncomputable def outsideCut (C : MarkedCrossingChart E) (s : ℝ) (e : Bool) :=
  if e then Icc (E.D.cut C.i).2 s else Icc E.a (E.D.cut C.i).1

noncomputable def connector (C : MarkedCrossingChart E) (s : ℝ) (e : Bool) : Set Space :=
  let fixed := edge (K.curve (E.D.cut C.i).1) (K.curve (E.D.cut C.i).2)
  let returning := edge (K.curve E.a) (K.curve s)
  let f := C.fixedMark s (face e)
  let g := C.returnFoot s e
  (fixed '' (if e then Icc f 1 else Icc 0 f) ∪ returning '' (if e then Icc g 1 else Icc 0 g)) ∪
       edge (fixed f) (returning g) '' Icc 0 1

private theorem disjoint_motion {ι : Type*} (F : Finset ι) (W : ι → Set Space)
    (apart : (F : Set ι).PairwiseDisjoint W) (h : ι → Time → Space ≃ₜ Space)
    (cf : ∀ i ∈ F, Continuous (fun p : Time × Space => h i p.1 p.2))
    (ci : ∀ i ∈ F, Continuous (fun p : Time × Space => (h i p.1).symm p.2))
    (start : ∀ i ∈ F, ∀ x, h i 0 x=x) (locality : ∀ i ∈ F, ∀ t x, x∉W i → h i t x=x) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, (∀ i ∈ F, h i t x=x) → H t x=x) ∧
      ∀ i ∈ F, ∀ t x, x∈W i → H t x=h i t x := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => Homeomorph.refl _,continuous_snd,continuous_snd,fun _ => rfl,fun _ _ _ => rfl,by simp⟩
  | @insert i J fresh ih =>
    have hi := Finset.mem_insert_self i J
    have sub : J ⊆ insert i J := Finset.subset_insert ..
    obtain ⟨G,cg,ig,g0,all,one⟩ := ih (apart.subset sub) (fun j m => cf j (sub m))
      (fun j m => ci j (sub m)) (fun j m => start j (sub m)) (fun j m => locality j (sub m))
    let H (t : Time) := (G t).trans (h i t)
    refine ⟨H,(cf i hi).comp (continuous_fst.prodMk cg),ig.comp (continuous_fst.prodMk (ci i hi)),?_,?_,?_⟩
    · intro x; change h i 0 (G 0 x)=x; rw [g0,start i hi]
    · intro t x fixes; change h i t (G t x)=x
      rw [all t x (fun j m => fixes j (sub m)),fixes i hi]
    · intro j m t x inside
      change h i t (G t x)=h j t x
      rcases Finset.mem_insert.mp m with rfl|old
      · rw [all t x (fun k hk => locality k (sub hk) t x (Set.disjoint_left.mp
            (apart hi (sub hk) (fun eq => fresh (eq ▸ hk))) inside))]
      · rw [one j old t x inside]
        apply locality i hi
        have still : h j t x ∈ W j := by
          by_contra out
          have same : h j t x=x := (h j t).injective (locality j (sub old) t _ out)
          exact out (same.symm ▸ inside)
        exact Set.disjoint_left.mp (apart (sub old) hi (fun eq => fresh (eq ▸ old))) still

structure SpectatorWindows (C : MarkedCrossingChart E) (s : ℝ) (protectedSet : Set Space) where
  height : ℝ → Space →L[ℝ] ℝ
  radius : ℝ → ℝ
  positive : ∀ j ∈ E.D.sites.erase C.i, 0<radius j
  monotone : ∀ j ∈ E.D.sites.erase C.i, StrictMonoOn ((height j) ∘ K.curve) (Icc (E.D.cut j).1 (E.D.cut j).2)
  size : ∀ j ∈ E.D.sites.erase C.i, cutArc K (E.D.cut j) ⊆ closedBall (K.curve j) (radius j/4)
  separate : ((E.D.sites.erase C.i : Finset ℝ) : Set ℝ).PairwiseDisjoint (fun j => ball (K.curve j) (2*radius j))
  obstacle : Set Space
  obstacleClosed : IsClosed obstacle
  missesTrack : ∀ j ∈ E.D.sites.erase C.i,
    Disjoint (Cap.graphChordTrack K.curve (height j) (E.D.cut j).1 (E.D.cut j).2) obstacle
  clearance : ∀ j ∈ E.D.sites.erase C.i, ∀ x ∈ protectedSet ∪ K.curve '' E.D.retainedParams s,
    x∈obstacle ∨ 2*radius j ≤ dist x (K.curve j) ∨ height j x ≤ height j (K.curve (E.D.cut j).1) ∨
    height j (K.curve (E.D.cut j).2) ≤ height j x

private theorem before_cut {j k : ℝ} (hj : j∈E.D.sites) (hk : k∈E.D.sites) (lt : j<k) :
    (E.D.cut j).2 < (E.D.cut k).1 := by
  have dis := E.D.apart hj hk lt.ne
  obtain ⟨_,jl,jr,_⟩ := E.D.order j hj
  obtain ⟨_,kl,kr,_⟩ := E.D.order k hk
  by_contra! overlap
  let u := max (E.D.cut j).1 (E.D.cut k).1
  exact Set.disjoint_left.mp dis (E.D.localArc j hj ⟨u,⟨le_max_left ..,max_le (jl.trans jr).le overlap⟩,rfl⟩)
    (E.D.localArc k hk ⟨u,⟨le_max_right ..,max_le (jl.trans (lt.trans kr)).le (kl.trans kr).le⟩,rfl⟩)

private theorem arc_to_edited_cut {j : ℝ} (hj : j∈E.D.sites) :
    E.D.editedSource '' Icc (E.D.cut j).1 (E.D.cut j).2=cutEdge K (E.D.cut j) := by
  let l := (E.D.cut j).1
  let r := (E.D.cut j).2
  have lr : l<r := (E.D.order j hj).2.1.trans (E.D.order j hj).2.2.1
  ext x; constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(u-l)/(r-l),⟨div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr lr.le),
      (div_le_one (sub_pos.mpr lr)).mpr (sub_le_sub_right hu.2 _)⟩,(E.D.editedSource_cut hj hu).symm⟩
  · rintro ⟨v,hv,rfl⟩
    let u := l+v*(r-l)
    have hu : u∈Icc l r := ⟨le_add_of_nonneg_right (mul_nonneg hv.1 (sub_nonneg.mpr lr.le)), by
      dsimp [u]; linarith [mul_le_of_le_one_left (sub_nonneg.mpr lr.le) hv.2]⟩
    refine ⟨u,hu,(E.D.editedSource_cut hj hu).trans ?_⟩
    apply congrArg (edge _ _)
    change (l+v*(r-l)-l)/(r-l)=v
    field_simp [sub_ne_zero.mpr lr.ne'] <;> ring

theorem SpectatorWindows.motion {C : MarkedCrossingChart E} {s : ℝ} {B : Set Space}
    (W : SpectatorWindows C s B) (hs : E.L ≤ s) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈B → H t x=x) ∧
      (∀ j ∈ E.D.sites.erase C.i, ∀ u ∈ Icc (E.D.cut j).1 (E.D.cut j).2,
        H 1 (K.curve u)=edge (K.curve (E.D.cut j).1) (K.curve (E.D.cut j).2)
          ((W.height j (K.curve u)-W.height j (K.curve (E.D.cut j).1)) /
           (W.height j (K.curve (E.D.cut j).2)-W.height j (K.curve (E.D.cut j).1)) )) ∧
      ∀ e, H 1 '' (K.curve '' C.outsideCut s e)=E.D.editedSource '' C.outsideCut s e := by
  classical
  let J := E.D.sites.erase C.i
  let V (j : ℝ) := ball (K.curve j) (2*W.radius j)
  have localMotion (j : ℝ) (m : j∈J) := Cap.replace_graph_marked_off_track K.curve (K.analytic.contDiff (n:=1)).continuous
    ((E.D.order j (Finset.mem_erase.mp m).2).2.1.trans (E.D.order j (Finset.mem_erase.mp m).2).2.2.1)
    (W.height j) (W.monotone j m) (K.curve j) (W.radius j) (W.positive j m)
    (fun u hu => W.size j m ⟨u,hu,rfl⟩) W.obstacleClosed (W.missesTrack j m)
  choose h fwd inv start fix image act using localMotion
  let h' (j : ℝ) (t : Time) := if m : j∈J then h j m t else Homeomorph.refl Space
  have eq (j) (m : j∈J) : h' j=h j m := funext (fun _ => dif_pos m)
  obtain ⟨H,cf,ci,z,all,one⟩ := disjoint_motion J V W.separate h'
    (fun j m => eq j m ▸ fwd j m) (fun j m => eq j m ▸ inv j m)
    (fun j m => eq j m ▸ start j m) (fun j m t x out => by
      rw [eq j m]; exact fix j m t x (.inl (.inl (le_of_not_gt out))))
  have keep (t : Time) (x) (hx : x∈B ∪ K.curve '' E.D.retainedParams s) : H t x=x :=
    all t x (fun j m => eq j m ▸ fix j m t x (W.clearance j m x hx).symm)
  have localEq j (m : j∈J) (x) (hx : x∈cutArc K (E.D.cut j)) :
      H 1 x=h j m 1 x := by
    rw [←eq j m]
    apply one j m 1 x
    change dist x (K.curve j)<2*W.radius j
    exact (W.size j m hx).trans_lt (by linarith [W.positive j m])
  have sends (j) (m : j∈J) : H 1 '' cutArc K (E.D.cut j)=E.D.editedSource '' Icc (E.D.cut j).1 (E.D.cut j).2 :=
    (image_congr (localEq j m)).trans ((image j m).trans (arc_to_edited_cut (Finset.mem_erase.mp m).2).symm)
  refine ⟨H,cf,ci,z,fun t x hx => keep t x (.inl hx),fun j m u hu =>
    (localEq j m _ ⟨u,hu,rfl⟩).trans (act j m u hu),?_⟩
  intro e
  let I := C.outsideCut s e
  obtain ⟨al,li,ir,rL⟩ := E.D.order C.i C.site
  have within : I ⊆ Icc E.a s := by
    cases e
    · exact fun _ h => ⟨h.1,h.2.trans (li.trans (ir.trans rL)).le |>.trans hs⟩
    · exact fun _ h => ⟨(al.trans (li.trans ir)).le.trans h.1,h.2⟩
  have block (u) (hu : u∈I) (j) (hj : j ∈ E.D.sites) (inside : u∈Ioo (E.D.cut j).1 (E.D.cut j).2) :
      j∈J ∧ Icc (E.D.cut j).1 (E.D.cut j).2 ⊆ I := by
    have ne : j≠C.i := by
      rintro rfl
      cases e
      · exact not_lt_of_ge hu.2 inside.1
      · exact not_lt_of_ge hu.1 inside.2
    refine ⟨Finset.mem_erase.mpr ⟨ne,hj⟩,?_⟩
    obtain ⟨aj,jl,jr,jL⟩ := E.D.order j hj
    rcases lt_or_gt_of_ne ne with lt|gt
    · have left := before_cut hj C.site lt
      cases e
      · exact fun _ h => ⟨aj.le.trans h.1,h.2.trans left.le⟩
      · exact False.elim (not_lt_of_ge hu.1 (inside.2.trans (left.trans (li.trans ir))))
    · have right := before_cut C.site hj gt
      cases e
      · exact False.elim (not_lt_of_ge hu.2 ((li.trans (ir.trans right)).trans inside.1))
      · exact fun _ h => ⟨right.le.trans h.1,h.2.trans (jL.le.trans hs)⟩
  have atKept (u) (hu : u∈I) (stay : ∀ j∈E.D.sites, u∉Ioo (E.D.cut j).1 (E.D.cut j).2) :
      H 1 (K.curve u)=E.D.editedSource u :=
    (keep 1 _ (.inr ⟨u,⟨within hu,stay⟩,rfl⟩)).trans (E.D.editedSource_retained stay).symm
  ext x
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    by_cases hit : ∃ j∈E.D.sites, u∈Ioo (E.D.cut j).1 (E.D.cut j).2
    · obtain ⟨j,hj,inc⟩ := hit
      obtain ⟨m,sub⟩ := block u hu j hj inc
      exact image_mono sub (sends j m ▸ mem_image_of_mem (H 1) (show K.curve u∈cutArc K (E.D.cut j) from ⟨u,Ioo_subset_Icc_self inc,rfl⟩))
    · push_neg at hit; exact ⟨u,hu,(atKept u hu hit).symm⟩
  · rintro ⟨u,hu,rfl⟩
    by_cases hit : ∃ j∈E.D.sites, u∈Ioo (E.D.cut j).1 (E.D.cut j).2
    · obtain ⟨j,hj,inc⟩ := hit
      obtain ⟨m,sub⟩ := block u hu j hj inc
      exact image_mono (image_mono sub) ((sends j m).symm ▸ mem_image_of_mem E.D.editedSource (Ioo_subset_Icc_self inc))
    · push_neg at hit; exact ⟨K.curve u,⟨u,hu,rfl⟩,atKept u hu hit⟩

end
end Trefoil.Tangle.MarkedCrossingChart
