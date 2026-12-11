import TrexagonCompat
import Trefoil.SelectedContact
import Trefoil.SplitBandRibbon
import Trefoil.BandTwistLocalization
import CurvedModelClassification
import AlternateWallCircle

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

private theorem chain_of_finite_events {S : Set ℝ} {L R : ℝ}
    (finite : S.Finite) (ne : S.Nonempty) (inside : S ⊆ Ioo L R)
    (step : ℝ → ℝ → Prop)
    (make : ∀ x y c, L ≤ x → y ≤ R → c ∈ Ioo x y →
      (∀ w ∈ Icc x y, w ∈ S ↔ w = c) → step x y) :
    Relation.TransGen step L R := by
  classical
  have part (F : Finset ℝ) : ∀ x y : ℝ, L ≤ x → y ≤ R → F.Nonempty →
      (∀ w ∈ F, w ∈ Ioo x y) → (∀ w ∈ Icc x y, w ∈ S ↔ w ∈ F) →
      Relation.TransGen step x y := by
    induction F using Finset.induction_on_max with
    | empty => simp
    | insert c F below ih =>
      intro x y Lx yR _ interior cover
      have hc := interior c (Finset.mem_insert_self c F)
      by_cases present : F.Nonempty
      · let m := F.max' present
        have hm : m ∈ F := F.max'_mem present
        obtain ⟨v,mv,vc⟩ := exists_between (below m hm)
        have xv := (interior m (Finset.mem_insert_of_mem hm)).1.trans mv
        have vy := vc.trans hc.2
        have old (w) (hw : w ∈ F) : w < v := (F.le_max' w hw).trans_lt mv
        have first := ih x v Lx (vy.le.trans yR) present
          (fun w hw => ⟨(interior w (Finset.mem_insert_of_mem hw)).1,old w hw⟩)
          (fun w hw => by
            rw [cover w ⟨hw.1,hw.2.trans vy.le⟩,Finset.mem_insert]
            exact or_iff_right (hw.2.trans_lt vc).ne)
        apply first.tail
        apply make v y c (Lx.trans xv.le) yR ⟨vc,hc.2⟩
        intro w hw
        rw [cover w ⟨xv.le.trans hw.1,hw.2⟩,Finset.mem_insert]
        exact or_iff_left (fun h => (not_lt_of_ge hw.1) (old w h))
      · have empty := Finset.not_nonempty_iff_eq_empty.mp present
        subst F
        exact .single (make x y c Lx yR hc (fun w hw => by simpa using! cover w hw))
  exact part finite.toFinset L R le_rfl le_rfl
    (by obtain ⟨w,hw⟩ := ne; exact ⟨w,finite.mem_toFinset.mpr hw⟩)
    (fun _ hw => inside (finite.mem_toFinset.mp hw)) (fun _ _ => finite.mem_toFinset.symm)

structure IsolatedPassage {K : AnalyticKnot} (E : Event K) (i t x y : ℝ) where
  center : ℝ
  interior : center ∈ Ioo x y
  inSweep : Icc x y ⊆ Icc E.L E.R
  active : i ∈ E.D.sites
  distinct : center ≠ t
  secant : center ∈ secantEvents K E.a (E.D.cut i).1 (E.D.cut i).2 E.L E.R
  transverse : LinearIndependent ℝ ![deriv K.curve center,
    K.curve (E.D.cut i).2 - K.curve (E.D.cut i).1, K.curve center - K.curve E.a]
  onlyEvent : ∀ w ∈ Icc x y, w ∈ E.D.events ↔ w = center
  left : ∀ s ∈ Ico x center, AmbientIsotopic (E.D.family x) (E.D.family s)
  right : ∀ s ∈ Ioc center y, AmbientIsotopic (E.D.family y) (E.D.family s)

theorem resolved_sweep_passages {K : AnalyticKnot} {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E)
    (fans : ∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) :
    AmbientIsotopic (shortcut K a E.L) (E.D.family E.L) ∧
    AmbientIsotopic (shortcut K a E.R) (E.D.family E.R) ∧
    Relation.TransGen (fun x y => ∃ j, Nonempty (IsolatedPassage E j t x y)) E.L E.R := by
  obtain ⟨aL,_,_,_,_,Ra⟩ := E.times
  have base : E.a=a := loc.anchor
  have f (s) (hs : s ∈ Icc E.L E.R) : Nonempty (Slide.SourceFan K E.a s) := by
    rw [base] at aL Ra ⊢
    exact fans s ⟨aL.trans_le hs.1,hs.2.trans_lt Ra⟩
  have move (s) (hs : s ∈ Icc E.L E.R) (reg : s ∉ E.D.events) :=
    E.D.regular_motion E.anchor Ra hs (f s hs).some reg
  have site := (loc.sites i).mp loc.active.1
  have hit : contact K a t := ⟨i,site⟩
  refine ⟨loc.anchor ▸ E.D.left,loc.anchor ▸ E.D.right,?_⟩
  apply chain_of_finite_events E.D.events_finite ⟨E.b,E.event⟩
    (fun w hw => by
      obtain ⟨j,hj,ev⟩ := mem_iUnion₂.mp hw
      exact E.D.interiorTimes j hj ev)
  intro x y c Lx yR hc only
  have ec := (only c (Ioo_subset_Icc_self hc)).mpr rfl
  obtain ⟨j,hj,ev⟩ := mem_iUnion₂.mp ec
  have reg := E.D.originalRegularAtEvents j hj c ev
  rw [base] at reg
  refine ⟨j,⟨c,hc,(fun _ h => ⟨Lx.trans h.1,h.2.trans yR⟩),hj,(fun eq => reg (eq ▸ hit)),ev,E.D.transverse j hj c ev,only,?_,?_⟩⟩
  · intro s hs
    apply family_motion_on_connected E.D.family isPreconnected_Ico _ (left_mem_Ico.mpr hc.1) hs
    intro u (hu : u ∈ Ico x c)
    exact move u ⟨Lx.trans hu.1,(hu.2.trans hc.2).le.trans yR⟩
      (fun bad => hu.2.ne ((only u ⟨hu.1,(hu.2.trans hc.2).le⟩).mp bad))
  · intro s hs
    apply family_motion_on_connected E.D.family isPreconnected_Ioc _ (right_mem_Ioc.mpr hc.2) hs
    intro u (hu : u ∈ Ioc c y)
    exact move u ⟨Lx.trans (hc.1.trans hu.1).le,hu.2.trans yR⟩
      (fun bad => hu.1.ne' ((only u ⟨(hc.1.trans hu.1).le,hu.2⟩).mp bad))

theorem single_site_passages {K : AnalyticKnot} {a t i ε : ℝ} {E : Event K}
    (loc : LocalizedLoss K a t i ε E) (single : ∀ j ∈ physicalSites K a t, j = i)
    (fans : ∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) :
    AmbientIsotopic (shortcut K a E.L) (E.D.family E.L) ∧
    AmbientIsotopic (shortcut K a E.R) (E.D.family E.R) ∧
    Relation.TransGen (fun x y => Nonempty (IsolatedPassage E i t x y)) E.L E.R := by
  obtain ⟨left,right,chain⟩ := resolved_sweep_passages loc fans
  refine ⟨left,right,Relation.TransGen.mono ?_ _ _ chain⟩
  rintro x y ⟨j,⟨p⟩⟩
  have eq := single j ((loc.sites j).mp p.active)
  exact ⟨eq ▸ p⟩

theorem IsolatedPassage.physical_smoothings {K : AnalyticKnot} {E : Event K} {i t x y : ℝ}
    (p : IsolatedPassage E i t x y) :
    ∃ (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (height : C(ℝ,ℝ)), height p.center = 0 ∧
      ∀ᶠ s in 𝓝[≠] p.center,
        let B := box s ∘ Tangle.chordBand (height s)
        Tangle.Relative 0 (Tangle.crossingStrand (height s)) 0
          (Tangle.halfTurn (decide (p.center < s))) {0,1} ∧
        Tangle.OrientedBandRails K E.a (E.D.cut i).1 (E.D.cut i).2 s B ∧
        ∃ M : Tangle.MarkedBandLoop, M.knot = E.D.family s ∧ M.band = B ∧
          ∃ f g : AddCircle (3:ℝ) → Space, Topology.IsEmbedding f ∧ Topology.IsEmbedding g ∧
            range f = M.early ∧ range g = M.late ∧ Disjoint (range f) (range g) ∧
            Tangle.bandSmoothing B (E.D.family s) = range f ∪ range g := by
  have event := (p.onlyEvent p.center (Ioo_subset_Icc_self p.interior)).mpr rfl
  obtain ⟨j,hj,ev,box,height,h0,model⟩ := Tangle.oriented_resolved_family_band E.D event
  have eq : j = i := by
    by_contra diff
    exact Set.disjoint_left.mp (E.D.separateTimes hj p.active diff) ev p.secant
  subst j
  refine ⟨box,height,h0,?_⟩
  have near : Ioo x y ∈ 𝓝 p.center := isOpen_Ioo.mem_nhds p.interior
  filter_upwards [model,mem_nhdsWithin_of_mem_nhds near,self_mem_nhdsWithin]
    with s data hs ne
  have mem := Ioo_subset_Icc_self hs
  have win := p.inSweep mem
  have reg : s ∉ E.D.events := fun h => ne ((p.onlyEvent s mem).mp h)
  obtain ⟨M,knot,band,_,_,_,_⟩ := Tangle.physical_marked_loop E.D E.anchor E.times.2.2.2.2.2
    win (E.times.1.trans_le win.1) reg hj data.1 data.2.2.1 data.2.2.2
  obtain ⟨⟨f,ef,rf⟩,⟨g,eg,rg⟩⟩ := M.component_circles
  exact ⟨data.2.1,data.2.2.1,M,knot,band,f,g,ef,eg,rf,rg,by
    simpa only [rf,rg] using! M.disjoint_components,by
    simpa only [← knot,← band,rf,rg] using! M.smoothing_eq⟩

private theorem passage_band_samples {K : AnalyticKnot} {E : Event K} {i t x y : ℝ}
    (p : IsolatedPassage E i t x y) (δ : ℝ) (pos : 0 < δ) :
    ∃ (l r : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (h : C(ℝ,ℝ))
        (M N : Tangle.MarkedBandLoop),
      l ∈ Ioo (max x (p.center-δ)) p.center ∧ r ∈ Ioo p.center (min y (p.center+δ)) ∧
      M.knot = E.D.family l ∧ N.knot = E.D.family r ∧
      M.band = box l ∘ Tangle.chordBand (h l) ∧ N.band = box r ∘ Tangle.chordBand (h r) ∧
      |h l|<1/4 ∧ |h r|<1/4 ∧
      Tangle.Relative 0 (Tangle.crossingStrand (h l)) 0 (Tangle.halfTurn false) {0,1} ∧
      Tangle.Relative 0 (Tangle.crossingStrand (h r)) 0 (Tangle.halfTurn true) {0,1} := by
  obtain ⟨box,h,z0,slices⟩ := p.physical_smoothings
  have small : ∀ᶠ s in 𝓝 p.center, |h s| < 1/4 :=
    h.continuous.abs.continuousAt.eventually_lt_const (by change |h p.center| < 1/4; rw [z0,abs_zero]; norm_num)
  have L := max_lt p.interior.1 (sub_lt_self _ pos)
  have R := lt_min p.interior.2 (lt_add_of_pos_right _ pos)
  have lo : ∀ᶠ s in 𝓝[<] p.center, s ∈ Ioo (max x (p.center-δ)) p.center :=
    ((eventually_gt_nhds L).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hi : ∀ᶠ s in 𝓝[>] p.center, s ∈ Ioo p.center (min y (p.center+δ)) :=
    (show ∀ᶠ s in 𝓝[>] p.center, p.center < s from self_mem_nhdsWithin).and
      ((eventually_lt_nhds R).filter_mono nhdsWithin_le_nhds)
  have left := slices.filter_mono (nhdsWithin_mono _ (show Iio p.center ⊆ {p.center}ᶜ from fun _ hs => hs.ne))
  have right := slices.filter_mono (nhdsWithin_mono _ (show Ioi p.center ⊆ {p.center}ᶜ from fun _ hs => hs.ne'))
  obtain ⟨l,hl,sl,lh⟩ := (lo.and (left.and (small.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨r,hr,sr,rh⟩ := (hi.and (right.and (small.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨M,mk,mb,_⟩ := sl.2.2
  obtain ⟨N,nk,nb,_⟩ := sr.2.2
  exact ⟨l,r,box,h,M,N,hl,hr,mk,nk,mb,nb,lh,rh,
    by simpa [not_lt_of_ge hl.2.le] using! sl.1,by simpa [hr.1] using! sr.1⟩

theorem IsolatedPassage.twisted_resolutions {K : AnalyticKnot} {E : Event K} {i t x y : ℝ}
    (p : IsolatedPassage E i t x y) (δ : ℝ) (pos : 0 < δ) :
    ∃ (l r : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (h : C(ℝ,ℝ))
        (M N : Tangle.MarkedBandLoop),
      l ∈ Ioo (max x (p.center-δ)) p.center ∧ r ∈ Ioo p.center (min y (p.center+δ)) ∧
      M.knot = E.D.family l ∧ N.knot = E.D.family r ∧
      M.band = box l ∘ Tangle.chordBand (h l) ∧ N.band = box r ∘ Tangle.chordBand (h r) ∧
      ∃ log : C(Time,ℂ), log 0 = 0 ∧ log 1 = 2*Real.pi*Complex.I ∧
        ∀ z u : Time, Complex.exp (log z) * (Tangle.chordBand (h l) (z,u)).2 =
          (Tangle.chordBand (h r) (z,u)).2 := by
  obtain ⟨l,r,box,h,M,N,hl,hr,mk,nk,mb,nb,small,tiny,lo,hi⟩ := passage_band_samples p δ pos
  exact ⟨l,r,box,h,M,N,hl,hr,mk,nk,mb,nb,Tangle.actual_band_full_twist small tiny lo hi⟩

theorem IsolatedPassage.localized_twisted_resolutions {K : AnalyticKnot} {E : Event K} {i t x y : ℝ}
    (p : IsolatedPassage E i t x y) (δ : ℝ) (pos : 0 < δ) :
    ∃ (l r : ℝ) (box : ℝ → (ℝ × ℂ) ≃ₜ Space) (h : C(ℝ,ℝ))
        (M N : Tangle.MarkedBandLoop),
      l ∈ Ioo (max x (p.center-δ)) p.center ∧ r ∈ Ioo p.center (min y (p.center+δ)) ∧
      M.knot = E.D.family l ∧ N.knot = E.D.family r ∧
      M.band = box l ∘ Tangle.chordBand (h l) ∧ N.band = box r ∘ Tangle.chordBand (h r) ∧
      ∀ u v : ℝ, 0<u → u<v → v<1 → Tangle.LocalizedRibbonTwist (h l) (h r) u v := by
  obtain ⟨l,r,box,h,M,N,hl,hr,mk,nk,mb,nb,small,tiny,lo,hi⟩ := passage_band_samples p δ pos
  exact ⟨l,r,box,h,M,N,hl,hr,mk,nk,mb,nb,fun _ _ hu huv hv =>
    Tangle.localize_actual_band_twist small tiny lo hi hu huv hv⟩

structure BandCollarComparison (minus plus : Set Space) where
  chart : Space ≃ₜ Space
  low : ℝ
  high : ℝ
  width : ℝ
  bounds : low < high
  fits : width^2 ≤ low
  exterior : Set Space
  clearance : ∀ x ∈ exterior, SplitBand.radialLevel x ≤ low ∨ high ≤ SplitBand.radialLevel x
  minusRails : chart '' minus = exterior ∪ SplitBand.halfTwistRails low high width false
  plusRails : chart '' plus = exterior ∪ SplitBand.halfTwistRails low high width true

theorem BandCollarComparison.motion {M P : Set Space} (B : BandCollarComparison M P) :
    AmbientIsotopic M P := by
  have iso := SplitBand.crossing_switch_on_split_band_collar B.bounds B.fits B.exterior B.clearance
  rw [← B.minusRails, ← B.plusRails] at iso
  simpa [Set.image_image] using! CurvedModel.ambient_image B.chart.symm iso

theorem excludes_single_site_of_local_collars {K : AnalyticKnot} {a t i : ℝ}
    (single : ∀ j ∈ physicalSites K a t, j = i)
    (fans : ∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s))
    {δ : ℝ} (pos : 0 < δ)
    (collars : ∀ (E : Event K), LocalizedLoss K a t i δ E →
      ∀ x y, ∀ p : IsolatedPassage E i t x y, IsUnknot (E.D.family x) →
        ∃ l ∈ Ico x p.center, ∃ r ∈ Ioc p.center y,
          Nonempty (BandCollarComparison (E.D.family l) (E.D.family r))) :
    ExcludesLoss K a t i := by
  refine ⟨δ,pos,?_⟩
  intro E loc
  obtain ⟨start,finish,chain⟩ := single_site_passages loc single fans
  have step (x y) (p : Nonempty (IsolatedPassage E i t x y)) :
      IsUnknot (E.D.family x) → IsUnknot (E.D.family y) := by
    obtain ⟨p⟩ := p
    intro unknot
    obtain ⟨l,hl,r,hr,⟨B⟩⟩ := collars E loc x y p unknot
    exact (p.right r hr).trans (B.motion.symm.trans ((p.left l hl).symm.trans unknot))
  letI : IsTrans ℝ (fun x y => IsUnknot (E.D.family x) → IsUnknot (E.D.family y)) :=
    ⟨fun _ _ _ first second initial => second (first initial)⟩
  have path := Relation.transGen_minimal
    (r' := fun x y => IsUnknot (E.D.family x) → IsUnknot (E.D.family y)) step _ _ chain
  have initial := start.symm.trans (loc.before E.L (left_mem_Ico.mpr loc.bracket.2.1)).2
  exact (loc.after E.R (right_mem_Ioc.mpr loc.bracket.2.2.1)).2 (finish.trans (path initial))

end Trefoil.OneHole.Extraction
