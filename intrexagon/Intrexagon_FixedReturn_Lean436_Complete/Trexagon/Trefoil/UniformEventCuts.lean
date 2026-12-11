import TrexagonCompat
import Trefoil.MovingFocusEventComparison
import FocusCasesSplitting
import Trefoil.TerminalCapClearance

namespace Trefoil.OneHole.Extraction.ProofBlocks
open Set Filter Metric Tangle Chunk9 PhysicalWall
open scoped Topology
open private simple_of_regular from Trefoil.TerminalCapClearance
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

theorem uniform_event_marks (span : t < a+1) {d : ℝ} (dp : 0 < d) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ j ∈ E.D.sites, dist (eventMarks E j) ((a,j),(j,t)) < d := by
  obtain ⟨μ,mp,near⟩ := localized_cut_parameters_near K span dp
  refine ⟨min μ d,lt_min mp dp,?_⟩
  intro E loc j hj
  obtain ⟨al,lj,jr,rl⟩ := E.D.order j hj
  have anchor : E.a = a := loc.anchor
  obtain ⟨_,lp,pb,bq,qr,_⟩ := E.times
  have cut : ∀ x ∈ Icc (E.D.cut j).1 (E.D.cut j).2, dist x j < d := by
    revert near
    rw [←anchor]
    intro near
    exact near E.D loc.bracket.2.1.le (loc.mono (min_le_left μ d)).support j hj
  have bt : dist E.b t < d := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [loc.bracket.1,loc.bracket.2.2.2,min_le_right μ d]
  change max (max (dist E.a a) (dist _ j)) (max (dist _ j) (dist E.b t)) < d
  exact max_lt (max_lt (by simpa [anchor] using! dp) (cut _ (left_mem_Icc.mpr (lj.trans jr).le)))
    (max_lt (cut _ (right_mem_Icc.mpr (lj.trans jr).le)) bt)

theorem event_marks_in_neighborhood (span : t < a+1) {U : Set Marks}
    (around : U ∈ 𝓝 ((a,i),(i,t))) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E → eventMarks E i ∈ U := by
  obtain ⟨d,dp,inside⟩ := Metric.mem_nhds_iff.mp around
  obtain ⟨δ,pos,all⟩ := uniform_event_marks (K:=K) (i:=i) span dp
  exact ⟨δ,pos,fun E loc => inside (all E loc i loc.active.1)⟩

theorem simpleClosure_iff_no_contact {s b : ℝ} (sb : s < b) (span : b < s+1) :
    simpleClosure K s b ↔ ¬contact K s b := by
  constructor
  · intro simple
    rintro ⟨x,hx,z,hz,hit⟩
    apply (disjoint_left.mp simple) _ ⟨x,⟨hx.1.le,hx.2.le⟩,rfl⟩
    refine ⟨1-z,⟨by linarith [hz.2],by linarith [hz.1]⟩,?_⟩
    rw [←EndpointBall.revEdge,sub_sub_cancel]
    exact hit.symm
  · exact simple_of_regular sb span

theorem early_closure_on_all_events (D : ContactRuling K a t) (span : t < a+1) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow, simpleClosure K E.a (E.D.cut C.i).1 := by
  let other := {s ∈ Ioo a (a+1) | contact K a s} \ {i}
  have closed := (D.finiteContacts.diff (t:={i})).isClosed
  have excludes : i ∉ other := fun h => h.2 (mem_singleton i)
  obtain ⟨d,dp,away⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds excludes)
  obtain ⟨δ,pos,all⟩ := uniform_event_marks (K:=K) (i:=i) span dp
  refine ⟨δ,pos,?_⟩
  intro E loc C
  have label := C.active_site_eq loc
  rw [label]
  obtain ⟨al,li,ir,rl⟩ := E.D.order i loc.active.1
  have anchor : E.a = a := loc.anchor
  have early : (E.D.cut i).1 < a+1 := (li.trans (ir.trans (rl.trans loc.bracket.2.1))).trans span
  apply (simpleClosure_iff_no_contact al (by linarith only [early,anchor])).mpr
  intro eventHit
  have hit : contact K a (E.D.cut i).1 := anchor ▸ eventHit
  have near := all E loc i loc.active.1
  change max (max _ (dist (E.D.cut i).1 i)) (max _ _) < d at near
  exact away (max_lt_iff.mp (max_lt_iff.mp near).1).2
    ⟨⟨⟨anchor ▸ al,early⟩,hit⟩,fun e => li.ne (mem_singleton_iff.mp e)⟩

theorem all_aligned_event_spectator_edits (ha : a ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo a (a+1))
    (exposed : Exposed K a) (noHex : ¬HasTrefoilHexagon K)
    (aligned : Aligned (source K a t) (axis K a t)) (site : i ∈ physicalSites K a t) :
    ∃ δ > 0, ∀ E : Event K, LocalizedLoss K a t i δ E →
      ∀ C : MarkedCrossingChart E.toCrossingWindow,
        ∃ᶠ z : Marks in 𝓝 (eventMarks E C.i),
          (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
          EverySpectatorEditSplits K C.i E z := by
  obtain ⟨x,hx,eq⟩ := site.2
  let u := (t-i)/(t-a)
  have dp := sub_pos.mpr ht.1
  have hu : u ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr site.1.2) dp,
    (div_lt_one dp).mpr (by linarith [site.1.1])⟩
  have mark : (1-u)*t+u*a = i := by dsimp [u]; field_simp [dp.ne'] <;> ring
  have hp : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have pure : K.curve i-K.curve t = (1-x) • axis K a t := by rw [eq]; unfold axis edge; module
  have inc : source K a t u = (1-x) • axis K a t := by simpa [source,mark] using! pure
  obtain ⟨eps,ep,prot⟩ := nearby_private_protection K ha ht exposed aligned hu hp inc
  dsimp only at prot
  rw [mark] at prot
  have swap : Continuous (fun z : Marks => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
  have safe : ∀ᶠ z : Marks in 𝓝 ((a,i),(i,t)), Protected K a t (1-x) eps z :=
    (swap.continuousAt (x:=((a,i),(i,t)))).eventually prot
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp safe
  obtain ⟨d,dp,all⟩ := event_marks_in_neighborhood (K:=K) ht.2 (op.mem_nhds mem)
  refine ⟨min d eps,lt_min dp ep,?_⟩
  intro E loc C
  have label := C.active_site_eq loc
  have near := all E (loc.mono (min_le_left d eps))
  have safe' : ∀ᶠ z : Marks in 𝓝 (eventMarks E i), Protected K a t (1-x) eps z :=
    mem_of_superset (op.mem_nhds near) sub
  have cuts := E.private_cuts_at_chart C
  rw [label] at cuts ⊢
  apply (cuts.and_eventually safe').mono
  rintro z ⟨⟨G,cut⟩,protect⟩
  exact ⟨⟨G,cut⟩,every_spectator_edit_splits ha site loc (min_le_right ..) aligned pure protect cut noHex⟩

end
end Trefoil.OneHole.Extraction.ProofBlocks
