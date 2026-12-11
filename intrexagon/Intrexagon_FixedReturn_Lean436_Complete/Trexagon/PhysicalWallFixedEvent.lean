import TrexagonCompat
import PhysicalWallSplit
import PhysicalWallInversion

namespace Trefoil.PhysicalWall
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private inverted_of_unaligned from PhysicalWallTransition

noncomputable def eventMarks {K : AnalyticKnot} (E : Event K) (i : ℝ) : Marks :=
  ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b))

private theorem event_marks_recur {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve))
    {a t i : ℝ} (site : i∈physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E)
    {U : Set Marks} (around : U∈𝓝 ((a,i),(i,t))) {ρ : ℝ} (rp : 0<ρ) :
    ∃ E : Event K, LocalizedLoss K a t i ρ E ∧ eventMarks E i∈U := by
  obtain ⟨δ,dp,inside⟩ := Metric.mem_nhds_iff.mp around
  let η := min ρ (δ/2)
  have ep : 0<η := lt_min rp (half_pos dp)
  have available := fixed_active_private_cuts knotted site windows η ep
  obtain ⟨z,⟨E,h,near,_⟩,hz⟩ := (available.and_eventually (ball_mem_nhds _ (half_pos dp))).exists
  have atz : dist (eventMarks E i) z<δ/2 := by
    rw [dist_comm]; exact near.trans_le (min_le_right ..)
  exact ⟨E,h.mono (min_le_left ..),inside (lt_of_le_of_lt (dist_triangle (eventMarks E i) z ((a,i),(i,t))) (by
    change dist z ((a,i),(i,t))<δ/2 at hz; linarith))⟩

private theorem event_cuts {K : AnalyticKnot} (knotted : ¬IsUnknot (range K.curve))
    {a t i ρ : ℝ} {E : Event K} (loc : LocalizedLoss K a t i ρ E) :
    ∃ᶠ z : Marks in 𝓝 (eventMarks E i), ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G := by
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  obtain ⟨_,LP,Pb,bQ,QR,Ra⟩ := E.times
  obtain ⟨_,v,hv,w,hw,cross⟩ := loc.active.2
  exact private_cuts_accumulate (nonplanar_of_knotted K knotted) al (li.trans ir)
    (rL.trans (LP.trans Pb)) ((bQ.trans QR).trans Ra) hv hw cross
    (E.D.transverse i loc.active.1 E.b loc.active.2)

theorem knotted_fixed_event_split (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHexagon : ¬HasTrefoilHexagon K) (skip : Set ℝ) (small : skip.Countable) :
    ∃ a∈Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ t, contact K a t ∧
      ∃ i∈physicalSites K a t,
        ( (∃ s r x y : ℝ, a<s ∧ s<r ∧ r<t ∧ 0<x ∧ x<y ∧ y<1 ∧
          K.curve r=edge (K.curve a) (K.curve t) x ∧ K.curve s=edge (K.curve a) (K.curve t) y) ∨
        ∃ p∈Ioo (0:ℝ) 1, K.curve i-K.curve t=p • axis K a t ∧
          ∃ eps>0, ∀ ρ>0, ∃ E : Event K, LocalizedLoss K a t i (min ρ eps) E ∧
            dist (eventMarks E i) ((a,i),(i,t))<ρ ∧
            ∃ᶠ z : Marks in 𝓝 (eventMarks E i),
              (∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) ∧
              Protected K a t p eps z ∧ EverySpectatorEditSplits K i E z) := by
  obtain ⟨a,ha,out,ex,t,hit,i,hi,windows⟩ := original_contact_with_fixed_active_site K knotted skip small
  obtain ⟨E₀,loc₀⟩ := windows 1 one_pos
  have span : t<a+1 := by rw [←loc₀.anchor]; exact loc₀.bracket.2.2.1.trans E₀.times.2.2.2.2.2
  have at' := hi.1.1.trans hi.1.2
  have turn : t∈Ioo a (a+1) := ⟨at',span⟩
  refine ⟨a,ha,out,ex,t,hit,i,hi,?_⟩
  by_cases order : Aligned (source K a t) (axis K a t)
  swap
  · exact Or.inl (alternating_quadrisecant ha turn (inverted_of_unaligned
      (sub_ne_zero.mpr (Cap.distinct_anchor K ha turn).symm) order))
  obtain ⟨x,hx,eq⟩ := hi.2
  let u := (t-i)/(t-a)
  have dp := sub_pos.mpr at'
  have hu : u∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hi.1.2) dp,
    (div_lt_one dp).mpr (by linarith [hi.1.1])⟩
  have mark : (1-u)*t+u*a=i := by dsimp [u]; field_simp [dp.ne'] <;> ring
  have hp : 1-x∈Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have pure : K.curve i-K.curve t=(1-x) • axis K a t := by rw [eq]; unfold axis edge; module
  have inc : source K a t u=(1-x) • axis K a t := by simpa [source,mark] using! pure
  obtain ⟨eps,ep,prot⟩ := nearby_private_protection K ha turn ex order hu hp inc
  dsimp only at prot; rw [mark] at prot
  have swap : Continuous (fun z : Marks => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
  have safe : ∀ᶠ z : Marks in 𝓝 ((a,i),(i,t)), Protected K a t (1-x) eps z :=
    (swap.continuousAt (x:=((a,i),(i,t)))).eventually prot
  obtain ⟨U,subset,ou,mem⟩ := _root_.mem_nhds_iff.mp safe
  refine Or.inr ⟨1-x,hp,pure,eps,ep,?_⟩
  intro ρ rp
  obtain ⟨E,loc,near⟩ := event_marks_recur knotted hi windows
    (inter_mem (ou.mem_nhds mem) (ball_mem_nhds _ rp)) (lt_min rp ep)
  refine ⟨E,loc,near.2,?_⟩
  have again : ∀ᶠ z in 𝓝 (eventMarks E i), Protected K a t (1-x) eps z :=
    mem_of_superset (ou.mem_nhds near.1) subset
  apply ((event_cuts knotted loc).and_eventually again).mono
  rintro z ⟨⟨G,cut⟩,safe⟩
  exact ⟨⟨G,cut⟩,safe,every_spectator_edit_splits ha hi loc (min_le_right ..) order pure safe cut noHexagon⟩

end Trefoil.PhysicalWall
