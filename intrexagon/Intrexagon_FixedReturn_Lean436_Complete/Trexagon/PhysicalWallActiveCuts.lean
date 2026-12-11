import TrexagonCompat
import PhysicalWallProtection
import PhysicalEventApproximation
import RestoreSourceParameters

namespace Trefoil.PhysicalWall
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
open private inverted_of_unaligned from PhysicalWallTransition

noncomputable def GoodResolvedMarks (K : AnalyticKnot) (a t i ρ : ℝ) (z : Marks) : Prop :=
  ∃ E : Event K, LocalizedLoss K a t i ρ E ∧
    dist z ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b))<ρ ∧
    ∃ G : GoodCut K, PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G

theorem fixed_active_private_cuts {K : AnalyticKnot} (knotted : ¬ IsUnknot (range K.curve))
    {a t i : ℝ} (hi : i∈physicalSites K a t)
    (windows : ∀ ε>0, ∃ E : Event K, LocalizedLoss K a t i ε E)
    (ρ : ℝ) (rp : 0<ρ) :
    ∃ᶠ z : Marks in 𝓝 ((a,i),(i,t)), GoodResolvedMarks K a t i ρ z := by
  obtain ⟨E₀,h₀⟩ := windows 1 one_pos
  have span : t<a+1 := by rw [←h₀.anchor]; exact h₀.bracket.2.2.1.trans E₀.times.2.2.2.2.2
  rw [Filter.Frequently,Metric.eventually_nhds_iff]
  rintro ⟨δ,dp,avoid⟩
  have half : 0<δ/2 := half_pos dp
  obtain ⟨μ,mp,back⟩ := source_parameter_near_of_curve_near K span (Ioo_subset_Icc_self hi.1) half
  let ε := min μ (min ρ (δ/2))
  have ep : 0<ε := lt_min mp (lt_min rp half)
  have eμ : ε≤μ := min_le_left ..
  have eρ : ε≤ρ := (min_le_right ..).trans (min_le_left ..)
  have eδ : ε≤δ/2 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨E,h⟩ := windows ε ep
  obtain ⟨al,li,ir,rL⟩ := E.D.order i h.active.1
  obtain ⟨_,LP,Pb,bQ,QR,Ra⟩ := E.times
  have lroom := E.D.localArc i h.active.1
  have l : dist (E.D.cut i).1 i<δ/2 := by
    apply back _ ⟨h.anchor ▸ al.le,((li.trans ir).trans (rL.trans h.bracket.2.1)).le⟩
    apply lt_of_lt_of_le _ eμ
    exact h.support i (lroom ⟨_,⟨le_rfl,(li.trans ir).le⟩,rfl⟩)
  have r : dist (E.D.cut i).2 i<δ/2 := by
    apply back _ ⟨h.anchor ▸ (al.trans (li.trans ir)).le,(rL.trans h.bracket.2.1).le⟩
    apply lt_of_lt_of_le _ eμ
    exact h.support i (lroom ⟨_,⟨(li.trans ir).le,le_rfl⟩,rfl⟩)
  have bt : dist E.b t<δ/2 := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h.bracket.1,h.bracket.2.2.2]
  let c : Marks := ((E.a,(E.D.cut i).1),((E.D.cut i).2,E.b))
  have center : dist c ((a,i),(i,t))<δ/2 := by
    change max (max (dist E.a a) (dist _ i)) (max (dist _ i) (dist E.b t)) < _
    exact max_lt (max_lt (by simpa [show E.a=a from h.anchor] using! half) l) (max_lt r bt)
  obtain ⟨_,v,hv,w,hw,cross⟩ := h.active.2
  have good := private_cuts_accumulate (nonplanar_of_knotted K knotted) al (li.trans ir)
    (rL.trans (LP.trans Pb)) ((bQ.trans QR).trans Ra) hv hw cross
    (E.D.transverse i h.active.1 E.b h.active.2)
  obtain ⟨z,G,hz⟩ := (good.and_eventually (ball_mem_nhds c (lt_min rp half))).exists
  have here := (lt_min_iff.mp (show dist z c<min ρ (δ/2) from hz))
  apply avoid (y:=z) (lt_of_le_of_lt (dist_triangle z c _) (by linarith [here.2,center]))
  exact ⟨E,h.mono eρ,here.1,G⟩

noncomputable def Protected (K : AnalyticKnot) (a t p eps : ℝ) (z : Marks) : Prop :=
  let c := K.curve z.2.2-K.curve t
  let B := cthickening eps (sites K a t (Ico 0 p))
  let C := cthickening eps (sites K a t (Ioc p 1))
  Disjoint (sweep c B) (privateArc K t z.1 ∪ C) ∧
  Disjoint (sweep c (privateArc K t z.2)) C

theorem knotted_active_cuts (K : AnalyticKnot) (knotted : ¬ IsUnknot (range K.curve))
    (skip : Set ℝ) (small : skip.Countable) :
    ∃ a∈Ico (0:ℝ) 1, a∉skip ∧ Exposed K a ∧ ∃ t, contact K a t ∧
      ∃ i∈physicalSites K a t, ∃ p∈Ioo (0:ℝ) 1,
        K.curve i-K.curve t=p • axis K a t ∧
        (∀ ρ>0, ∃ᶠ z : Marks in 𝓝 ((a,i),(i,t)), GoodResolvedMarks K a t i ρ z) ∧
        (Inverted (source K a t) (axis K a t) ∨
          ∃ eps>0, ∀ ρ>0, ∃ᶠ z : Marks in 𝓝 ((a,i),(i,t)),
            GoodResolvedMarks K a t i ρ z ∧ Protected K a t p eps z) := by
  obtain ⟨a,ha,out,ex,t,contact,i,hi,windows⟩ :=
    original_contact_with_fixed_active_site K knotted skip small
  obtain ⟨E,h⟩ := windows 1 one_pos
  have span : t<a+1 := by rw [←h.anchor]; exact h.bracket.2.2.1.trans E.times.2.2.2.2.2
  obtain ⟨x,hx,eq⟩ := hi.2
  let u := (t-i)/(t-a)
  have at' := hi.1.1.trans hi.1.2
  have dp := sub_pos.mpr at'
  have hu : u∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hi.1.2) dp,
    (div_lt_one dp).mpr (by linarith [hi.1.1])⟩
  have mark : (1-u)*t+u*a=i := by dsimp [u]; field_simp [dp.ne'] <;> ring
  have hp : 1-x∈Ioo (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have pure : K.curve i-K.curve t=(1-x) • axis K a t := by rw [eq]; unfold axis edge; module
  have hit : source K a t u=(1-x) • axis K a t := by simpa [source,mark] using! pure
  have cuts := fixed_active_private_cuts knotted hi windows
  refine ⟨a,ha,out,ex,t,contact,i,hi,1-x,hp,pure,cuts,?_⟩
  by_cases order : Aligned (source K a t) (axis K a t)
  · obtain ⟨eps,ep,protection⟩ := nearby_private_protection K ha ⟨at',span⟩ ex order hu hp hit
    dsimp only at protection; rw [mark] at protection
    have swap : Continuous (fun z : Marks => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
    have safe : ∀ᶠ z : Marks in 𝓝 ((a,i),(i,t)), Protected K a t (1-x) eps z :=
      (swap.continuousAt (x:=((a,i),(i,t)))).eventually protection
    exact Or.inr ⟨eps,ep,fun ρ rp => (cuts ρ rp).and_eventually safe⟩
  · exact Or.inl (inverted_of_unaligned (sub_ne_zero.mpr (Cap.distinct_anchor K ha ⟨at',span⟩).symm) order)

end Trefoil.PhysicalWall
