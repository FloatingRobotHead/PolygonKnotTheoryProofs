import TrexagonCompat
import SourceMoise

namespace TrexagonTransfer.SourceText
open Set Filter Topology Trefoil Trefoil.Tangle PlanarBand PlanarBand.Direct
noncomputable section

noncomputable def LinePLAt (q : Time → Space) (D : Set Time) (t : Time) : Prop :=
  ∃ (l r : Time) (A B : ℝ →ᵃ[ℝ] Space),
    Icc l r ∈ 𝓝 t ∧ l ≤ t ∧ t ≤ r ∧
    (∀ s ∈ Icc l t ∩ D, q s = A s.val) ∧ (∀ s ∈ Icc t r ∩ D, q s = B s.val)

theorem compact_PL {q : Time → Space} (h : ∀ t, LinePLAt q univ t) : IntervalPL q := by
  classical
  choose l r A B nb lo hi left right using h
  obtain ⟨s,cover⟩ := isCompact_univ.elim_finite_subcover (fun t => interior (Icc (l t) (r t)))
    (fun _ => isOpen_interior) (fun t _ => mem_iUnion.mpr ⟨t,mem_interior_iff_mem_nhds.mpr (nb t)⟩)
  let I := (↑s : Type) × Bool
  let e := (Fintype.equivFin I).symm
  let a (k : I) := if k.2 then k.1.val else l k.1.val
  let b (k : I) := if k.2 then r k.1.val else k.1.val
  refine ⟨_, a ∘ e, b ∘ e,?_,?_,?_⟩
  · intro i
    cases H : (e i).2 <;> simp [a,b,H,lo,hi]
  · intro u
    obtain ⟨t,ht,hU⟩ := mem_iUnion₂.mp (cover (mem_univ u))
    have here := interior_subset hU
    rcases le_total u t with le|le
    · let k : I := (⟨t,ht⟩,false)
      exact ⟨e.symm k,by simpa [k,a,b] using! And.intro here.1 le⟩
    · let k : I := (⟨t,ht⟩,true)
      exact ⟨e.symm k,by simpa [k,a,b] using! And.intro le here.2⟩
  · intro i
    cases H : (e i).2
    · exact ⟨A _,fun u hu => left _ u ⟨by simpa [a,b,H] using! hu,mem_univ u⟩⟩
    · exact ⟨B _,fun u hu => right _ u ⟨by simpa [a,b,H] using! hu,mem_univ u⟩⟩

noncomputable def FanPLAt (F : Space → Space) (y : Space) : Prop :=
  ∃ (N : Set Space) (n : ℕ) (C : Fin n → Set Space) (A : Fin n → Space →ᵃ[ℝ] Space),
    N ∈ 𝓝 y ∧ (∀ v, ∃ i, v ∈ C i) ∧ (∀ i, Polyhedral (C i) ∧ Convex ℝ (C i) ∧
      ∀ v ∈ C i, ∀ c : ℝ, 0 ≤ c → c • v ∈ C i) ∧
    ∀ i z, z ∈ N → z - y ∈ C i → F z = A i z

theorem window {U : Set Time} {t : Time} (h : U ∈ 𝓝 t) :
    ∃ l r : Time, Icc l r ∈ 𝓝 t ∧ l ≤ t ∧ t ≤ r ∧ Icc l r ⊆ U := by
  obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp h
  let l : Time := ⟨max 0 (t.val-δ/2),le_max_left _ _,max_le zero_le_one (by linarith [t.property.2])⟩
  let r : Time := ⟨min 1 (t.val+δ/2),le_min zero_le_one (by linarith [t.property.1]),min_le_left _ _⟩
  refine ⟨l,r,?_,max_le t.property.1 (by linarith),le_min t.property.2 (by linarith),?_⟩
  · apply Metric.mem_nhds_iff.mpr
    refine ⟨δ/2,half_pos pos,?_⟩
    intro v hv
    change |v.val-t.val| < δ/2 at hv
    have bound := abs_lt.mp hv
    exact ⟨max_le v.property.1 (by linarith [bound.1]),le_min v.property.2 (by linarith [bound.2])⟩
  · intro v hv
    apply sub
    change |v.val-t.val| < δ
    have a := (le_max_right 0 (t.val-δ/2)).trans (show l.val ≤ v.val from hv.1)
    have b := (show v.val ≤ r.val from hv.2).trans (min_le_right 1 (t.val+δ/2))
    exact abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem affine_delta (A : ℝ →ᵃ[ℝ] Space) (s t : ℝ) :
    A s - A t = (s-t) • A.linear 1 := by
  have h := A.linearMap_vsub s t
  change A.linear (s-t) = A s - A t at h
  rw [←h,←A.linear.map_smul]
  simp

theorem linePL_comp {H : Space → Space} {q : Time → Space} {t : Time}
    (c : Continuous q) (g : LinePLAt q univ t) (f : FanPLAt H (q t)) :
    LinePLAt (H ∘ q) univ t := by
  obtain ⟨N,n,C,F,nb,cover,cone,form⟩ := f
  obtain ⟨l,r,A,B,nb',lo,hi,lt,rt⟩ := g
  obtain ⟨a,b,wn,at',tb,sub⟩ := window (inter_mem nb' (c.continuousAt.preimage_mem_nhds nb))
  obtain ⟨i,wi⟩ := cover (-A.linear 1)
  obtain ⟨k,wk⟩ := cover (B.linear 1)
  refine ⟨a,b,(F i).comp A,(F k).comp B,wn,at',tb,?_,?_⟩
  · rintro s ⟨⟨as,st⟩,_⟩
    obtain ⟨inside,im⟩ := sub ⟨as,st.trans tb⟩
    have atS := lt s ⟨⟨inside.1,st⟩,trivial⟩
    have atT := lt t ⟨⟨lo,le_rfl⟩,trivial⟩
    have d := (cone i).2.2 _ wi (t.val-s.val) (sub_nonneg.mpr st)
    have eq : q s - q t = (t.val-s.val) • (-A.linear 1) := by
      rw [atS,atT,affine_delta,smul_neg,←neg_smul,neg_sub]
    exact (form i _ im (eq.symm ▸ d)).trans (congrArg (F i) atS)
  · rintro s ⟨⟨ts,sb⟩,_⟩
    obtain ⟨inside,im⟩ := sub ⟨at'.trans ts,sb⟩
    have atS := rt s ⟨⟨ts,inside.2⟩,trivial⟩
    have atT := rt t ⟨⟨le_rfl,hi⟩,trivial⟩
    have d := (cone k).2.2 _ wk (s.val-t.val) (sub_nonneg.mpr ts)
    have eq : q s - q t = (s.val-t.val) • B.linear 1 := by rw [atS,atT,affine_delta]
    exact (form k _ im (eq.symm ▸ d)).trans (congrArg (F k) atS)

end
end TrexagonTransfer.SourceText
