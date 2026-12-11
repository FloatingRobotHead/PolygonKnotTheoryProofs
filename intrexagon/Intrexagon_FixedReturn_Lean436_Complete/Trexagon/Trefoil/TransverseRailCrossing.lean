import TrexagonCompat
import Trefoil.LocalProductCrossing

namespace Trefoil.SplitBand
open Set Filter Metric
open scoped Topology
noncomputable section

theorem sphere_section (f : C(Time,Space)) {a b : ℝ}
    (unique : ∀ r : Icc a b, ∃! t : Time, ‖f t‖=r.val) :
    ∃ g : C(Icc a b,Space), ∀ r : Icc a b, ‖g r‖=r.val ∧
      ∀ t : Time, ‖f t‖=r.val → f t=g r := by
  let W := {t : Time | ‖f t‖∈Icc a b}
  have cw : IsCompact W := (isClosed_Icc.preimage f.continuous.norm).isCompact
  letI : CompactSpace W := isCompact_iff_compactSpace.mp cw
  let rad (t : W) : Icc a b := ⟨‖f t.val‖,t.property⟩
  have bij : Function.Bijective rad := by
    constructor
    · intro t u eq
      exact Subtype.ext ((unique (rad t)).unique rfl (congrArg Subtype.val eq).symm)
    · intro r
      obtain ⟨t,ht,_⟩ := unique r
      exact ⟨⟨t,show ‖f t‖∈Icc a b from ht.symm ▸ r.property⟩,Subtype.ext ht⟩
  let e := Equiv.ofBijective rad bij
  have ce : Continuous e := ((f.continuous.comp continuous_subtype_val).norm).subtype_mk _
  let h := ce.homeoOfEquivCompactToT2
  refine ⟨⟨fun r => f (h.symm r).val,f.continuous.comp (continuous_subtype_val.comp h.symm.continuous)⟩,?_⟩
  intro r
  have normEq : ‖f (h.symm r).val‖=r.val := congrArg Subtype.val (h.apply_symm_apply r)
  exact ⟨normEq,fun t ht => congrArg f ((unique r).unique ht normEq)⟩

theorem isotopic_of_unique_rail_intersections {a b : ℝ} (ap : 0<a) (ab : a<b)
    (n f g : C(Time,Space)) (O : Set Space)
    (roots : ∀ v∈({n,f,g} : Set C(Time,Space)), ∀ r : Icc a b, ∃! t : Time, ‖v t‖=r.val)
    (disF : Disjoint (range f) (range n)) (disG : Disjoint (range g) (range n))
    (outside : ∀ x∈O, ‖x‖≤a ∨ b≤‖x‖)
    (agree : ∀ t : Time, f t=g t ∨ (‖f t‖∈Ioo a b ∧ ‖g t‖∈Ioo a b)) :
    AmbientIsotopic (O ∪ range n ∪ range f) (O ∪ range n ∪ range g) := by
  obtain ⟨N,Nr⟩ := sphere_section n (roots n (by simp))
  obtain ⟨F,Fr⟩ := sphere_section f (roots f (by simp))
  obtain ⟨G,Gr⟩ := sphere_section g (roots g (by simp))
  have rep (v : C(Time,Space)) (V : C(Icc a b,Space))
      (rv : ∀ r : Icc a b, ∃! t : Time, ‖v t‖=r.val)
      (vals : ∀ r : Icc a b, ‖V r‖=r.val ∧ ∀ t, ‖v t‖=r.val → v t=V r) (r : Icc a b) :
      V r∈range v := by
    obtain ⟨t,ht,_⟩ := rv r
    exact ⟨t,(vals r).2 t ht⟩
  have rn := rep n N (roots n (by simp)) Nr
  have rf := rep f F (roots f (by simp)) Fr
  have rg := rep g G (roots g (by simp)) Gr
  have boundary (r : Icc a b) (edge : r.val=a ∨ r.val=b) : F r=G r := by
    obtain ⟨t,ht⟩ := rf r
    have eq : f t=g t := (agree t).resolve_right (fun both => by
      rw [(show ‖f t‖=r.val from ht.symm ▸ (Fr r).1)] at both
      exact edge.elim (fun e => both.1.1.ne e.symm) (fun e => both.1.2.ne e))
    rw [←ht,eq]
    exact (Gr r).2 _ (eq ▸ (ht.symm ▸ (Fr r).1))
  obtain ⟨J,cj,ij,jz,jf,move⟩ := common_rail_shell_motion ap ab N F G
    (fun r => ⟨(Nr r).1,(Fr r).1,(Gr r).1⟩)
    (fun r => ⟨fun eq => Set.disjoint_left.mp disF (rf r) (eq ▸ rn r),
      fun eq => Set.disjoint_left.mp disG (rg r) (eq ▸ rn r)⟩) boundary
  have fixedN (t : Time) : J 1 (n t)=n t := by
    by_cases mem : ‖n t‖∈Icc a b
    · let r : Icc a b := ⟨_,mem⟩
      rw [(Nr r).2 t rfl]; exact (move r).1
    · apply jf; simpa only [mem_Icc,not_and_or,not_le] using!
        (show ‖n t‖≤a ∨ b≤‖n t‖ from by
          by_cases low : a≤‖n t‖
          · exact .inr (le_of_not_ge (fun h => mem ⟨low,h⟩))
          · exact .inl (le_of_not_ge low))
  have im : J 1 '' range f=range g := by
    ext x
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      by_cases inShell : ‖f t‖∈Ioo a b
      · let r : Icc a b := ⟨_,Ioo_subset_Icc_self inShell⟩
        rw [(Fr r).2 _ rfl,(move r).2]; exact rg r
      · have out : ‖f t‖≤a ∨ b≤‖f t‖ := by simpa only [mem_Ioo,not_and_or,not_lt] using! inShell
        exact ⟨t,((agree t).resolve_right (fun h => inShell h.1)).symm.trans (jf _ out).symm⟩
    · rintro ⟨t,rfl⟩
      by_cases inShell : ‖g t‖∈Ioo a b
      · let r : Icc a b := ⟨_,Ioo_subset_Icc_self inShell⟩
        exact ⟨F r,rf r,(move r).2.trans ((Gr r).2 _ rfl).symm⟩
      · have out : ‖g t‖≤a ∨ b≤‖g t‖ := by simpa only [mem_Ioo,not_and_or,not_lt] using! inShell
        have eq := (agree t).resolve_right (fun h => inShell h.2)
        exact ⟨g t,eq ▸ mem_range_self t,jf _ out⟩
  refine ⟨J,cj,ij,jz,?_⟩
  change (J 1) '' (O ∪ range n ∪ range f)=_
  rw [image_union,image_union,im,(image_congr (g:=id) (fun x hx => jf x (outside x hx))).trans (image_id O)]
  have keep : (J 1) '' range n=range n := (image_congr (g:=id) (fun x hx => by
    obtain ⟨t,rfl⟩ := hx; exact fixedN t)).trans (image_id (range n))
  rw [keep]

end
end Trefoil.SplitBand
