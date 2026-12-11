import TrexagonCompat
import InscribedTrefoilWithHole

namespace Trefoil.OneHole
open Set Filter
open scoped Topology

private noncomputable def sampleClosedArc (K : AnalyticKnot) (p : ℝ × ℝ)
    (i : Bool) (u : Time) : Space :=
  if i then edge (K.curve p.2) (K.curve p.1) u
  else K.curve ((1-(u:ℝ))*p.1+(u:ℝ)*p.2)

private theorem sample_cont (K : AnalyticKnot) (i : Bool) :
    Continuous (fun z : (ℝ × ℝ) × Time => sampleClosedArc K z.1 i z.2) := by
  have c := (K.analytic.contDiff (n:=1)).continuous
  cases i <;> dsimp [sampleClosedArc,edge] <;> fun_prop

private theorem sample_range (K : AnalyticKnot) (a b : ℝ) (ab : a<b) :
    closedArc K a b = {x | ∃ i u, sampleClosedArc K (a,b) i u=x} := by
  ext x
  constructor
  · rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · have d : 0<b-a := sub_pos.mpr ab
      have H : (s-a)/(b-a)∈Icc (0:ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.1) d.le,(div_le_one d).mpr (by linarith [hs.2])⟩
      refine ⟨false,⟨_,H⟩,congrArg K.curve ?_⟩
      change (1-(s-a)/(b-a))*a+(s-a)/(b-a)*b=s
      field_simp [d.ne'] <;> ring
    · exact ⟨true,⟨s,hs⟩,rfl⟩
  · rintro ⟨i,u,rfl⟩
    cases i
    · refine Or.inl ⟨_,⟨?_,?_⟩,rfl⟩
      · nlinarith [mul_nonneg u.property.1 (sub_nonneg.mpr ab.le)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr ab.le)]
    · exact Or.inr ⟨u,u.property,rfl⟩

theorem closedArc_disjoint_near {K : AnalyticKnot} {a l r b : ℝ}
    (al : a<l) (rb : r<b) (apart : Disjoint (closedArc K a l) (closedArc K r b)) :
    ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((a,l),(r,b)),
      Disjoint (closedArc K p.1.1 p.1.2) (closedArc K p.2.1 p.2.2) := by
  let bad (i j : Bool) : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (Time × Time)) :=
    {z | sampleClosedArc K z.1.1 i z.2.1 = sampleClosedArc K z.1.2 j z.2.2}
  have closed (i j) : IsClosed (bad i j) :=
    isClosed_eq ((sample_cont K i).comp (continuous_fst.fst.prodMk continuous_snd.fst))
      ((sample_cont K j).comp (continuous_fst.snd.prodMk continuous_snd.snd))
  have avoids (i j) : ((a,l),(r,b)) ∈ (Prod.fst '' bad i j)ᶜ := by
    rintro ⟨⟨p,u,v⟩,eq,hp⟩
    change p=((a,l),(r,b)) at hp
    subst p
    have left : sampleClosedArc K (a,l) i u ∈ closedArc K a l := by
      rw [sample_range K _ _ al]; exact ⟨i,u,rfl⟩
    apply Set.disjoint_left.mp apart left
    rw [sample_range K _ _ rb]; exact ⟨j,v,eq.symm⟩
  have stable (i j : Bool) := ((isClosedMap_fst_of_compactSpace _ (closed i j)).isOpen_compl).mem_nhds (avoids i j)
  have all := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (stable i))
  have order₁ : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | p.1.1<p.1.2} :=
    isOpen_lt continuous_fst.fst continuous_fst.snd
  have order₂ : IsOpen {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2.1<p.2.2} :=
    isOpen_lt continuous_snd.fst continuous_snd.snd
  filter_upwards [all,order₁.mem_nhds al,order₂.mem_nhds rb] with p hh h₁ h₂
  apply Set.disjoint_left.mpr
  rintro x x₁ x₂
  rw [sample_range K _ _ h₁] at x₁
  rw [sample_range K _ _ h₂] at x₂
  obtain ⟨i,u,e⟩ := x₁
  obtain ⟨j,v,f⟩ := x₂
  exact hh i j ⟨(p,u,v),e.trans f.symm,rfl⟩

end Trefoil.OneHole
