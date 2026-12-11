import TrexagonCompat
import NondevelopableSites

namespace Trefoil.Nondevelopable.WallData
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a d : ℝ} (F : WallData K a d)

noncomputable def originalCrossingHeight (u fraction : ℝ → ℝ) (s : ℝ) : ℝ :=
  F.endSpeed * F.toRulingFrame.coord 2
    (edge (K.curve a) (K.curve s) (fraction s)-K.curve (u s))

theorem uniform_original_shortcut_sides :
    ∃ (n : ℕ) (site : Fin n → ℝ) (u fraction : Fin n → ℝ → ℝ) (δ : ℝ),
      range site=physicalSites K a d ∧ StrictMono (F.x ∘ site) ∧
      (∀ j, u j d=site j ∧ fraction j d=F.x (site j) ∧
        DifferentiableAt ℝ (u j) d ∧ DifferentiableAt ℝ (fraction j) d) ∧
      0<δ ∧ ∀ s : ℝ, s∈Ioo (d-δ) (d+δ) → s≠d →
        s<a+1 ∧ (∀ j, a<u j s ∧ u j s<s ∧ fraction j s∈Ioo 0 1 ∧
          F.toRulingFrame.coord 0
            (edge (K.curve a) (K.curve s) (fraction j s)-K.curve (u j s))=0 ∧
          F.toRulingFrame.coord 1
            (edge (K.curve a) (K.curve s) (fraction j s)-K.curve (u j s))=0 ∧
          0<(s-d)*F.originalCrossingHeight (u j) (fraction j) s) ∧
        StrictMono (fun j => fraction j s) ∧
        (∀ j k, u j s<u k s ↔ site j<site k) ∧
        Function.Injective (fun j => u j s) ∧
        Function.Injective (fun j => K.curve (u j s)) ∧
        (∀ j, (0<F.originalCrossingHeight (u j) (fraction j) s ↔ d<s) ∧
          (F.originalCrossingHeight (u j) (fraction j) s<0 ↔ s<d)) := by
  classical
  obtain ⟨n,site,covers,ordered⟩ := F.enumerate_sites
  have inside (j : Fin n) : site j∈physicalSites K a d := by
    rw [←covers]; exact mem_range_self j
  have sinj : Function.Injective site := by
    intro j k eq
    exact ordered.injective (congrArg F.x eq)
  obtain ⟨vd,hd⟩ := F.endTangent
  choose vi hi using fun j => F.tangent (site j) (inside j)
  have local_crossings (j : Fin n) :=
    F.toRulingFrame.original_shortcut_sides_with_fraction_derivative
      (inside j).1.1 (inside j).1.2 (F.frac _ (inside j))
      (F.nonzero _ (inside j)) F.endNonzero (F.hit _ (inside j)) (hi j)
      (by simpa using! hd)
  choose u fraction u0 f0 du df crossing using local_crossings
  have fraction_pair (j k : Fin n) :
      ∀ᶠ s in 𝓝 d, j<k → fraction j s<fraction k s := by
    by_cases jk : j<k
    · have initial : fraction j d<fraction k d := by rw [f0,f0]; exact ordered jk
      exact ((df j).continuousAt.eventually_lt (df k).continuousAt initial).mono
        (fun _ hs _ => hs)
    · exact Eventually.of_forall (fun _ h => False.elim (jk h))
  have source_pair (j k : Fin n) :
      ∀ᶠ s in 𝓝 d, site j<site k → u j s<u k s := by
    by_cases jk : site j<site k
    · have initial : u j d<u k d := by rw [u0,u0]; exact jk
      exact ((du j).continuousAt.eventually_lt (du k).continuousAt initial).mono
        (fun _ hs _ => hs)
    · exact Eventually.of_forall (fun _ h => False.elim (jk h))
  have fraction_all := eventually_all.mpr (fun j => eventually_all.mpr (fraction_pair j))
  have source_all := eventually_all.mpr (fun j => eventually_all.mpr (source_pair j))
  have all_crossings := eventually_all.mpr crossing
  have before_turn : ∀ᶠ s in 𝓝 d, s<a+1 :=
    isOpen_Iio.mem_nhds F.turn
  have near := all_crossings.and
    ((fraction_all.and (source_all.and before_turn)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,pos,near⟩ := Metric.mem_nhdsWithin_iff.mp near
  refine ⟨n,site,u,fraction,δ,covers,ordered,fun j => ⟨u0 j,f0 j,du j,df j⟩,pos,?_⟩
  intro s close ne
  have distS : dist s d<δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [close.1,close.2]
  obtain ⟨crossings,frac_order,source_order,endtime⟩ := near ⟨distS,by simpa using! ne⟩
  have source_iff (j k : Fin n) : u j s<u k s ↔ site j<site k := by
    refine ⟨?_,source_order j k⟩
    intro lt
    rcases lt_trichotomy (site j) (site k) with good|same|bad
    · exact good
    · have eq := sinj same
      subst k
      exact False.elim (lt_irrefl _ lt)
    · exact False.elim (lt_asymm lt (source_order k j bad))
  have source_injective : Function.Injective (fun j => u j s) := by
    intro j k eq
    apply sinj
    apply le_antisymm
    · by_contra h
      have lt := source_order k j (lt_of_not_ge h)
      exact lt.ne eq.symm
    · by_contra h
      have lt := source_order j k (lt_of_not_ge h)
      exact lt.ne eq
  refine ⟨endtime,crossings,frac_order,source_iff,source_injective,?_,?_⟩
  · intro j k eq
    apply source_injective
    rcases lt_trichotomy (u j s) (u k s) with lt|same|gt
    · exact False.elim (distinct_in_turn K F.anchor (crossings j).1.le lt
        ((crossings k).2.1.trans endtime) eq.symm)
    · exact same
    · exact False.elim (distinct_in_turn K F.anchor (crossings k).1.le gt
        ((crossings j).2.1.trans endtime) eq)
  · intro j
    have product := (crossings j).2.2.2.2.2
    change 0<(s-d)*F.originalCrossingHeight (u j) (fraction j) s at product
    rcases mul_pos_iff.mp product with ⟨sd,hpos⟩|⟨sd,hneg⟩
    · constructor <;> constructor <;> intro h <;> linarith
    · constructor <;> constructor <;> intro h <;> linarith

end
end Trefoil.Nondevelopable.WallData
