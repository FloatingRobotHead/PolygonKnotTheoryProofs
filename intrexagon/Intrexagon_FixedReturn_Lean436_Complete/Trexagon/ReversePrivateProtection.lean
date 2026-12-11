import TrexagonCompat
import PrivateCutExtraction
import EndpointBall

namespace Trefoil.OneHole.Extraction
open Set EndpointBall
noncomputable section

private theorem reverse_deriv (K : AnalyticKnot) (s : ℝ) :
    deriv (reverseSource K).curve s = -deriv K.curve (-s) := by
  have h := (K.analytic (-s) trivial).differentiableAt.hasDerivAt.scomp s (hasDerivAt_neg s)
  simpa [reverseSource,Function.comp_def] using! h.deriv

private noncomputable def reverseGoodCut {K : AnalyticKnot} (G : GoodCut K) : GoodCut (reverseSource K) where
  normal := G.normal
  level := G.level
  transverse t ht := by rw [reverse_deriv,map_neg]; exact neg_ne_zero.mpr (G.transverse (-t) ht)
  noThree a b c := G.noThree (-a) (-b) (-c)

theorem reverse_closedArc (K : AnalyticKnot) (a b : ℝ) :
    closedArc (reverseSource K) (-b) (-a) = closedArc K a b := by
  unfold closedArc shortcut
  rw [revArc]
  simp only [reverseSource,neg_neg]
  rw [revClosedSegment (K.curve a) (K.curve b)]

private theorem reversed_private_cut {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) :
    PrivateCut (reverseSource K) (-b) (-r) (-l) (-a) (reverseGoodCut G) := by
  obtain ⟨al,lr,rb,span⟩ := cut.order
  obtain ⟨ga,gl,gr,gb⟩ := cut.hits
  obtain ⟨v,hv,w,hw,cross⟩ := cut.crosses
  refine ⟨⟨neg_lt_neg rb,neg_lt_neg lr,neg_lt_neg al,by linarith⟩,?_,?_,?_,
    reverseSimple K cut.secondSimple,reverseSimple K cut.firstSimple,?_⟩
  · simpa only [reverseGoodCut,reverseSource,neg_neg] using! And.intro gb ⟨gr,gl,ga⟩
  · refine ⟨1-v,⟨by linarith [hv.2],by linarith [hv.1]⟩,1-w,⟨by linarith [hw.2],by linarith [hw.1]⟩,?_⟩
    simpa only [reverseSource,neg_neg,revEdge] using! cross
  · rw [reverse_deriv]
    simp only [reverseSource,neg_neg]
    apply Fintype.linearIndependent_iff.mpr
    intro k eq j
    simp only [Fin.sum_univ_three] at eq
    change k 0 • (-deriv K.curve a) + k 1 • (K.curve l-K.curve r) + k 2 • (K.curve a-K.curve b) = 0 at eq
    have heights := congrArg G.normal eq
    simp only [map_add,map_smul,map_neg,map_sub,gl,gr,ga,gb,sub_self,smul_zero,add_zero,
      smul_eq_mul,mul_zero,map_zero] at heights
    have zero := (mul_eq_zero.mp heights).resolve_right (neg_ne_zero.mpr (G.transverse a ga))
    rw [zero,zero_smul,zero_add] at eq
    have coeff : (-k 1) • (K.curve r-K.curve l) + (-k 2) • (K.curve b-K.curve a) = 0 := by
      calc _ = k 1 • (K.curve l-K.curve r) + k 2 • (K.curve a-K.curve b) := by module
           _ = 0 := eq
    have v := Fintype.linearIndependent_iff.mp cut.transverse ![0,-k 1,-k 2]
      (by simpa [Fin.sum_univ_three] using! coeff)
    fin_cases j
    · exact zero
    · simpa using! v 1
    · simpa using! v 2
  · rw [reverse_closedArc,reverse_closedArc]
    exact cut.disjointLoops.symm

private theorem reverse_next (i : Fin 6) : (i+1).rev + 1 = i.rev := by fin_cases i <;> rfl

private noncomputable def reversePoint (q : Fin 6 × Ico (0:ℝ) 1) : Fin 6 × Ico (0:ℝ) 1 :=
  if h : (q.2:ℝ) = 0 then (q.1.rev,0)
  else ((q.1+1).rev,⟨1-q.2,by
    have pos : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.property.1 (Ne.symm h)
    exact ⟨(sub_pos.mpr q.2.property.2).le,sub_lt_self 1 pos⟩⟩)

private theorem reversePoint_involutive : Function.Involutive reversePoint := by
  rintro ⟨i,s⟩
  by_cases h : (s:ℝ)=0
  · have eq : s=0 := Subtype.ext h
    subst s
    simp [reversePoint]
  · have ne : 1-(s:ℝ)≠0 := (sub_pos.mpr s.property.2).ne'
    apply Prod.ext
    · have j : (((i+1).rev+1).rev : Fin 6)=i := by rw [reverse_next,Fin.rev_rev]
      simpa [reversePoint,h,ne] using! j
    · apply Subtype.ext; simp [reversePoint,h,ne]

private theorem polygon_reverse_injective (v : Fin 6 → Space)
    (emb : Function.Injective (polygonMap v)) :
    Function.Injective (polygonMap (fun i => v i.rev)) := by
  have e (q : Fin 6 × Ico (0:ℝ) 1) :
      polygonMap (fun i => v i.rev) q = polygonMap v (reversePoint q) := by
    by_cases h : (q.2:ℝ)=0
    · simp [polygonMap,reversePoint,h,edge]
    · simp only [polygonMap,reversePoint,dif_neg h,reverse_next]
      exact (revEdge _ _ _).symm
  intro x y eq
  exact reversePoint_involutive.injective (emb ((e x).symm.trans (eq.trans (e y))))

theorem trexagon_of_reversed_source {K : AnalyticKnot}
    (h : HasTrefoilHexagon (reverseSource K)) : HasTrefoilHexagon K := by
  obtain ⟨u,asc,bounds,emb,m,iso⟩ := h
  let t (i : Fin 6) := -u i.rev
  have ord : StrictMono t := fun i j lt => neg_lt_neg (asc (Fin.rev_lt_rev.mpr lt))
  have span : t 5<t 0+1 := by
    change -u 0 < -u 5 + 1
    linarith [(bounds 0).1,(bounds 5).2]
  let verts := (reverseSource K).curve ∘ u
  have src : K.curve ∘ t = fun i => verts i.rev := rfl
  have map : range (polygonMap (fun i => verts i.rev)) = range (polygonMap verts) := by
    have ix (i : Fin 6) : -i + 5 = i.rev := by fin_cases i <;> decide
    calc
      _ = range (polygonMap (fun i => (fun j => verts (j+5)) (-i))) := by simp_rw [ix]
      _ = range (polygonMap verts) := (polygon_range_reverse _).trans (polygon_range_rotate _ _)
  apply hexagon_of_cyclic_source_order K t ord span _ m
  · rw [src,map]; exact iso
  · rw [src]; exact polygon_reverse_injective _ emb

theorem private_loops_split_from_last {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K) :
    SphereSeparated (closedArc K r b) (closedArc K a l) := by
  have noRev : ¬HasTrefoilHexagon (reverseSource K) :=
    fun h => noHexagon (trexagon_of_reversed_source h)
  simpa only [reverse_closedArc] using!
    (private_loops_split_of_no_trexagon (reversed_private_cut cut) noRev)

theorem protected_replacements_split_from_last {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) (noHexagon : ¬HasTrefoilHexagon K)
    {B C S' T' : Set Space} (bC : IsCompact B) (cC : IsCompact C)
    (moving : S' ⊆ closedArc K r b ∪ B) (stationary : T' ⊆ closedArc K a l ∪ C)
    (early : Disjoint (AlignedCut.sweep (K.curve b) B) (closedArc K a l ∪ C))
    (late : Disjoint (AlignedCut.sweep (K.curve b) (closedArc K r b)) C)
    (sc : IsCompact S') (tc : IsCompact T') (sn : S'.Nonempty) (apart : Disjoint S' T') :
    SphereSeparated S' T' := by
  have noRev : ¬HasTrefoilHexagon (reverseSource K) := fun h => noHexagon (trexagon_of_reversed_source h)
  have moveR := moving
  have statR := stationary
  rw [←reverse_closedArc K r b] at moveR
  rw [←reverse_closedArc K a l] at statR
  apply protected_replacements_split (reversed_private_cut cut) noRev bC cC moveR statR
  · rw [reverse_closedArc]
    simpa only [reverseSource,neg_neg] using! early
  · rw [reverse_closedArc]
    simpa only [reverseSource,neg_neg] using! late
  · exact sc
  · exact tc
  · exact sn
  · exact apart

end
end Trefoil.OneHole.Extraction
