import TrexagonCompat
import EndpointBall

namespace Trefoil.EndpointBall
open Set Filter Metric OneHole OneHole.Extraction
open scoped Topology RealInnerProductSpace
noncomputable section

private theorem trim_start_at_base_or_simple (K : AnalyticKnot) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (hp : 0<η) :
    ∃ bound>a, ∀ s∈Ioo a bound, ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<s ∧ s<p.2 ∧ (∀ t∈Icc s p.2, dist (K.curve s) (K.curve p.1) ≤ dist (K.curve t) (K.curve p.1)) ∧ (p=(a,b) ∨ simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve a) η, J x=x) ∧
          (∀ t∈Icc s p.2,J (K.curve t)=K.curve t) ∧
          (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve p.2) (K.curve p.1) t)=edge (K.curve p.2) (K.curve p.1) t) ∧
          J '' (K.curve '' Icc p.1 s)=edge (K.curve p.1) (K.curve s) '' Icc 0 1) := by
  obtain ⟨d,dp,trim⟩ := uniform_trim_at_start_of_local_clearance K ab span hp
  let hits := {x ∈ Icc a b | ∃ v : ℝ, K.curve x=K.curve b+v • (K.curve a-K.curve b)} \ {a}
  have closed : IsClosed hits := ((finite_line_hits K (K.curve b) (K.curve a-K.curve b) a b).diff (t:={a})).isClosed
  have off : a ∉ hits := fun h => h.2 (mem_singleton a)
  obtain ⟨r,rp,avoid⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds off)
  refine ⟨min d (min b (a+r)),lt_min dp (lt_min ab (lt_add_of_pos_right _ rp)),?_⟩
  intro s hs
  filter_upwards [trim s ⟨hs.1,hs.2.trans_le (min_le_left ..)⟩] with p ker
  refine ⟨ker.1,ker.2.1,ker.2.2.1,?_⟩
  rintro (rfl|simple)
  · apply ker.2.2.2
    apply disjoint_left.mpr
    rintro _ ⟨v,_,rfl⟩ ⟨u,hu,hit⟩
    have sb : s<b := hs.2.trans_le ((min_le_right ..).trans (min_le_left ..))
    have sr : s<a+r := hs.2.trans_le ((min_le_right ..).trans (min_le_right ..))
    have near : u∈ball a r := by rw [Real.ball_eq_Ioo]; constructor <;> linarith [hu.1,hu.2]
    exact avoid near ⟨⟨⟨hu.1.le,hu.2.trans sb.le⟩,v,by rw [hit]; unfold edge; module⟩,
      fun eq => hu.1.ne (mem_singleton_iff.mp eq).symm⟩
  · exact ker.2.2.2 (simple.mono_right (image_mono (show Ioc p.1 s ⊆ Icc p.1 p.2 from fun _ h => ⟨h.1.le,h.2.trans ker.2.1.le⟩)))

private theorem trim_end_at_base_or_simple (K : AnalyticKnot) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (hp : 0<η) :
    ∃ bound<b, ∀ f∈Ioo bound b, ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<f ∧ f<p.2 ∧ (∀ t∈Icc p.1 f, dist (K.curve f) (K.curve p.2) ≤ dist (K.curve t) (K.curve p.2)) ∧ (p=(a,b) ∨ simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve b) η, J x=x) ∧
          (∀ t∈Icc p.1 f,J (K.curve t)=K.curve t) ∧
          (∀ t∈Icc (0:ℝ) 1,J (edge (K.curve p.2) (K.curve p.1) t)=edge (K.curve p.2) (K.curve p.1) t) ∧
          J '' (K.curve '' Icc f p.2)=edge (K.curve f) (K.curve p.2) '' Icc 0 1) := by
  obtain ⟨u,bu,trim⟩ := trim_start_at_base_or_simple (reverseSource K) (neg_lt_neg ab) (by linarith) hp
  refine ⟨-u,by linarith,?_⟩
  intro f hf
  have negf : -f ∈ Ioo (-b) u := ⟨by linarith [hf.2],by linarith [hf.1]⟩
  let rev (p : ℝ × ℝ) := (-p.2,-p.1)
  have cr : Continuous rev := continuous_snd.neg.prodMk continuous_fst.neg
  filter_upwards [(cr.continuousAt (x:=(a,b))) (trim _ negf)] with p good
  rcases good with ⟨lo,hi,safe,works⟩
  change -p.2 < -f at lo
  change -f < -p.1 at hi
  refine ⟨by linarith,by linarith,?_,?_⟩
  · intro t ht
    have h := safe (-t) ⟨by change -f ≤ -t; linarith [ht.2],by change -t ≤ -p.1; linarith [ht.1]⟩
    simpa [reverseSource,rev] using! h
  intro simple
  obtain ⟨J,outside,stay,closing,img⟩ := works (simple.elim (fun h => Or.inl (h ▸ rfl)) (fun h => Or.inr (reverseSimple K h)))
  refine ⟨J,by simpa [reverseSource] using! outside,?_,?_,?_⟩
  · intro t ht
    have h := stay (-t) ⟨by change -f≤ -t; linarith [ht.2],by change -t≤ -p.1; linarith [ht.1]⟩
    simpa [reverseSource] using! h
  · intro t ht
    have h := closing (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    simpa [reverseSource,rev,revEdge] using! h
  · change J '' ((reverseSource K).curve '' Icc (-p.2) (-f)) = edge ((reverseSource K).curve (-p.2)) ((reverseSource K).curve (-f)) '' Icc 0 1 at img
    rw [revArc] at img
    simpa only [reverseSource,neg_neg,revClosedSegment (K.curve p.2) (K.curve f)] using! img

theorem two_end_trim_at_base_or_simple (K : AnalyticKnot) (np : ¬LiesInPlane K) {a b η : ℝ} (ab : a<b)
    (span : b<a+1) (pos : 0<η) (balls : Disjoint (ball (K.curve a) η) (ball (K.curve b) η)) :
    ∃ s f, a<s ∧ s<f ∧ f<b ∧
      LinearIndependent ℝ ![K.curve a-K.curve b,K.curve s-K.curve b,K.curve f-K.curve b] ∧
      K.curve s∈ball (K.curve a) η ∧ K.curve f∈ball (K.curve b) η ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (a,b),
      p.1<s ∧ f<p.2 ∧
      (∀ t∈Icc s f, dist (K.curve s) (K.curve p.1)≤dist (K.curve t) (K.curve p.1)) ∧
      (∀ t∈Icc s f, dist (K.curve f) (K.curve p.2)≤dist (K.curve t) (K.curve p.2)) ∧
      (p=(a,b) ∨ simpleClosure K p.1 p.2 →
        ∃ J : Space ≃ₜ Space,
          (∀ x∉ball (K.curve a) η ∪ ball (K.curve b) η, J x=x) ∧
          J '' closedArc K p.1 p.2=trimmedLoop K p.1 s f p.2 ∧
          ∀ u ∈ Icc (0:ℝ) 1, J (edge (K.curve p.2) (K.curve p.1) u)=edge (K.curve p.2) (K.curve p.1) u) := by
  obtain ⟨c,ac,start⟩ := trim_start_at_base_or_simple K ab span pos
  obtain ⟨d,db,finish⟩ := trim_end_at_base_or_simple K ab span pos
  let mid := (a+b)/2
  have am : a<mid := by dsimp [mid]; linarith
  have mb : mid<b := by dsimp [mid]; linarith
  have cf := (K.analytic.contDiff (n:=1)).continuous
  have near := (cf.continuousAt (x:=a)).preimage_mem_nhds (Metric.ball_mem_nhds (K.curve a) pos)
  obtain ⟨ε,ep,inside⟩ := Metric.mem_nhds_iff.mp near
  have nearB := (cf.continuousAt (x:=b)).preimage_mem_nhds (Metric.ball_mem_nhds (K.curve b) pos)
  obtain ⟨ε',ep',insideB⟩ := Metric.mem_nhds_iff.mp nearB
  obtain ⟨s,⟨as',su⟩,f,⟨fl,fb⟩,basis⟩ := choose_frames K np (K.curve a) (K.curve b)
    (curve_distinct_short K ab span).symm (lt_min (lt_min ac am) (show a<a+ε by linarith))
    (max_lt (max_lt db mb) (show b-ε'<b by linarith))
  have low := (max_lt_iff.mp fl).1
  have fNear : K.curve f∈ball (K.curve b) η := insideB (show f∈ball b ε' by
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr fb)]; linarith [(max_lt_iff.mp fl).2])
  have sc := (lt_min_iff.mp (lt_min_iff.mp su).1).1
  have sm := (lt_min_iff.mp (lt_min_iff.mp su).1).2
  have sNear : K.curve s∈ball (K.curve a) η := inside (show s∈ball a ε by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr as')]; linarith [(lt_min_iff.mp su).2])
  have df := (max_lt_iff.mp low).1
  have sf := sm.trans (max_lt_iff.mp low).2
  refine ⟨s,f,as',sf,fb,basis,sNear,fNear,?_⟩
  have firstNear := (continuous_fst.continuousAt (x:=(a,b))).preimage_mem_nhds near
  filter_upwards [start _ ⟨as',sc⟩,finish _ ⟨df,fb⟩,firstNear] with p left right close
  obtain ⟨ps,_,radA,left⟩ := left
  obtain ⟨_,fp,radB,right⟩ := right
  refine ⟨ps,fp,fun t ht => radA t ⟨ht.1,ht.2.trans fp.le⟩,fun t ht => radB t ⟨ps.le.trans ht.1,ht.2⟩,?_⟩
  intro simple
  obtain ⟨H,hext,htail,hclose,hs⟩ := left simple
  obtain ⟨J,jext,jtail,jclose,jf⟩ := right simple
  let chord (x y : ℝ) := edge (K.curve x) (K.curve y) '' Icc (0:ℝ) 1
  have imgFix (F : Space ≃ₜ Space) (U : Set Space) (h : ∀ x∈U,F x=x) : F '' U=U := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; rwa [h y hy]
    · intro hx; exact ⟨x,hx,h x hx⟩
  have keepchord : J '' chord p.1 s=chord p.1 s := imgFix _ _ (by
    rintro _ ⟨u,hu,rfl⟩
    apply jext
    apply Set.disjoint_left.mp balls
    exact (convex_ball (K.curve a) η) close sNear (sub_nonneg.mpr hu.2) hu.1 (by ring))
  have Htail : H '' (K.curve '' Icc s p.2)=K.curve '' Icc s p.2 := imgFix _ _ (by
    rintro _ ⟨t,ht,rfl⟩; exact htail _ ht)
  have core : J '' (K.curve '' Icc s f)=K.curve '' Icc s f := imgFix _ _ (by
    rintro _ ⟨t,ht,rfl⟩; exact jtail _ ⟨ps.le.trans ht.1,ht.2⟩)
  have HC : H '' chord p.2 p.1=chord p.2 p.1 := imgFix _ _ (by rintro _ ⟨t,ht,rfl⟩; exact hclose _ ht)
  have JC : J '' chord p.2 p.1=chord p.2 p.1 := imgFix _ _ (by rintro _ ⟨t,ht,rfl⟩; exact jclose _ ht)
  refine ⟨H.trans J,?_,?_,fun u hu => (congrArg J (hclose u hu)).trans (jclose u hu)⟩
  · intro x hx
    change J (H x)=x
    rw [hext _ (fun h => hx (Or.inl h)),jext _ (fun h => hx (Or.inr h))]
  · change (fun x => J (H x)) '' (K.curve '' Icc p.1 p.2 ∪ chord p.2 p.1)=_
    rw [←image_image (f:=H) (g:=J),←Icc_union_Icc_eq_Icc ps.le (sf.le.trans fp.le)]
    simp only [image_union,hs,Htail,HC,JC]
    change (J '' chord p.1 s ∪ J '' (K.curve '' Icc s p.2)) ∪ chord p.2 p.1=_
    rw [keepchord,←Icc_union_Icc_eq_Icc sf.le fp.le]
    simp only [image_union,core,jf]
    exact congrArg (· ∪ chord p.2 p.1) (union_assoc _ _ _).symm

end
end Trefoil.EndpointBall
