import TrexagonCompat
import StraightResolutions

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology
noncomputable section

noncomputable def crossingView (N : Space →L[ℝ] ℝ) (c : ℝ) (V x : Space) :=
  x-((N x-c)/N V) • V

noncomputable def liftedEdge (v : Fin 6 → Space) (V : Space) (h : ℝ) (i : Fin 6) (s : ℝ) :=
  let w := Function.update v 5 (v 5+h • V)
  edge (w i) (w (i+1)) s

private theorem view_along (N : Space →L[ℝ] ℝ) (c : ℝ) {V : Space} (nz : N V≠0)
    (x : Space) (h : ℝ) : crossingView N c V (x+h • V)=crossingView N c V x := by
  have coeff : (N x+h*N V-c)/N V=(N x-c)/N V+h := by field_simp <;> ring
  simp only [crossingView,map_add,map_smul,smul_eq_mul,coeff,add_smul]; abel

theorem shared_resolution_shadow (v : Fin 6 → Space) (N : Space →L[ℝ] ℝ) (c : ℝ) (V : Space)
    (nz : N V≠0) (h : ℝ) (i : Fin 6) (s : ℝ) :
    crossingView N c V (liftedEdge v V h i s)=crossingView N c V (edge (v i) (v (i+1)) s) := by
  let a (j : Fin 6) : ℝ := if j=5 then h else 0
  have upd (j : Fin 6) : Function.update v 5 (v 5+h • V) j=v j+a j • V := by
    by_cases e : j=5
    · subst j; simp [a]
    · simp [a,e,Function.update_of_ne e]
  have form : liftedEdge v V h i s=edge (v i) (v (i+1)) s+((1-s)*a i+s*a (i+1)) • V := by
    dsimp only [liftedEdge,edge]; rw [upd,upd]; module
  rw [form,view_along N c nz]

theorem preserve_other_crossings (v : Fin 6 → Space) (N : Space →L[ℝ] ℝ) (c : ℝ) (V : Space)
    (i j : Fin 6) (clear : Disjoint (seg (v i) (v (i+1))) (seg (v j) (v (j+1)))) :
    ∀ᶠ h in 𝓝 (0:ℝ), ∀ s t : Time,
      crossingView N c V (edge (v i) (v (i+1)) s)=crossingView N c V (edge (v j) (v (j+1)) t) →
      0<(N (liftedEdge v V h i s)-N (liftedEdge v V h j t))*
        (N (liftedEdge v V (-h) i s)-N (liftedEdge v V (-h) j t)) := by
  let e (k : Fin 6) (s : Time) := edge (v k) (v (k+1)) s
  let cut := crossingView N c V
  have cc : Continuous cut := by change Continuous (fun x : Space => x-((N x-c)/N V) • V); fun_prop
  let gap (h : ℝ) (st : Time × Time) := N (liftedEdge v V h i st.1)-N (liftedEdge v V h j st.2)
  have ce (k) : Continuous (e k) := by dsimp [e,edge]; fun_prop
  have cv (k : Fin 6) : Continuous (fun h : ℝ => Function.update v 5 (v 5+h • V) k) := by
    by_cases eq : k=5
    · subst k; simp; fun_prop
    · simp [Function.update_of_ne eq,eq,continuous_const]
  have cg : Continuous (fun z : ℝ × (Time × Time) => gap z.1 z.2) := by
    dsimp [gap,liftedEdge,edge]; fun_prop (disch := assumption)
  let bad : Set (ℝ × (Time × Time)) := {z | cut (e i z.2.1)=cut (e j z.2.2) ∧ gap z.1 z.2*gap (-z.1) z.2≤0}
  have cl : IsClosed bad := (isClosed_eq (cc.comp ((ce i).comp (continuous_fst.comp continuous_snd)))
    (cc.comp ((ce j).comp (continuous_snd.comp continuous_snd)))).inter
      (isClosed_le (cg.mul (cg.comp (continuous_fst.neg.prodMk continuous_snd))) continuous_const)
  have base (k : Fin 6) (s : Time) : liftedEdge v V 0 k s=e k s := by simp [liftedEdge,e]
  have clean : (0:ℝ)∉Prod.fst '' bad := by
    rintro ⟨⟨h,s,t⟩,hb,eq⟩
    change h=0 at eq; subst h
    obtain ⟨proj,order⟩ := hb
    change cut (e i s)=cut (e j t) at proj
    change gap 0 (s,t)*gap (-0) (s,t)≤0 at order
    have ne : N (e i s)≠N (e j t) := by
      intro heights
      change e i s-((N (e i s)-c)/N V) • V=e j t-((N (e j t)-c)/N V) • V at proj
      rw [heights] at proj
      have same : e i s=e j t := by linear_combination (norm := abel) proj
      exact Set.disjoint_left.mp clear ⟨s,rfl⟩ ⟨t,same.symm⟩
    dsimp only [gap] at order
    simp only [neg_zero,base] at order
    exact (not_le_of_gt (mul_self_pos.mpr (sub_ne_zero.mpr ne))) order
  have nb := (isClosedMap_fst_of_compactSpace _ cl).isOpen_compl.mem_nhds clean
  filter_upwards [nb] with h ok s t same
  exact lt_of_not_ge (fun z => ok ⟨(h,s,t),⟨same,z⟩,rfl⟩)

theorem active_height_switch (A B L R P V : Space) (N : Space →L[ℝ] ℝ) (c : ℝ)
    (nz : N V≠0) (flat : N P=c) {u w : ℝ} (cross : P=edge L R u) (ret : P=edge A B w) (h : ℝ) :
    crossingView N c V (edge A (B+h • V) w)=P ∧
    (N (edge A (B+h • V) w)-N (edge L R u))/N V=w*h := by
  have eq : edge A (B+h • V) w=P+(w*h) • V := by rw [ret]; unfold edge; module
  rw [eq,view_along N c nz,←cross]
  exact ⟨by simp [crossingView,flat],by simp [nz]⟩

noncomputable def OnlyActiveSwitch (v : Fin 6 → Space) (N : Space →L[ℝ] ℝ) (c : ℝ) (V : Space) (k : Fin 6) (h : ℝ) : Prop :=
  ∀ i j : Fin 6, i≠j → i+1≠j → j+1≠i → (i,j)≠(k,5) → (i,j)≠(5,k) →
    ∀ s t : Time, crossingView N c V (edge (v i) (v (i+1)) s)=crossingView N c V (edge (v j) (v (j+1)) t) →
      0<(N (liftedEdge v V h i s)-N (liftedEdge v V h j t))*(N (liftedEdge v V (-h) i s)-N (liftedEdge v V (-h) j t))

theorem only_active_switch_near (v : Fin 6 → Space) (N : Space →L[ℝ] ℝ) (c : ℝ) (V : Space)
    (k : Fin 6) (clear : OtherEdgesDisjoint v k) : ∀ᶠ h in 𝓝 (0:ℝ), OnlyActiveSwitch v N c V k h := by
  have each (i j : Fin 6) : ∀ᶠ h in 𝓝 (0:ℝ), i≠j → i+1≠j → j+1≠i → (i,j)≠(k,5) → (i,j)≠(5,k) →
      ∀ s t : Time, crossingView N c V (edge (v i) (v (i+1)) s)=crossingView N c V (edge (v j) (v (j+1)) t) →
        0<(N (liftedEdge v V h i s)-N (liftedEdge v V h j t))*(N (liftedEdge v V (-h) i s)-N (liftedEdge v V (-h) j t)) := by
    by_cases use : i≠j ∧ i+1≠j ∧ j+1≠i ∧ (i,j)≠(k,5) ∧ (i,j)≠(5,k)
    · exact (preserve_other_crossings v N c V i j (clear i j use.1 use.2.1 use.2.2.1 use.2.2.2.1 use.2.2.2.2)).mono
        (fun _ order _ _ _ _ _ => order)
    · exact .of_forall (fun _ a b c d e => (use ⟨a,b,c,d,e⟩).elim)
  exact Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (each i))

noncomputable def MarkedSwitch (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) (P : Space) (G : GoodCut K) (h : ℝ) : Prop :=
  let v := K.curve ∘ t
  let V := deriv K.curve (t 5)
  let B := v 5
  (∀ i s, crossingView G.normal G.level V (liftedEdge v V h i s)=
    crossingView G.normal G.level V (liftedEdge v V (-h) i s)) ∧
  Function.Injective (polygonMap (Function.update v 5 (B+h • V))) ∧
  Function.Injective (polygonMap (Function.update v 5 (B+(-h) • V))) ∧
  ∃ (k : Fin 6) (u w : ℝ), (k=2 ∨ k=3) ∧ t k=l ∧ t (k+1)=r ∧
    u∈Ioo (0:ℝ) 1 ∧ w∈Ioo (0:ℝ) 1 ∧ P=edge (K.curve l) (K.curve r) u ∧ P=edge (v 0) B w ∧
    OnlyActiveSwitch v G.normal G.level V k h ∧
    ∀ e∈({h,-h} : Set ℝ), crossingView G.normal G.level V (edge (v 0) (B+e • V) w)=P ∧
      (G.normal (edge (v 0) (B+e • V) w)-G.normal (edge (K.curve l) (K.curve r) u))/G.normal V=w*e

theorem marked_switch_of_good_cut {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ (t : Fin 6 → ℝ) (P : Space) (h : ℝ), t 0=a ∧ t 5=b ∧ SmoothedCase K t l r P ∧
      StraightPair K t l r h ∧ MarkedSwitch K t l r P G h := by
  obtain ⟨t,P,first,last,hit,smooth,wall,⟨k,ki,kl,kr,clear⟩,family⟩ :=
    smoothed_resolutions_with_neighborhood np pair G ha hr hb
  obtain ⟨u,hu,w,hw,cut,ret⟩ := hit
  have e := congrArg G.normal (cut.symm.trans ret)
  simp only [edge,map_add,map_smul,smul_eq_mul,ha,hb,hr] at e
  have zz : (1-u)*(G.normal (K.curve l)-G.level)=0 := by linear_combination e
  have hl := sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left (sub_pos.mpr hu.2).ne')
  let v := K.curve ∘ t
  let V := deriv K.curve (t 5)
  have base : G.normal (v 5)=G.level := by simpa [v,last] using! hb
  have nz : G.normal V≠0 := G.transverse (t 5) base
  have pp : G.normal P=G.level := by rw [ret]; simp [edge,ha,hb]; ring
  have cp : Continuous (fun e : ℝ => v 5+e • V) := by fun_prop
  have nearWall := cp.continuousAt (x:=0)
  have emb : ∀ᶠ h in 𝓝 (0:ℝ), h≠0 → Function.Injective (polygonMap (Function.update v 5 (v 5+h • V))) := by
    have tend : Tendsto (fun e : ℝ => v 5+e • V) (𝓝 0) (𝓝 (v 5)) := by simpa using! nearWall.tendsto
    filter_upwards [tend.eventually wall] with h good nonzero
    apply good; simp [base,nonzero,nz]
  have matchK := source_matches_straight G (by rwa [first]) (by rwa [last]) hl hr wall family
  have near := Metric.eventually_nhds_iff.mp ((family.and matchK).and (emb.and (only_active_switch_near v G.normal G.level V k clear)))
  obtain ⟨δ,hδ,all⟩ := near
  let h := δ/2
  have hp : 0<h := half_pos hδ
  have lt : h<δ := half_lt_self hδ
  have pos := all (y:=h) (by simpa [Real.dist_eq,abs_of_pos hp] using! lt)
  have neg := all (y:=-h) (by simpa [Real.dist_eq,abs_of_pos hp] using! lt)
  have hn := (neg_lt_zero.mpr hp).ne
  refine ⟨t,P,h,first,last,smooth,⟨hp,pos.1.1 hp.ne',neg.1.1 hn,pos.1.2 hp.ne',neg.1.2 hn⟩,?_⟩
  refine ⟨fun i s => (shared_resolution_shadow v G.normal G.level V nz h i s).trans
    (shared_resolution_shadow v G.normal G.level V nz (-h) i s).symm,
    pos.2.1 hp.ne',neg.2.1 hn,k,u,w,ki,kl,kr,hu,hw,cut,?_,pos.2.2,?_⟩
  · simpa [v,first,last] using! ret
  · intro e _
    exact active_height_switch _ _ _ _ _ V G.normal G.level nz pp cut (by simpa [v,first,last] using! ret) e

noncomputable def MarkedPairIdentification : Prop :=
  ∀ (K : AnalyticKnot) (t : Fin 6 → ℝ) (l r : ℝ) (P : Space) (G : GoodCut K) (h : ℝ),
    NonsplitQuad K (t 0) l r (t 5) → SmoothedCase K t l r P → StraightPair K t l r h →
    MarkedSwitch K t l r P G h → ∃ m, AmbientIsotopic (straightTrace K t h) (torusTrefoil m) ∨
      AmbientIsotopic (straightTrace K t (-h)) (torusTrefoil m)

theorem main_from_transfer_and_marked_pair (transfer : SmoothingTransfer) (identify : MarkedPairIdentification) :
    MainClaim := by
  intro K knotted
  obtain ⟨E⟩ := ordinary_event K knotted
  rcases transfer K knotted E with original|done
  · obtain ⟨a,l,r,b,G,quad,ha,hr,hb⟩ := good_quad_selection K E knotted original
    obtain ⟨t,P,h,first,last,smooth,pair,switch⟩ :=
      marked_switch_of_good_cut (nonplanar_of_knotted K knotted) quad G ha hr hb
    obtain ⟨m,knot⟩ := identify K t l r P G h (by rwa [first,last]) smooth pair switch
    exact inscribed_trefoil_of_straight_pair pair knot
  · exact done

end
end Trefoil.OneHole.Extraction
