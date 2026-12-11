import TrexagonCompat
import ResolvedHexagon
import SmoothedDiskPiercing

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

private abbrev Turns (X Y Z : Space) := LinearIndependent ℝ ![X-Y,Z-Y]

private theorem turns_at_end {N : Space →L[ℝ] ℝ} {X Y Z : Space} {level : ℝ}
    (hx : N X=level) (hy : N Y=level) (hz : N Z≠level) (ne : X≠Y) : Turns X Y Z := by
  apply Fintype.linearIndependent_iff.mpr
  intro k eq i
  simp only [Fin.sum_univ_two] at eq
  change k 0 • (X-Y)+k 1 • (Z-Y)=0 at eq
  have test := congrArg N eq
  simp only [map_add,map_smul,map_sub,hx,hy,sub_self,smul_zero,zero_add,map_zero,smul_eq_mul,mul_zero] at test
  have b := (mul_eq_zero.mp test).resolve_right (sub_ne_zero.mpr hz)
  rw [b,zero_smul,add_zero] at eq
  fin_cases i
  · exact (smul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne)
  · exact b

private theorem turn_cycle {X Y Z : Space} (h : Turns X Y Z) : Turns Y Z X := by
  apply Fintype.linearIndependent_iff.mpr; intro k eq i
  simp only [Fin.sum_univ_two] at eq
  change k 0 • (Y-Z)+k 1 • (X-Z)=0 at eq
  have line : k 1 • (X-Y) + (-(k 0+k 1)) • (Z-Y)=0 := by
    calc
      _ = k 0 • (Y-Z)+k 1 • (X-Z) := by module
      _ = 0 := eq
  have both := Fintype.linearIndependent_iff.mp h ![k 1,-(k 0+k 1)] (by simpa [Fin.sum_univ_two] using! line)
  have a : k 1=0 := both 0
  have b : -(k 0+k 1)=0 := both 1
  fin_cases i
  · change k 0=0; linarith
  · exact a

private theorem off_seg {X Y Z : Space} (h : Turns X Y Z) : X∉seg Y Z := by
  rintro ⟨u,hu⟩
  have eq : (1:ℝ) • (X-Y)+(-(u:ℝ)) • (Z-Y)=0 := by rw [←hu]; unfold edge; module
  have v := Fintype.linearIndependent_iff.mp h ![1,-(u:ℝ)] (by simpa [Fin.sum_univ_two] using! eq) 0
  norm_num at v

private theorem reverse_seg (X Y : Space) : seg X Y=seg Y X := by
  have inc (U V : Space) : seg U V ⊆ seg V U := by
    rintro y ⟨s,rfl⟩
    refine ⟨⟨1-(s:ℝ),by constructor <;> linarith [s.property.1,s.property.2]⟩,?_⟩
    change edge V U (1-(s:ℝ))=edge U V s
    unfold edge; module
  exact Subset.antisymm (inc X Y) (inc Y X)

private theorem misses_flat {N : Space →L[ℝ] ℝ} {A E L R : Space} {c : ℝ}
    (a : N A=c) (e : N E≠c) (l : N L=c) (r : N R=c) (outside : A∉seg L R) :
    Disjoint (seg A E) (seg L R) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,hit⟩
  change edge L R t=edge A E s at hit
  have test := congrArg N hit
  simp only [edge,map_add,map_smul,smul_eq_mul,l,r,a] at test
  have zero : (s:ℝ)*(N E-c)=0 := by linear_combination -test
  have atA := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr e)
  apply outside
  exact ⟨t,by simpa [atA,edge] using! hit⟩

private theorem first_sub (A E L : Space) : seg A E ⊆ triangleRim A E L := fun _ h => Or.inl (Or.inl h)
private theorem last_sub (A E L : Space) : seg E L ⊆ triangleRim A E L := fun _ h => Or.inr h
private theorem mid_sub (A E L : Space) : seg A L ⊆ triangleRim A E L := fun _ h => Or.inl (Or.inr h)

noncomputable def OffPlaneResolution (v : Fin 6 → Space) (N : Space →L[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 (v 5), N y≠c → Function.Injective (polygonMap (Function.update v 5 y))

private theorem off_plane_resolution {v : Fin 6 → Space} (i j : Fin 6) (i5 : i≠5) (j5 : j≠5)
    (N : Space →L[ℝ] ℝ) (c : ℝ) (first : N (v 0)=c) (left : N (v i)=c) (right : N (v j)=c)
    (outside : v 0∉seg (v i) (v j))
    (near : ∀ᶠ w in 𝓝 v, Disjoint (seg (w i) (w j)) (seg (w 5) (w 0)) → Function.Injective (polygonMap w)) :
    OffPlaneResolution v N c := by
  let put (y : Space) := Function.update v 5 y
  have cput : Continuous put := by
    apply continuous_pi; intro k
    by_cases eq : k=5
    · subst k; simpa [put] using! (continuous_id : Continuous (id : Space → Space))
    · simp [put,Function.update_of_ne eq,eq,continuous_const]
  have orig : put (v 5)=v := Function.update_eq_self _ _
  rw [←orig] at near
  filter_upwards [(cput.tendsto (v 5)).eventually near] with y emb ny
  apply emb
  change Disjoint (seg (Function.update v 5 y i) (Function.update v 5 y j))
    (seg (Function.update v 5 y 5) (Function.update v 5 y 0))
  simp only [Function.update_self,Function.update_of_ne i5,Function.update_of_ne j5,
    Function.update_of_ne (show (0:Fin 6)≠5 by decide)]
  rw [reverse_seg y]
  exact (misses_flat first ny left right outside).symm

noncomputable def OtherEdgesDisjoint (v : Fin 6 → Space) (k : Fin 6) : Prop :=
  ∀ i j : Fin 6, i≠j → i+1≠j → j+1≠i → (i,j)≠(k,5) → (i,j)≠(5,k) →
    Disjoint (seg (v i) (v (i+1))) (seg (v j) (v (j+1)))

theorem curved_hexagon_embedded_near_isolated (p : Fin 4 → Space) (E F : Space) (N : Space →L[ℝ] ℝ) (c : ℝ)
    (base : ∀ i, N (p i)=c) (e : N E≠c) (f : N F≠c)
    (triples : ∀ i j k, i≠j → i≠k → j≠k → Turns (p i) (p j) (p k))
    (rims : Disjoint (triangleRim (p 0) E (p 1)) (triangleRim (p 3) (p 2) F)) :
    OtherEdgesDisjoint (![p 0,E,p 1,p 2,F,p 3] : Fin 6 → Space) 2 ∧
    (∀ᶠ w in 𝓝 (![p 0,E,p 1,p 2,F,p 3] : Fin 6 → Space),
      Disjoint (seg (w 2) (w 3)) (seg (w 5) (w 0)) → Function.Injective (polygonMap w)) := by
  have ne (i j : Fin 4) (diff : i≠j) : p i≠p j := by
    have extra : ∃ k : Fin 4, i≠k ∧ j≠k := by revert i j; decide
    obtain ⟨k,ik,jk⟩ := extra
    exact sub_ne_zero.mp ((triples i j k diff ik jk).ne_zero 0)
  let v : Fin 6 → Space := ![p 0,E,p 1,p 2,F,p 3]
  have bend (i : Fin 6) : Turns (v i) (v (i+1)) (v (i+1+1)) := by
    fin_cases i
    · exact turn_cycle (turns_at_end (base 1) (base 0) e (ne 1 0 (by decide)))
    · exact turn_cycle (turn_cycle (turns_at_end (base 1) (base 2) e (ne 1 2 (by decide))))
    · exact turns_at_end (base 1) (base 2) f (ne 1 2 (by decide))
    · exact turn_cycle (turns_at_end (base 3) (base 2) f (ne 3 2 (by decide)))
    · exact turn_cycle (turn_cycle (turns_at_end (base 3) (base 0) f (ne 3 0 (by decide))))
    · exact turns_at_end (base 3) (base 0) e (ne 3 0 (by decide))
  let edgeSet (i : Fin 6) := seg (v i) (v (i+1))
  have d02 : Disjoint (edgeSet 0) (edgeSet 2) := misses_flat (base 0) e (base 1) (base 2)
    (off_seg (triples 0 1 2 (by decide) (by decide) (by decide)))
  have d15 : Disjoint (edgeSet 1) (edgeSet 5) := by
    change Disjoint (seg E (p 1)) (seg (p 3) (p 0))
    rw [reverse_seg E]
    exact misses_flat (base 1) e (base 3) (base 0) (off_seg (triples 1 3 0 (by decide) (by decide) (by decide)))
  have d24 : Disjoint (edgeSet 2) (edgeSet 4) := by
    change Disjoint (seg (p 1) (p 2)) (seg F (p 3))
    rw [reverse_seg F]
    exact (misses_flat (base 3) f (base 1) (base 2) (off_seg (triples 3 1 2 (by decide) (by decide) (by decide)))).symm
  have d35 : Disjoint (edgeSet 3) (edgeSet 5) := misses_flat (base 2) f (base 3) (base 0)
    (off_seg (triples 2 3 0 (by decide) (by decide) (by decide)))
  have left0 : edgeSet 0 ⊆ triangleRim (p 0) E (p 1) := first_sub _ _ _
  have left1 : edgeSet 1 ⊆ triangleRim (p 0) E (p 1) := last_sub _ _ _
  have right3 : edgeSet 3 ⊆ triangleRim (p 3) (p 2) F := last_sub _ _ _
  have right4 : edgeSet 4 ⊆ triangleRim (p 3) (p 2) F := by
    change seg F (p 3) ⊆ _; rw [reverse_seg F]; exact mid_sub _ _ _
  have d03 := rims.mono left0 right3
  have d04 := rims.mono left0 right4
  have d13 := rims.mono left1 right3
  have d14 := rims.mono left1 right4
  have clear : OtherEdgesDisjoint v 2 := by
    intro i j hij hn hr a b
    change Disjoint (edgeSet i) (edgeSet j)
    fin_cases i <;> fin_cases j <;> first
      | exact (hij (by decide)).elim
      | exact (hn (by decide)).elim
      | exact (hr (by decide)).elim
      | exact (a (by decide)).elim
      | exact (b (by decide)).elim
      | assumption
      | apply Disjoint.symm; assumption
  exact ⟨clear,embedded_near_single_crossing v 2 5 bend clear⟩

theorem curved_hexagon_embedded_near (p : Fin 4 → Space) (E F : Space) (N : Space →L[ℝ] ℝ) (c : ℝ)
    (base : ∀ i, N (p i)=c) (e : N E≠c) (f : N F≠c)
    (triples : ∀ i j k, i≠j → i≠k → j≠k → Turns (p i) (p j) (p k))
    (rims : Disjoint (triangleRim (p 0) E (p 1)) (triangleRim (p 3) (p 2) F)) :
    ∀ᶠ w in 𝓝 (![p 0,E,p 1,p 2,F,p 3] : Fin 6 → Space),
      Disjoint (seg (w 2) (w 3)) (seg (w 5) (w 0)) → Function.Injective (polygonMap w) :=
  (curved_hexagon_embedded_near_isolated p E F N c base e f triples rims).2

private theorem supported_base_triples {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    let p (i : Fin 4) := K.curve ((![a,l,r,b] : Fin 4 → ℝ) i)
    ∀ i j k : Fin 4, i≠j → i≠k → j≠k → Turns (p i) (p j) (p k) := by
  obtain ⟨al,lr,rb,short,⟨v,hv,w,hw,cross⟩,_⟩ := pair
  have height (A B : Space) (j : ℝ) : G.normal (edge A B j)=(1-j)*G.normal A+j*G.normal B := by simp [edge]
  have plane := congrArg G.normal cross
  rw [height,height,ha,hr,hb] at plane
  have hl : G.normal (K.curve l)=G.level := by
    have eq : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination plane
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hv.2.ne'))
  let times : Fin 4 → ℝ := ![a,l,r,b]
  let p (i : Fin 4) := K.curve (times i)
  have base (i) : G.normal (p i)=G.level := by fin_cases i <;> first | exact ha | exact hl | exact hr | exact hb
  have ordered : StrictMono times := by
    apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i <;> first | exact al | exact lr | exact rb
  have neq (i j : Fin 4) (ij : i≠j) : p i≠p j := by
    have small (u v : Fin 4) : times u<times v+1 :=
      (ordered.monotone (show u≤3 by omega)).trans_lt (short.trans_le
        (add_le_add_left (ordered.monotone (Fin.zero_le v)) 1))
    rcases lt_or_gt_of_ne ij with h|h
    · exact (curve_distinct_short K (ordered h) (small j i)).symm
    · exact curve_distinct_short K (ordered h) (small i j)
  have tri (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) : Turns (p i) (p j) (p k) :=
    G.noThree _ _ _ (base j) (base i) (base k) (neq _ _ ij) (neq _ _ jk.symm) (neq _ _ ik.symm)
  exact tri

set_option maxHeartbeats 1000000 in

theorem curved_resolutions_of_piercing {K : AnalyticKnot} {a l r b : ℝ}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, G.normal (K.curve s)≠G.level ∧ G.normal (K.curve f)≠G.level ∧ CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) ∧ OffPlaneResolution (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) G.normal G.level ∧ OtherEdgesDisjoint (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) 2 ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,s,l,r,f,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) x-edge (K.curve l) (K.curve r) y=z • deriv K.curve b := by
  obtain ⟨s,hs,f,hf,z,hz,single,rims,⟨ε,he,hit,ind⟩,N,nA,nE,flatdisk⟩ := curved
  have resolve := source_resolutions_at_cut pair G ha hr hb
  have tri := supported_base_triples pair G ha hr hb
  obtain ⟨al,lr,rb,short,⟨v,hv,w,hw,cross⟩,_⟩ := pair
  have height (A B : Space) (j : ℝ) : G.normal (edge A B j)=(1-j)*G.normal A+j*G.normal B := by simp [edge]
  have plane := congrArg G.normal cross
  rw [height,height,ha,hr,hb] at plane
  have hl : G.normal (K.curve l)=G.level := by
    have eq : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination plane
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hv.2.ne'))
  let times : Fin 4 → ℝ := ![a,l,r,b]
  let p (i : Fin 4) := K.curve (times i)
  have base (i) : G.normal (p i)=G.level := by fin_cases i <;> first | exact ha | exact hl | exact hr | exact hb
  have offF : G.normal (K.curve f)≠G.level := by
    intro bad
    let M := basisOfLinearIndependentOfCardEqFinrank ind
      (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
    have bv := coe_basisOfLinearIndependentOfCardEqFinrank ind
      (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
    have vanish (i : Fin 3) : G.normal (M i)=0 := by
      rw [show M i=![K.curve a-K.curve b,K.curve r-K.curve b,K.curve f-K.curve b] i from congrFun bv i]
      fin_cases i <;> simp [map_sub,ha,hr,hb,bad]
    have e := congrArg G.normal (M.sum_repr (deriv K.curve b))
    simp only [map_sum,map_smul,vanish,smul_zero,Finset.sum_const_zero] at e
    exact G.transverse b hb e.symm
  have offE : G.normal (K.curve s)≠G.level := by
    intro flat
    have eq := congrArg G.normal hit
    change G.normal (edge _ _ _)=_ at eq
    rw [height] at eq
    simp only [map_add,map_smul,smul_eq_mul,flat,ha,hb,hr] at eq
    have zero : (1-ε)*(G.normal (K.curve f)-G.level)=0 := by linear_combination -eq
    exact offF (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr he.2.ne')))
  let W (h : ℝ) (i : Fin 6) := K.curve ((![a,s,l,r,f,b+h] : Fin 6 → ℝ) i)
  have cW : Continuous W := by
    apply continuous_pi; intro i
    apply (K.analytic.contDiff (n:=1)).continuous.comp
    fin_cases i <;> dsimp <;> fun_prop
  have start : W 0=![p 0,K.curve s,p 1,p 2,K.curve f,p 3] := by
    funext i; fin_cases i <;> simp [W,p,times]
  obtain ⟨isolated,good⟩ := curved_hexagon_embedded_near_isolated p (K.curve s) (K.curve f) G.normal G.level base offE offF tri rims
  have cfg : K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)=![p 0,K.curve s,p 1,p 2,K.curve f,p 3] := by funext i; fin_cases i <;> rfl
  have wall : OffPlaneResolution (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) G.normal G.level := by
    rw [show K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)=![p 0,K.curve s,p 1,p 2,K.curve f,p 3] from by funext i; fin_cases i <;> rfl]
    apply off_plane_resolution (v:=![p 0,K.curve s,p 1,p 2,K.curve f,p 3]) 2 3 (by decide) (by decide) G.normal G.level ha hl hr
      (off_seg (X:=p 0) (Y:=p 1) (Z:=p 2) (tri 0 1 2 (by decide) (by decide) (by decide)))
    exact good
  rw [←start] at good
  have bound : ∀ᶠ h in 𝓝 (0:ℝ), f<b+h := (continuousAt_const.add continuousAt_id).eventually
    (isOpen_Ioi.mem_nhds (by simpa using! hf.2))
  have cert : CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) :=
    ⟨z,hz,single,rims,N,N (K.curve b),by simpa only [map_sub] using! mul_neg_of_pos_of_neg nA nE,
      fun y hy => sub_eq_zero.mp (by simpa only [map_sub] using! flatdisk y hy)⟩
  refine ⟨s,hs,f,hf,offE,offF,cert,wall,cfg.symm ▸ isolated,?_⟩
  filter_upwards [(cW.tendsto 0).eventually good,resolve,bound] with h stable resolved last
  intro nonzero
  obtain ⟨_,width,disj,sign⟩ := resolved nonzero
  have apart : Disjoint (seg (W h 2) (W h 3)) (seg (W h 5) (W h 0)) := by
    change Disjoint _ (seg (K.curve (b+h)) (K.curve a)); rw [reverse_seg (K.curve (b+h))]; exact disj.symm
  refine ⟨?_,width,stable apart,sign⟩
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> first | exact hs.1 | exact hs.2 | exact lr | exact hf.1 | exact last

theorem curved_resolutions_with_neighborhood {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, G.normal (K.curve s)≠G.level ∧ G.normal (K.curve f)≠G.level ∧ CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) ∧ OffPlaneResolution (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) G.normal G.level ∧ OtherEdgesDisjoint (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) 2 ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,s,l,r,f,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) x-edge (K.curve l) (K.curve r) y=z • deriv K.curve b :=
  curved_resolutions_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb curved

theorem curved_source_resolutions_with_heights {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, G.normal (K.curve s)≠G.level ∧ G.normal (K.curve f)≠G.level ∧ CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,s,l,r,f,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) x-edge (K.curve l) (K.curve r) y=z • deriv K.curve b := by
  obtain ⟨s,hs,f,hf,e,off,cert,_,_,fam⟩ := curved_resolutions_with_neighborhood np pair G ha hr hb curved
  exact ⟨s,hs,f,hf,e,off,cert,fam⟩

theorem curved_source_resolutions_embedded {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (curved : CurvedDiskPiercing K a l r b) :
    ∃ s∈Ioo a l, ∃ f∈Ioo r b, CurvedPiercingAt (K.curve ∘ (![a,s,l,r,f,b] : Fin 6 → ℝ)) ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,s,l,r,f,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ x∈Ioo (0:ℝ) 1, ∃ y∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) x-edge (K.curve l) (K.curve r) y=z • deriv K.curve b := by
  obtain ⟨s,hs,f,hf,_,_,cert,family⟩ := curved_source_resolutions_with_heights np pair G ha hr hb curved
  exact ⟨s,hs,f,hf,cert,family⟩

private theorem turn_swap {A X Y : Space} (h : Turns A X Y) : Turns Y X A := by
  apply Fintype.linearIndependent_iff.mpr; intro k eq i
  have both := Fintype.linearIndependent_iff.mp h ![k 1,k 0] (by
    simpa [Fin.sum_univ_two,add_comm] using! eq)
  fin_cases i
  · exact both 1
  · exact both 0

private theorem extend_tip {A X T Y : Space} {k : ℝ} (H : Turns A X T)
    (hit : T=edge X Y k) (pos : k≠0) : Turns A X Y := by
  apply Fintype.linearIndependent_iff.mpr; intro m eq i
  simp only [Fin.sum_univ_two] at eq
  change m 0 • (A-X)+m 1 • (Y-X)=0 at eq
  have H' : (k*m 0) • (A-X)+m 1 • (T-X)=0 := by
    calc
      _ = k • (m 0 • (A-X)+m 1 • (Y-X)) := by rw [hit]; unfold edge; module
      _ = 0 := by rw [eq,smul_zero]
  have both := Fintype.linearIndependent_iff.mp H ![k*m 0,m 1] (by simpa [Fin.sum_univ_two] using! H')
  fin_cases i
  · exact (mul_eq_zero.mp (both 0)).resolve_left pos
  · exact both 1

private theorem opposite_tents {N : Space →L[ℝ] ℝ} {A X Y L : Space} {c : ℝ}
    (a : N A=c) (l : N L=c) (diff : A≠L) (opp : (N X-c)*(N Y-c)<0) : Disjoint (seg A X) (seg Y L) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨t,hit⟩
  change edge Y L t=edge A X s at hit
  have neX := left_ne_zero_of_mul (ne_of_lt opp)
  have neY := right_ne_zero_of_mul (ne_of_lt opp)
  have h := congrArg N hit
  simp only [edge,map_add,map_smul,smul_eq_mul,a,l] at h
  have eq : (s:ℝ)*(N X-c)=(1-(t:ℝ))*(N Y-c) := by linear_combination -h
  have z : (s:ℝ)=0 := by
    by_contra nz
    have sp := lt_of_le_of_ne s.property.1 (Ne.symm nz)
    rcases mul_neg_iff.mp opp with ⟨p,n⟩|⟨n,p⟩
    · linarith only [eq,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) n.le,mul_pos sp p]
    · have hn : 0 ≤ (1-(t:ℝ))*(N Y-c) := mul_nonneg (sub_nonneg.mpr t.property.2) p.le
      exact not_lt_of_ge hn (eq ▸ mul_neg_of_pos_of_neg sp n)
  have z' : 1-(t:ℝ)=0 := (mul_eq_zero.mp (by simpa [z] using! eq.symm)).resolve_right neY
  have ht : (t:ℝ)=1 := by linarith
  exact diff (by simpa [ht,z,edge] using! hit.symm)

private theorem side_embedded_near_isolated (p : Fin 4 → Space) (X Y : Space) (N : Space →L[ℝ] ℝ) (c k : ℝ)
    (base : ∀ i, N (p i)=c) (hk : k∈Ioo (0:ℝ) 1) (opp : (N X-c)*(N Y-c)<0)
    (unique : ∀ t, N (edge X Y t)=c ↔ t=k)
    (triples : ∀ i j h, i≠j → i≠h → j≠h → Turns (p i) (p j) (p h))
    (outside : edge X Y k ∉ seg (p 1) (p 2) ∧ edge X Y k ∉ seg (p 2) (p 3) ∧ edge X Y k ∉ seg (p 3) (p 0)) :
    OtherEdgesDisjoint (![p 0,X,Y,p 1,p 2,p 3] : Fin 6 → Space) 3 ∧
    (∀ᶠ w in 𝓝 (![p 0,X,Y,p 1,p 2,p 3] : Fin 6 → Space),
      Disjoint (seg (w 3) (w 4)) (seg (w 5) (w 0)) → Function.Injective (polygonMap w)) := by
  let T := edge X Y k
  have flatT : N T=c := (unique k).mpr rfl
  have x : N X≠c := sub_ne_zero.mp (left_ne_zero_of_mul (ne_of_lt opp))
  have y : N Y≠c := sub_ne_zero.mp (right_ne_zero_of_mul (ne_of_lt opp))
  have ne (i j : Fin 4) (diff : i≠j) : p i≠p j := by
    have extra : ∃ h : Fin 4, i≠h ∧ j≠h := by revert i j; decide
    obtain ⟨h,ih,jh⟩ := extra
    exact sub_ne_zero.mp ((triples i j h diff ih jh).ne_zero 0)
  have tA : T≠p 0 := by
    intro atA; apply outside.2.2
    exact ⟨1,by simpa [T,edge] using! atA.symm⟩
  have tL : T≠p 1 := by
    intro atL; apply outside.1
    exact ⟨0,by simpa [T,edge] using! atL.symm⟩
  let v : Fin 6 → Space := ![p 0,X,Y,p 1,p 2,p 3]
  have bend (i : Fin 6) : Turns (v i) (v (i+1)) (v (i+1+1)) := by
    fin_cases i
    · exact extend_tip (turn_cycle (turns_at_end flatT (base 0) x tA)) rfl hk.1.ne'
    · have rev : T=edge Y X (1-k) := by unfold T edge; module
      exact turn_swap (extend_tip (turn_cycle (turns_at_end flatT (base 1) y tL)) rev (sub_ne_zero.mpr hk.2.ne'))
    · exact turn_cycle (turn_cycle (turns_at_end (base 1) (base 2) y (ne 1 2 (by decide))))
    · exact triples 1 2 3 (by decide) (by decide) (by decide)
    · exact triples 2 3 0 (by decide) (by decide) (by decide)
    · exact turns_at_end (base 3) (base 0) x (ne 3 0 (by decide))
  let e (i : Fin 6) := seg (v i) (v (i+1))
  have d02 : Disjoint (e 0) (e 2) := opposite_tents (base 0) (base 1) (ne 0 1 (by decide)) opp
  have d03 : Disjoint (e 0) (e 3) := misses_flat (base 0) x (base 1) (base 2) (off_seg (triples 0 1 2 (by decide) (by decide) (by decide)))
  have d04 : Disjoint (e 0) (e 4) := misses_flat (base 0) x (base 2) (base 3) (off_seg (triples 0 2 3 (by decide) (by decide) (by decide)))
  have d24 : Disjoint (e 2) (e 4) := by
    change Disjoint (seg Y (p 1)) _; rw [reverse_seg Y]
    exact misses_flat (base 1) y (base 2) (base 3) (off_seg (triples 1 2 3 (by decide) (by decide) (by decide)))
  have d25 : Disjoint (e 2) (e 5) := by
    change Disjoint (seg Y (p 1)) _; rw [reverse_seg Y]
    exact misses_flat (base 1) y (base 3) (base 0) (off_seg (triples 1 3 0 (by decide) (by decide) (by decide)))
  have middle (i j : Fin 4) (out : T∉seg (p i) (p j)) : Disjoint (seg X Y) (seg (p i) (p j)) := by
    apply Set.disjoint_left.mpr; rintro _ ⟨s,rfl⟩ ⟨u,hit⟩
    change edge (p i) (p j) u=edge X Y s at hit
    have eq : N (edge X Y s)=c := by rw [←hit]; simp [edge,base]; ring
    have atK := (unique s).mp eq
    rw [atK] at hit
    exact out ⟨u,hit⟩
  have d13 : Disjoint (e 1) (e 3) := middle _ _ outside.1
  have d14 : Disjoint (e 1) (e 4) := middle _ _ outside.2.1
  have d15 : Disjoint (e 1) (e 5) := middle _ _ outside.2.2
  have clear : OtherEdgesDisjoint v 3 := by
    intro i j hij hn hr a b
    change Disjoint (e i) (e j)
    fin_cases i <;> fin_cases j <;> first
      | exact (hij (by decide)).elim
      | exact (hn (by decide)).elim
      | exact (hr (by decide)).elim
      | exact (a (by decide)).elim
      | exact (b (by decide)).elim
      | assumption
      | apply Disjoint.symm; assumption
  exact ⟨clear,embedded_near_single_crossing v 3 5 bend clear⟩

set_option maxHeartbeats 1000000 in

theorem side_resolutions_of_piercing {K : AnalyticKnot} {a l r b : ℝ} {P : Space}
    (pair : CutGeometry K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (side : SideDiskPiercing K a l r b P) :
    ∃ x y, a<x ∧ x<y ∧ y<l ∧ SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P ∧ OffPlaneResolution (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) G.normal G.level ∧ OtherEdgesDisjoint (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) 3 ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,x,y,l,r,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve b := by
  obtain ⟨x,y,ax,xy,yl,k,hk,single,rims,outside,N,opp,nA,nL,nR,nB,unique,flatdisk⟩ := side
  have resolve := source_resolutions_at_cut pair G ha hr hb
  have tri := supported_base_triples pair G ha hr hb
  let times : Fin 4 → ℝ := ![a,l,r,b]
  let p (i : Fin 4) := K.curve (times i)
  have base (i) : N (p i)=N P := by
    fin_cases i <;> apply sub_eq_zero.mp <;> rw [←map_sub] <;> first | exact nA | exact nL | exact nR | exact nB
  have op : (N (K.curve x)-N P)*(N (K.curve y)-N P)<0 := by simpa only [map_sub] using! opp
  have uniq (t) : N (edge (K.curve x) (K.curve y) t)=N P ↔ t=k := by
    simpa only [map_sub,sub_eq_zero] using! unique t
  obtain ⟨isolated,good⟩ := side_embedded_near_isolated p (K.curve x) (K.curve y) N (N P) k base hk op uniq tri outside
  let W (h : ℝ) (i : Fin 6) := K.curve ((![a,x,y,l,r,b+h] : Fin 6 → ℝ) i)
  have cW : Continuous W := by
    apply continuous_pi; intro i; apply (K.analytic.contDiff (n:=1)).continuous.comp
    fin_cases i <;> dsimp <;> fun_prop
  have start : W 0=![p 0,K.curve x,K.curve y,p 1,p 2,p 3] := by
    funext i; fin_cases i <;> simp [W,p,times]
  have cfg : K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)=![p 0,K.curve x,K.curve y,p 1,p 2,p 3] := by funext i; fin_cases i <;> rfl
  have wall : OffPlaneResolution (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) G.normal G.level := by
    rw [show K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)=![p 0,K.curve x,K.curve y,p 1,p 2,p 3] from by funext i; fin_cases i <;> rfl]
    apply off_plane_resolution (v:=![p 0,K.curve x,K.curve y,p 1,p 2,p 3]) 3 4 (by decide) (by decide) G.normal G.level ha (by
      obtain ⟨v,hv,w,_,cross⟩ := pair.cross
      have e := congrArg G.normal cross
      simp only [edge,map_add,map_smul,smul_eq_mul,ha,hb,hr] at e
      have z : (1-v)*(G.normal (K.curve l)-G.level)=0 := by linear_combination e
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr hv.2).ne')) hr
      (off_seg (X:=p 0) (Y:=p 1) (Z:=p 2) (tri 0 1 2 (by decide) (by decide) (by decide)))
    exact good
  rw [←start] at good
  have cert : SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P :=
    ⟨k,hk,single,rims,N,N P,op,fun y hy => sub_eq_zero.mp (by simpa only [map_sub] using! flatdisk y hy)⟩
  refine ⟨x,y,ax,xy,yl,cert,wall,cfg.symm ▸ isolated,?_⟩
  filter_upwards [(cW.tendsto 0).eventually good,resolve] with h stable resolved
  intro nz
  obtain ⟨rb,width,disj,sign⟩ := resolved nz
  have apart : Disjoint (seg (W h 3) (W h 4)) (seg (W h 5) (W h 0)) := by
    change Disjoint _ (seg (K.curve (b+h)) (K.curve a))
    rw [reverse_seg (K.curve (b+h))]; exact disj.symm
  refine ⟨?_,width,stable apart,sign⟩
  apply Fin.strictMono_iff_lt_succ.mpr; intro i
  fin_cases i <;> first | exact ax | exact xy | exact yl | exact pair.lr | exact rb

theorem side_resolutions_with_neighborhood {K : AnalyticKnot} {a l r b : ℝ} {P : Space}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (side : SideDiskPiercing K a l r b P) :
    ∃ x y, a<x ∧ x<y ∧ y<l ∧ SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P ∧ OffPlaneResolution (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) G.normal G.level ∧ OtherEdgesDisjoint (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) 3 ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,x,y,l,r,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve b :=
  side_resolutions_of_piercing (cutGeometry_of_nonsplit pair) G ha hr hb side

theorem side_source_resolutions_embedded {K : AnalyticKnot} {a l r b : ℝ} {P : Space}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) (side : SideDiskPiercing K a l r b P) :
    ∃ x y, a<x ∧ x<y ∧ y<l ∧ SidePiercingAt (K.curve ∘ (![a,x,y,l,r,b] : Fin 6 → ℝ)) P ∧ ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
      let u : Fin 6 → ℝ := ![a,x,y,l,r,b+h]
      StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
        ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
          edge (K.curve a) (K.curve (b+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve b := by
  obtain ⟨x,y,hx,hxy,hy,cert,_,_,fam⟩ := side_resolutions_with_neighborhood np pair G ha hr hb side
  exact ⟨x,y,hx,hxy,hy,cert,fam⟩

theorem embedded_resolutions_of_good_cut {K : AnalyticKnot} {a l r b : ℝ}
    (np : ¬ LiesInPlane K) (pair : NonsplitQuad K a l r b) (G : GoodCut K)
    (ha : G.normal (K.curve a)=G.level) (hr : G.normal (K.curve r)=G.level)
    (hb : G.normal (K.curve b)=G.level) :
    ∃ (t : Fin 6 → ℝ) (P : Space), t 0=a ∧ t 5=b ∧
      (∃ v∈Ioo (0:ℝ) 1, ∃ w∈Ioo (0:ℝ) 1, P=edge (K.curve l) (K.curve r) v ∧ P=edge (K.curve a) (K.curve b) w) ∧
      ((t 2=l ∧ t 3=r ∧ CurvedPiercingAt (K.curve ∘ t)) ∨
       (t 3=l ∧ t 4=r ∧ SidePiercingAt (K.curve ∘ t) P)) ∧
      ∀ᶠ h in 𝓝 (0:ℝ), h≠0 →
        let u := Function.update t 5 (b+h)
        StrictMono u ∧ u 5<u 0+1 ∧ Function.Injective (polygonMap (K.curve ∘ u)) ∧
          ∃ i∈Ioo (0:ℝ) 1, ∃ j∈Ioo (0:ℝ) 1, ∃ z : ℝ, 0<h*z ∧
            edge (K.curve a) (K.curve (b+h)) i-edge (K.curve l) (K.curve r) j=z • deriv K.curve b := by
  obtain ⟨P,marks,side|curved⟩ := disk_piercing_of_good_cut np pair G ha hr hb
  · obtain ⟨x,y,_,_,_,cert,small⟩ := side_source_resolutions_embedded np pair G ha hr hb side
    refine ⟨![a,x,y,l,r,b],P,rfl,rfl,marks,Or.inr ⟨rfl,rfl,cert⟩,?_⟩
    filter_upwards [small] with h res
    have eq : Function.update (![a,x,y,l,r,b] : Fin 6 → ℝ) 5 (b+h)=![a,x,y,l,r,b+h] := by
      funext i; fin_cases i <;> rfl
    rw [eq]; exact res
  · obtain ⟨s,_,f,_,cert,small⟩ := curved_source_resolutions_embedded np pair G ha hr hb curved
    refine ⟨![a,s,l,r,f,b],P,rfl,rfl,marks,Or.inl ⟨rfl,rfl,cert⟩,?_⟩
    filter_upwards [small] with h res
    have eq : Function.update (![a,s,l,r,f,b] : Fin 6 → ℝ) 5 (b+h)=![a,s,l,r,f,b+h] := by
      funext i; fin_cases i <;> rfl
    rw [eq]; exact res

end Trefoil.OneHole.Extraction
