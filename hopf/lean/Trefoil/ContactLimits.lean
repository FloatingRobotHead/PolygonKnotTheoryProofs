import TrexagonCompat
import Trefoil.RadialJet
import Trefoil.CriticalContact

namespace Trefoil
open Set Filter
open scoped Topology RealInnerProductSpace

theorem distinct_in_turn (K : AnalyticKnot) {a u t : ℝ} (ha : a ∈ Ico 0 1)
    (hu : a≤u) (hut : u<t) (ht : t<a+1) : K.curve t≠K.curve u := by
  by_cases h : u<1
  · exact Cap.distinct_anchor K ⟨ha.1.trans hu,h⟩ ⟨hut,by linarith⟩
  · have e (s : ℝ) : K.curve (s-1)=K.curve s := by simpa using! (K.periodic (s-1)).symm
    rw [←e t,←e u]
    apply Cap.distinct_anchor K (a := u-1)
    · constructor <;> linarith [ha.2]
    · constructor <;> linarith

private theorem coalescing_hits (K : AnalyticKnot) {a b p : ℝ} {t l r : ℕ → ℝ}
    (T : Tendsto t atTop (𝓝 b)) (L : Tendsto l atTop (𝓝 p)) (R : Tendsto r atTop (𝓝 p))
    (lt : ∀ n, l n < r n)
    (hits : ∀ n, ∃ v w : ℝ, K.curve (l n)=edge (K.curve a) (K.curve (t n)) v ∧
      K.curve (r n)=edge (K.curve a) (K.curve (t n)) w) :
    ∃ c : ℝ, K.curve b-K.curve a=c • deriv K.curve p := by
  obtain ⟨j,J⟩ : ∃ j, deriv K.curve p j≠0 := by
    by_contra! h; exact K.regular p (by ext i; exact h i)
  refine ⟨(K.curve b j-K.curve a j)/deriv K.curve p j,?_⟩
  ext i
  change K.curve b i-K.curve a i = _ * deriv K.curve p i
  let d (s : ℝ) (k : Fin 3) := K.curve s k-K.curve a k
  let M (s x : ℝ) := d x i * d s j - d x j * d s i
  let V (s x : ℝ) := deriv K.curve x i * d s j - deriv K.curve x j * d s i
  have DM (s x) : HasDerivAt (M s) (V s x) x := by
    have D (k : Fin 3) : HasDerivAt (fun z => d z k) (deriv K.curve x k) x := by
      rw [←Cap.coordinate_velocity K k x]; exact (K.coordAt k x).differentiableAt.hasDerivAt.sub_const _
    exact ((D i).mul_const _).sub ((D j).mul_const _)
  have atHit (s x v) (H : K.curve x=edge (K.curve a) (K.curve s) v) : M s x=0 := by
    have h (k : Fin 3) : d x k=v*d s k := by
      have ek := congrArg (fun q : Space => q k) H
      change K.curve x k=(1-v)*K.curve a k+v*K.curve s k at ek
      dsimp [d];rw [ek];ring
    dsimp [M];rw [h i,h j];ring
  have rolle (n) : ∃ m ∈ Ioo (l n) (r n), V (t n) m=0 := by
    obtain ⟨v,w,A,B⟩ := hits n
    exact exists_hasDerivAt_eq_zero (lt n)
      (continuous_iff_continuousAt.mpr (fun x => (DM (t n) x).continuousAt)).continuousOn
      ((atHit _ _ _ A).trans (atHit _ _ _ B).symm) (fun x _ => DM _ x)
  choose m Hm Z using rolle
  have lim : Tendsto m atTop (𝓝 p) := tendsto_of_tendsto_of_tendsto_of_le_of_le L R
    (fun n => (Hm n).1.le) (fun n => (Hm n).2.le)
  have Dc (k : Fin 3) : Continuous (fun x => deriv K.curve x k) := by
    simp_rw [←Cap.coordinate_velocity]
    exact continuous_iff_continuousAt.mpr (fun x => (K.coordAt k x).deriv.continuousAt)
  have dc (k : Fin 3) : Continuous (fun x => d x k) :=
    (continuous_iff_continuousAt.mpr (fun x => (K.coordAt k x).continuousAt)).sub continuous_const
  have hV : Tendsto (fun n => V (t n) (m n)) atTop (𝓝 (V b p)) :=
    (((Dc i).continuousAt.tendsto.comp lim).mul ((dc j).continuousAt.tendsto.comp T)).sub
    (((Dc j).continuousAt.tendsto.comp lim).mul ((dc i).continuousAt.tendsto.comp T))
  have zero := tendsto_nhds_unique_of_eventuallyEq hV tendsto_const_nhds (Eventually.of_forall Z)
  dsimp [V,d] at zero
  field_simp [J]; linarith

theorem lift_contact_limit (K : AnalyticKnot) {a b : ℝ} (S : Set ℝ)
    (ha : a ∈ Ico 0 1) (support : Exposed K a) (hb : b ∈ Ioo a (a+1))
    (cluster : b ∈ closure {t ∈ Ioo a (a+1) | t ∈ S ∧ contact K a t}) :
    (∃ u ∈ Ioo a b, ∃ z ∈ Ioo (0:ℝ) 1, K.curve u=edge (K.curve a) (K.curve b) z ∧
      (!₂[b,u,z] : Space) ∈ closure {p : Space | p 0 ∈ S ∧
        K.curve (p 1)=edge (K.curve a) (K.curve (p 0)) (p 2)}) ∨ (endpointTangent K a b ∧ ¬oddRadialJet K a b) := by
  obtain ⟨t,ht,T⟩ := mem_closure_iff_seq_limit.mp cluster
  have H (n) := (ht n).2.2
  choose u hu z hz hit using H
  obtain ⟨q,hq,φ,φmono,Q⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (x := fun n => (u n,z n)) (fun n => show (u n,z n) ∈ Icc a (a+1) ×ˢ Icc (0:ℝ) 1 from
      ⟨⟨(hu n).1.le,((hu n).2.trans (ht n).1.2).le⟩,Ioo_subset_Icc_self (hz n)⟩)
  have U : Tendsto (u ∘ φ) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp Q
  have Z : Tendsto (z ∘ φ) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp Q
  have B := T.comp φmono.tendsto_atTop
  have ub : q.1≤b := le_of_tendsto_of_tendsto' U B (fun n => (hu (φ n)).2.le)
  have C : Continuous K.curve := continuous_iff_continuousAt.mpr (fun s => (K.analytic s trivial).continuousAt)
  have E : K.curve q.1 = edge (K.curve a) (K.curve b) q.2 := by
    apply tendsto_nhds_unique_of_eventuallyEq (C.continuousAt.tendsto.comp U)
      (((tendsto_const_nhds.sub Z).smul tendsto_const_nhds).add (Z.smul (C.continuousAt.tendsto.comp B)))
    exact Eventually.of_forall (fun n => hit (φ n))
  by_cases left : q.1=a
  · have A : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) := tendsto_const_nhds
    rw [left] at U
    obtain ⟨c,parallel⟩ := coalescing_hits K B A U (fun n => (hu (φ n)).1)
      (fun n => ⟨0,z (φ n),by simp [edge],hit (φ n)⟩)
    obtain ⟨normal,orth,strict⟩ := support
    have less := strict b (Cap.distinct_anchor K ha hb)
    have D := congrArg (fun v : Space => ⟪normal,v⟫) parallel
    simp only [inner_sub_right,real_inner_smul_right,orth,mul_zero] at D
    linarith
  by_cases right : q.1=b
  · right
    rw [right] at U
    constructor
    · exact coalescing_hits K B U B (fun n => (hu (φ n)).2)
        (fun n => ⟨z (φ n),1,hit (φ n),by simp [edge]⟩)
    · intro jet
      obtain ⟨W,wn,unique⟩ := odd_jet_separates_rays K (Cap.distinct_anchor K ha hb) jet
      obtain ⟨n,x,y⟩ := ((U.eventually wn).and (B.eventually wn)).exists
      exact (hu (φ n)).2.ne (unique _ x _ y _ (hz (φ n)).1.ne' (hit (φ n)))
  left
  have io : q.1 ∈ Ioo a b := ⟨lt_of_le_of_ne hq.1.1 (Ne.symm left),lt_of_le_of_ne ub right⟩
  refine ⟨q.1,io,q.2,⟨lt_of_le_of_ne hq.2.1 ?_,lt_of_le_of_ne hq.2.2 ?_⟩,E,?_⟩
  · intro e
    exact Cap.distinct_anchor K ha ⟨io.1,io.2.trans hb.2⟩ (by simpa [←e,edge] using! E)
  · intro e
    exact distinct_in_turn K ha io.1.le io.2 hb.2 (by simpa [e,edge] using! E.symm)

  · apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n => !₂[t (φ n),u (φ n),z (φ n)],fun n => ⟨(ht (φ n)).2.1,hit (φ n)⟩,?_⟩
    apply ((PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).continuousAt.tendsto).comp
    apply tendsto_pi_nhds.mpr
    intro j; fin_cases j <;> first | exact B | exact U | exact Z

theorem contact_or_tangent_of_mem_closure (K : AnalyticKnot) {a b : ℝ}
    (ha : a ∈ Ico 0 1) (support : Exposed K a) (hb : b ∈ Ioo a (a+1))
    (cluster : b ∈ closure {t ∈ Ioo a (a+1) | contact K a t}) :
    contact K a b ∨ endpointTangent K a b := by
  obtain ⟨u,hu,z,hz,H,_⟩ | tang := lift_contact_limit K univ ha support hb (by simpa using! cluster)
  · exact Or.inl ⟨u,hu,z,hz,H⟩
  · exact Or.inr tang.1

end Trefoil
