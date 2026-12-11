import TrexagonCompat
import MarkedChordNear
import Trefoil.CutMovie

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

noncomputable def CarriesChordExterior (F : Space ≃ₜ Space) (A B C D : Space) (l r L R : ℝ) : Prop :=
  F (edge A B l)=edge C D L ∧ F (edge A B r)=edge C D R ∧
  F '' (edge A B '' Icc 0 l)=edge C D '' Icc 0 L ∧
  F '' (edge A B '' Icc r 1)=edge C D '' Icc R 1

private theorem compact_chord (A B : Space) : IsCompact (edge A B '' Icc 0 1) :=
  isCompact_Icc.image (by unfold edge; fun_prop)

private theorem ball_avoids_moving_chord (A P : Space) {B : ℝ → Space} {b : ℝ}
    (cB : ContinuousAt B b) (miss : P ∉ edge A (B b) '' Icc 0 1) :
    ∃ d>0, ∀ᶠ s in 𝓝 b, Disjoint (ball P d) (edge A (B s) '' Icc 0 1) := by
  obtain ⟨d,dp,free⟩ := Metric.isOpen_iff.mp (compact_chord A (B b)).isClosed.isOpen_compl P miss
  refine ⟨d/2,half_pos dp,?_⟩
  filter_upwards [cB.eventually (ball_mem_nhds _ (half_pos dp))] with s near
  rw [Set.disjoint_left]; rintro _ inB ⟨k,hk,rfl⟩
  apply free (show edge A (B b) k∈ball P d from ?_) ⟨k,hk,rfl⟩
  have offset : edge A (B b) k-edge A (B s) k=k • (B b-B s) := by unfold edge; module
  have small : dist (edge A (B b) k) (edge A (B s) k) ≤ dist (B s) (B b) := by
    rw [dist_comm (B s),dist_eq_norm,dist_eq_norm,offset,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hk.2
  apply (dist_triangle _ (edge A (B s) k) _).trans_lt
  change dist (edge A (B s) k) P<d/2 at inB
  change dist (B s) (B b)<d/2 at near
  linarith

private theorem carries_by_comparison {H J : Space ≃ₜ Space} {A B C D : Space}
    {l r L R : ℝ} (hl : 0≤l) (hr : r≤1)
    (same : ∀ k ∈ Icc (0:ℝ) l ∪ Icc r 1, H (edge A B k)=J (edge C D k))
    {f : ℝ→ℝ} (f0 : f 0=0) (f1 : f 1=1) (fl : f l=L) (fr : f r=R)
    (line : ∀ k, J (edge C D k)=edge C D (f k))
    (images : ∀ u v, u≤v → J '' (edge C D '' Icc u v)=edge C D '' Icc (f u) (f v)) :
    CarriesChordExterior H A B C D l r L R := by
  refine ⟨(same l (Or.inl (right_mem_Icc.mpr hl))).trans ((line l).trans (congrArg _ fl)),
    (same r (Or.inr (left_mem_Icc.mpr hr))).trans ((line r).trans (congrArg _ fr)),?_,?_⟩
  · have change := images 0 l hl
    rw [f0,fl] at change
    rw [←change,image_image,image_image]
    exact image_congr (fun k hk => same k (Or.inl hk))
  · have change := images r 1 hr
    rw [fr,f1] at change
    rw [←change,image_image,image_image]
    exact image_congr (fun k hk => same k (Or.inr hk))

theorem marked_exterior_from_fan
    (A P Q : Space) {B : ℝ → Space} {b : ℝ}
    (cB : ContinuousAt B b) (ab : A≠B b) (pq : P≠Q)
    (retained : ℝ → Set Space) (spectators : Set Space)
    {i j k n : ℝ} (hi : 0 < i) (ij : i < j) (hj : j < 1) (hk : 0 < k) (kn : k < n) (hn : n < 1)
    (I J K N : ℝ → ℝ)
    (cI : ContinuousAt I b) (cJ : ContinuousAt J b) (cK : ContinuousAt K b) (cN : ContinuousAt N b)
    (Ib : I b=i) (Jb : J b=j) (Kb : K b=k) (Nb : N b=n)
    {W : Set Space} (ow : IsOpen W)
    (Wi : edge P Q i∈W) (Wj : edge P Q j∈W) (Wk : edge A (B b) k∈W) (Wn : edge A (B b) n∈W)
    (di : edge P Q i ∉ edge A (B b) '' Icc 0 1) (dj : edge P Q j ∉ edge A (B b) '' Icc 0 1)
    (dk : edge A (B b) k ∉ edge P Q '' Icc 0 1) (dn : edge A (B b) n ∉ edge P Q '' Icc 0 1)
    (clear : ∀ᶠ s in 𝓝 b, Disjoint W (retained s ∪ spectators))
    (fan : ∀ᶠ s in 𝓝 b, Slide.SourceFan.MarkedReturnMotion
      (spectators ∪ edge P Q '' (Icc 0 i ∪ Icc j 1)) (retained b) (retained s) A (B b) (B s)) :
    ∀ᶠ s in 𝓝 b, ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t x, x∈spectators → H t x=x) ∧ H 1 '' retained b=retained s ∧
      CarriesChordExterior (H 1) P Q P Q i j (I s) (J s) ∧
      CarriesChordExterior (H 1) A (B b) A (B s) k n (K s) (N s) := by
  obtain ⟨u,up,avoidI⟩ := ball_avoids_moving_chord A (edge P Q i) cB di
  obtain ⟨v,vp,avoidJ⟩ := ball_avoids_moving_chord A (edge P Q j) cB dj
  let W₁ := W ∩ (ball (edge P Q i) u ∪ ball (edge P Q j) v)
  let W₂ := W \ (edge P Q '' Icc 0 1)
  have movS := nearby_chord_feet (B := fun _ => Q) P continuousAt_const pq hi ij hj cI cJ Ib Jb
    (W := W₁) (ow.inter (isOpen_ball.union isOpen_ball))
    ⟨Wi,Or.inl (mem_ball_self up)⟩ ⟨Wj,Or.inr (mem_ball_self vp)⟩
  have movR := nearby_chord_feet (W := W₂) A cB ab hk kn hn cK cN Kb Nb
    (ow.sdiff (compact_chord P Q).isClosed) ⟨Wk,dk⟩ ⟨Wn,dn⟩
  filter_upwards [fan,clear,avoidI,avoidJ,movS,movR] with s F clear ds dt fs fr
  obtain ⟨F,cf,ci,zf,fixF,src,ray⟩ := F
  obtain ⟨G,g,cg,cj,zg,fixG,g0,g1,gi,gj,lg,ig⟩ := fs
  obtain ⟨M,m,cm,ck,zm,fixM,m0,m1,mk,mn,lm,im⟩ := fr
  let H (t : Time) := ((F t).trans (G t)).trans (M t)
  have fixOutside (t : Time) (x : Space) (hx : x∉W) : M t (G t x)=x := by
    rw [fixG t x (fun h => hx h.1),fixM t x (fun h => hx h.1)]
  refine ⟨H,cm.comp (continuous_fst.prodMk (cg.comp (continuous_fst.prodMk cf))),
    ci.comp (continuous_fst.prodMk (cj.comp (continuous_fst.prodMk ck))),?_,?_,?_,?_,?_⟩
  · intro x; change M 0 (G 0 (F 0 x))=x; rw [zf,zg,zm]
  · intro t x hx; change M t (G t (F t x))=x
    rw [fixF t x (Or.inl hx)]
    exact fixOutside t x (fun h => Set.disjoint_left.mp clear h (Or.inr hx))
  · change (fun x => M 1 (G 1 (F 1 x))) '' retained b=retained s
    rw [←src]; apply image_congr; intro x hx
    exact fixOutside 1 (F 1 x) (fun h => Set.disjoint_left.mp clear h
      (Or.inl (src ▸ mem_image_of_mem _ hx)))
  · apply carries_by_comparison hi.le hj.le _ g0 g1 gi gj lg ig
    intro t ht
    change M 1 (G 1 (F 1 _))=G 1 _
    rw [fixF 1 _ (Or.inr ⟨t,ht,rfl⟩),lg]
    apply fixM; intro h
    apply h.2; refine ⟨g t,?_,rfl⟩
    have h01 : t∈Icc (0:ℝ) 1 :=
      ht.elim (fun a => ⟨a.1,a.2.trans (ij.trans hj).le⟩) (fun a => ⟨(hi.trans ij).le.trans a.1,a.2⟩)
    have mem := mem_image_of_mem (G 1) (mem_image_of_mem (edge P Q) h01)
    rw [ig 0 1 zero_le_one,g0,g1,lg] at mem
    obtain ⟨v,hv,eq⟩ := mem
    have eq' : v=g t := by
      have e : (v-g t) • (Q-P)=0 := by
        calc _ = edge P Q v - edge P Q (g t) := by unfold edge; module
             _ = 0 := sub_eq_zero.mpr eq
      exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr pq.symm))
    exact eq' ▸ hv
  · apply carries_by_comparison hk.le hn.le _ m0 m1 mk mn lm im
    intro t ht
    have h01 : t∈Icc (0:ℝ) 1 :=
      ht.elim (fun a => ⟨a.1,a.2.trans (kn.trans hn).le⟩) (fun a => ⟨(hk.trans kn).le.trans a.1,a.2⟩)
    change M 1 (G 1 (F 1 _))=M 1 _
    rw [ray t h01,fixG 1 _ (fun h => h.2.elim (fun z => Set.disjoint_left.mp ds z ⟨t,h01,rfl⟩)
      (fun z => Set.disjoint_left.mp dt z ⟨t,h01,rfl⟩))]

end
end Trefoil.Tangle
