import TrexagonCompat
import Trefoil.OrdinaryTransition

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology

noncomputable def cornerArc (X A B : Space) (h x : ℝ) : Space :=
  X+((max |x| h-x)/2) • (A-X)+((max |x| h+x)/2) • (B-X)

private theorem corner_cont (X A B : Space) :
    Continuous (fun v : ℝ × ℝ => cornerArc X A B v.1 v.2) := by unfold cornerArc; fun_prop

theorem corner_endpoints (X A B : Space) {h : ℝ} (upper : h≤1) :
    cornerArc X A B h (-1)=A ∧ cornerArc X A B h 1=B := by
  constructor <;> simp [cornerArc,max_eq_left upper] <;> module

theorem corner_straight (X A B : Space) {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    cornerArc X A B 1 x=edge A B ((1+x)/2) := by
  rw [cornerArc,max_eq_right (abs_le.mpr ⟨hx.1,hx.2⟩)]
  dsimp [edge]; module

theorem corner_initial (X A B : Space) :
    cornerArc X A B 0 '' Icc (-1:ℝ) 1 = edge X A '' Icc 0 1 ∪ edge X B '' Icc 0 1 := by
  ext p; constructor
  · rintro ⟨x,hx,rfl⟩
    rcases le_total x 0 with neg|pos
    · left; refine ⟨-x,⟨by linarith,by linarith [hx.1]⟩,?_⟩
      rw [cornerArc,max_eq_left (abs_nonneg _)]; simp only [abs_of_nonpos neg,edge]; module
    · right; refine ⟨x,⟨pos,hx.2⟩,?_⟩
      rw [cornerArc,max_eq_left (abs_nonneg _)]; simp only [abs_of_nonneg pos,edge]; module
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
      rw [cornerArc,max_eq_left (abs_nonneg _)]; simp only [abs_neg,abs_of_nonneg hx.1,edge]; module
    · refine ⟨x,⟨by linarith [hx.1],hx.2⟩,?_⟩
      rw [cornerArc,max_eq_left (abs_nonneg _)]; simp only [abs_of_nonneg hx.1,edge]; module

set_option maxHeartbeats 1000000 in

theorem corner_supported (X A B : Space) {W : Set Space} (openW : IsOpen W) (inside : X∈W) :
    ∀ᶠ h in 𝓝 (0:ℝ), (cornerArc X A B h '' Icc (-1:ℝ) 1) \ W =
      (cornerArc X A B 0 '' Icc (-1:ℝ) 1) \ W := by
  have atZero : cornerArc X A B 0 0=X := by simp [cornerArc]
  obtain ⟨d,dp,close⟩ := Metric.mem_nhds_iff.mp ((corner_cont X A B).continuousAt
    (x := (0,0)).eventually (openW.mem_nhds (show cornerArc X A B 0 0 ∈ W by rw [atZero];exact inside)))
  filter_upwards [ball_mem_nhds (0:ℝ) dp] with h hh
  have small : |h|<d := by simpa only [mem_ball,Real.dist_eq,sub_zero] using! hh
  have useNear (u v : ℝ) (us : |u|<d) (vs : |v|<d) : cornerArc X A B u v∈W := by
    apply @close (u,v)
    change max (dist u (0:ℝ)) (dist v (0:ℝ)) < d
    simpa only [Real.dist_eq,sub_zero,max_lt_iff] using! And.intro us vs
  have eq (x : ℝ) (hx : h≤|x|) : cornerArc X A B h x=cornerArc X A B 0 x := by
    simp only [cornerArc,max_eq_left hx,max_eq_left (abs_nonneg x)]
  have both (x : ℝ) (hx : |x|<h) : cornerArc X A B h x∈W ∧ cornerArc X A B 0 x∈W := by
    have xs := hx.trans_le (le_abs_self h)
    exact ⟨useNear h x small (xs.trans small),useNear 0 x (by simpa using! dp) (xs.trans small)⟩
  ext y; constructor
  · rintro ⟨⟨x,hx,rfl⟩,out⟩
    rcases le_or_gt h |x| with k|k
    · exact ⟨⟨x,hx,(eq x k).symm⟩,out⟩
    · exact (out (both x k).1).elim
  · rintro ⟨⟨x,hx,rfl⟩,out⟩
    rcases le_or_gt h |x| with k|k
    · exact ⟨⟨x,hx,eq x k⟩,out⟩
    · exact (out (both x k).2).elim

theorem oriented_connectors_at_heights (A B P Q X velocity : Space) {v w : ℝ}
    (vI : v∈Ioo (0:ℝ) 1) (wI : w∈Ioo (0:ℝ) 1)
    (atCut : X=edge P Q v) (atReturn : X=edge A B w)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A]) :
    ∀ h > (0:ℝ), ∀ k > (0:ℝ), Function.Injective (cornerArc X A P h) ∧
      Function.Injective (cornerArc X B Q k) ∧
      Disjoint (range (cornerArc X A P h)) (range (cornerArc X B Q k)) := by
  have a : A-X=(-w) • (B-A) := by rw [atReturn]; dsimp [edge]; module
  have b : B-X=(1-w) • (B-A) := by rw [atReturn]; dsimp [edge]; module
  have p : P-X=(-v) • (Q-P) := by rw [atCut]; dsimp [edge]; module
  have q : Q-X=(1-v) • (Q-P) := by rw [atCut]; dsimp [edge]; module
  have unique {c d e f : ℝ} (H : X+c • (B-A)+d • (Q-P)=X+e • (B-A)+f • (Q-P)) :
      c=e ∧ d=f := by
    let k : Fin 3 → ℝ := ![0,d-f,c-e]
    have rel : ∑ n, k n • (![velocity,Q-P,B-A] : Fin 3 → Space) n=0 := by
      rw [Fin.sum_univ_three]
      change (0:ℝ) • velocity+(d-f) • (Q-P)+(c-e) • (B-A)=0
      calc
        _ = (X+c • (B-A)+d • (Q-P))-(X+e • (B-A)+f • (Q-P)) := by module
        _ = 0 := by rw [H,sub_self]
    exact ⟨sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind k rel 2),
      sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind k rel 1)⟩
  intro h hp k kp
  let m (h x : ℝ) := (max |x| h-x)/2
  let n (h x : ℝ) := (max |x| h+x)/2
  have mn (h : ℝ) (hp : 0<h) (x : ℝ) : 0≤m h x ∧ 0≤n h x ∧ 0<m h x+n h x := by
    have e := le_max_left |x| h
    dsimp [m,n]; constructor
    · linarith [le_abs_self x]
    constructor
    · linarith [neg_le_abs x]
    · linarith [le_max_right |x| h]
  have low (x) : cornerArc X A P h x=X+(m h x*(-w)) • (B-A)+(n h x*(-v)) • (Q-P) := by
    simp only [cornerArc,a,p,smul_smul,m,n]
  have high (x) : cornerArc X B Q k x=X+(m k x*(1-w)) • (B-A)+(n k x*(1-v)) • (Q-P) := by
    simp only [cornerArc,b,q,smul_smul,m,n]
  have recover {h x y : ℝ} (hm : m h x=m h y) (hn : n h x=n h y) : x=y := by dsimp [m,n] at hm hn; linarith
  refine ⟨?_,?_,Set.disjoint_left.mpr ?_⟩
  · intro x y H; rw [low,low] at H; obtain ⟨M,N⟩ := unique H
    exact recover (mul_right_cancel₀ (neg_ne_zero.mpr wI.1.ne') M) (mul_right_cancel₀ (neg_ne_zero.mpr vI.1.ne') N)
  · intro x y H; rw [high,high] at H; obtain ⟨M,N⟩ := unique H
    exact recover (mul_right_cancel₀ (sub_pos.mpr wI.2).ne' M) (mul_right_cancel₀ (sub_pos.mpr vI.2).ne' N)
  · rintro _ ⟨x,rfl⟩ ⟨y,H⟩
    rw [low,high] at H
    obtain ⟨M,N⟩ := unique H
    have lx : m h x*(-w)≤0 := mul_nonpos_of_nonneg_of_nonpos (mn h hp x).1 (neg_nonpos.mpr wI.1.le)
    have nx : n h x*(-v)≤0 := mul_nonpos_of_nonneg_of_nonpos (mn h hp x).2.1 (neg_nonpos.mpr vI.1.le)
    have ly : 0≤m k y*(1-w) := mul_nonneg (mn k kp y).1 (sub_nonneg.mpr wI.2.le)
    have ny : 0≤n k y*(1-v) := mul_nonneg (mn k kp y).2.1 (sub_nonneg.mpr vI.2.le)
    have mm := (mul_eq_zero.mp (le_antisymm (M ▸ lx) ly)).resolve_right (sub_pos.mpr wI.2).ne'
    have nn := (mul_eq_zero.mp (le_antisymm (N ▸ nx) ny)).resolve_right (sub_pos.mpr vI.2).ne'
    linarith [(mn k kp y).2.2]

theorem oriented_connectors (A B P Q X velocity : Space) {v w : ℝ}
    (vI : v∈Ioo (0:ℝ) 1) (wI : w∈Ioo (0:ℝ) 1)
    (atCut : X=edge P Q v) (atReturn : X=edge A B w)
    (ind : LinearIndependent ℝ ![velocity,Q-P,B-A]) :
    ∀ h > (0:ℝ), Function.Injective (cornerArc X A P h) ∧
      Function.Injective (cornerArc X B Q h) ∧
      Disjoint (range (cornerArc X A P h)) (range (cornerArc X B Q h)) := fun h hp => oriented_connectors_at_heights A B P Q X velocity vI wI atCut atReturn ind h hp h hp

theorem corner_sweep (X A B : Space) :
    (⋃ h ∈ Icc (0:ℝ) 1, cornerArc X A B h '' Icc (-1:ℝ) 1) =
    {z | ∃ α β : ℝ, 0≤α ∧ 0≤β ∧ α+β≤1 ∧ z=X+α • (A-X)+β • (B-X)} := by
  ext z; constructor
  · intro m
    obtain ⟨h,hh,x,hx,rfl⟩ := mem_iUnion₂.mp m
    refine ⟨(max |x| h-x)/2,(max |x| h+x)/2,?_,?_,?_,rfl⟩
    · linarith [le_max_left |x| h,le_abs_self x]
    · linarith [le_max_left |x| h,neg_le_abs x]
    · linarith [max_le (abs_le.mpr ⟨hx.1,hx.2⟩) hh.2]
  · rintro ⟨α,β,ha,hb,upper,rfl⟩
    refine mem_iUnion₂.mpr ⟨α+β,⟨add_nonneg ha hb,upper⟩,β-α,⟨by linarith,by linarith⟩,?_⟩
    rw [cornerArc,max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)]
    module

end Trefoil.Tangle

namespace Trefoil.ResolvedSweep
open Set Filter Metric
open scoped Topology
variable {K : AnalyticKnot} {a L R : ℝ} (D : ResolvedSweep K a L R)

noncomputable def remainder (s i : ℝ) := K.curve '' D.retainedParams s ∪
  ⋃ j ∈ (D.sites : Set ℝ), ⋃ (_ : j≠i), cutEdge K (D.cut j)

noncomputable def connector (X A B : Space) (h : ℝ) := Tangle.cornerArc X A B h '' Icc (-1:ℝ) 1

theorem smoothing_at_event {b : ℝ} (e : b∈D.events) :
    ∃ i ∈ D.sites, ∃ X : Space, ∃ W : Set Space, IsOpen W ∧ X∈W ∧
      Disjoint W (D.remainder b i) ∧
      (let low := connector X (K.curve a) (K.curve (D.cut i).1)
       let high := connector X (K.curve b) (K.curve (D.cut i).2)
       (∀ h > (0:ℝ), Disjoint (low h) (high h)) ∧
       (∀ᶠ h in 𝓝 (0:ℝ),
         (low h \ W = low 0 \ W ∧ high h \ W = high 0 \ W) ∧
         (low h ∩ D.remainder b i = low 0 ∩ D.remainder b i ∧
          high h ∩ D.remainder b i = high 0 ∩ D.remainder b i))) := by
  obtain ⟨i,hi,ev⟩ := mem_iUnion₂.mp e
  obtain ⟨hb,v,hv,w,hw,hit⟩ := ev
  let X := edge (K.curve (D.cut i).1) (K.curve (D.cut i).2) v
  let S := K.curve '' Icc a (D.cut i).1 ∪ K.curve '' Icc (D.cut i).2 R
  let W := D.room i ∩ Sᶜ
  have con : Continuous K.curve := (K.analytic.contDiff (n := 1)).continuous
  have openW : IsOpen W := (D.openRoom i).inter
    (((isCompact_Icc.image con).union (isCompact_Icc.image con)).isClosed.isOpen_compl)
  have here : X∈W := ⟨D.localEdge i hi ⟨v,Ioo_subset_Icc_self hv,rfl⟩,
    Set.disjoint_left.mp (D.clear i hi) ⟨v,hv,rfl⟩⟩
  have free : Disjoint W (D.remainder b i) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨room,out⟩ (⟨s,hs,rfl⟩|others)
    · apply out
      rcases le_or_gt s (D.cut i).1 with h|h
      · exact Or.inl ⟨s,⟨hs.1.1,h⟩,rfl⟩
      · exact Or.inr ⟨s,⟨le_of_not_gt (fun k => hs.2 i hi ⟨h,k⟩),hs.1.2.trans hb.2⟩,rfl⟩
    · obtain ⟨j,hj,sub⟩ := mem_iUnion₂.mp others
      obtain ⟨ne,h⟩ := mem_iUnion.mp sub
      exact Set.disjoint_left.mp (D.apart hj hi ne) (D.localEdge j hj h) room
  have preserve {U V : Set Space} (eq : U \ W=V \ W) :
      U ∩ D.remainder b i=V ∩ D.remainder b i := by
    ext x; by_cases hx : x∈D.remainder b i
    · have outside : x∉W := fun m => Set.disjoint_left.mp free m hx
      simpa [hx,outside] using! Set.ext_iff.mp eq x
    · simp [hx]
  refine ⟨i,hi,X,W,openW,here,free,?_,?_⟩
  · intro h hp
    have geom := Tangle.oriented_connectors _ _ _ _ X _ hv hw rfl hit
      (D.transverse i hi b ⟨hb,v,hv,w,hw,hit⟩) h hp
    exact geom.2.2.mono (image_subset_range ..) (image_subset_range ..)
  · filter_upwards [Tangle.corner_supported X (K.curve a) (K.curve (D.cut i).1) openW here,
      Tangle.corner_supported X (K.curve b) (K.curve (D.cut i).2) openW here] with h lo up
    exact ⟨⟨lo,up⟩,preserve lo,preserve up⟩

end Trefoil.ResolvedSweep
