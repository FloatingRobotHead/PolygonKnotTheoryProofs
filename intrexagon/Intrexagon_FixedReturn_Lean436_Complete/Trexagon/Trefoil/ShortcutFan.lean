import TrexagonCompat
import Trefoil.FanClearance
import Trefoil.MaskedSlide
namespace Trefoil.Slide
open Set Filter Metric
open scoped Topology

private theorem image_interval {f : ℝ → ℝ} {a b : ℝ} (ab : a≤b) (c : ContinuousOn f (Icc a b))
    (m : MonotoneOn f (Icc a b)) : f '' Icc a b=Icc (f a) (f b) := by
  apply Subset.antisymm _ (intermediate_value_Icc ab c)
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨m (left_mem_Icc.mpr ab) hs hs.1,m hs (right_mem_Icc.mpr ab) hs.2⟩

namespace SourceFan
variable {K : AnalyticKnot} {a b : ℝ}
noncomputable def h (F : SourceFan K a b) (s : ℝ) := F.angle (K.curve s)
theorem cont_at (F : SourceFan K a b) {s : ℝ} (hs : s∈Ioo a (a+1)) : ContinuousAt F.h s :=
  (F.N.continuous.continuousAt.comp ((K.analytic s trivial).continuousAt.sub continuousAt_const)).div
    (F.D.continuous.continuousAt.comp ((K.analytic s trivial).continuousAt.sub continuousAt_const)) (F.positiveDepth s hs).ne'

theorem moving_pieces (F : SourceFan K a b) {t : ℝ} (ht : t∈Icc F.l F.r) :
    K.curve '' Icc F.l t=(fun q => F.O+F.V q) '' Icc (F.h F.l) (F.h t) ∧
    edge (K.curve t) (K.curve a) '' Icc 0 1=(fun k : ℝ => F.O+k • F.V (F.h t)) '' Icc 0 1 := by
  have sub : Icc F.l t⊆Icc F.l F.r := Icc_subset_Icc_right ht.2
  have arc : K.curve '' Icc F.l t=(fun q => F.O+F.V q) '' Icc (F.h F.l) (F.h t) := by
    rw [←image_interval ht.1 (fun s hs => (F.cont_at ⟨F.al.trans_le hs.1,(hs.2.trans ht.2).trans_lt F.ra⟩).continuousWithinAt)
      (F.ordered.monotoneOn.mono sub),image_image]
    apply image_congr;intro s hs;rw [h,F.point s (sub hs)];abel
  have edgeEq (k : ℝ) : edge (K.curve t) (K.curve a) k=F.O+(1-k) • F.V (F.h t) := by
    rw [h,F.point t ht,F.origin];unfold edge;module
  have chord : edge (K.curve t) (K.curve a) '' Icc 0 1=(fun k : ℝ => F.O+k • F.V (F.h t)) '' Icc 0 1 := by
    ext x;constructor
    · rintro ⟨k,hk,rfl⟩;exact ⟨1-k,⟨by linarith [hk.2],by linarith [hk.1]⟩,(edgeEq k).symm⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨1-k,⟨by linarith [hk.2],by linarith [hk.1]⟩,by rw [edgeEq,sub_sub_cancel]⟩
  exact ⟨arc,chord⟩

theorem decompose (F : SourceFan K a b) {t : ℝ} (ht : t∈Icc F.l F.r) :
    shortcut K a t= K.curve '' Icc a F.l ∪
      (fun q => F.O+F.V q) '' Icc (F.h F.l) (F.h t) ∪
      (fun k : ℝ => F.O+k • F.V (F.h t)) '' Icc 0 1 := by
  have split : Icc a t=Icc a F.l ∪ Icc F.l t := by
    ext u;constructor
    · intro hu; rcases le_total u F.l with e|e
      · exact Or.inl ⟨hu.1,e⟩
      · exact Or.inr ⟨e,hu.2⟩
    · rintro (h|h)
      · exact ⟨h.1,h.2.trans ht.1⟩
      · exact ⟨F.al.le.trans h.1,h.2⟩
  rw [shortcut,split,image_union,(F.moving_pieces ht).1,(F.moving_pieces ht).2]

noncomputable def withExterior (F : SourceFan K a b) (S : Set Space) (s : ℝ) :=
  S ∪ (fun q => F.O+F.V q) '' Icc (F.h F.l) (F.h s) ∪
    (fun k : ℝ => F.O+k • F.V (F.h s)) '' Icc 0 1

def RelativeMotion (fixed S T : Set Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
    (∀ t x, x∈fixed → H t x=x) ∧ (H 1) '' S=T

theorem RelativeMotion.ambient {fixed S T} (m : RelativeMotion fixed S T) : AmbientIsotopic S T := by
  obtain ⟨H,c,d,z,_,eq⟩ := m
  exact ⟨H,c,d,z,eq⟩

def MarkedReturnMotion (fixed U V : Set Space) (A B C : Space) : Prop :=
  ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
    Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
    (∀ x, H 0 x=x) ∧ (∀ t x, x∈fixed → H t x=x) ∧ H 1 '' U=V ∧
    ∀ k∈Icc (0:ℝ) 1, H 1 (edge A B k)=edge A C k

theorem marked_motion_fixing_exterior (F : SourceFan K a b) (S : Set Space) {δ : ℝ} (hδ : 0<δ)
    (clear : ∀ x ∈ S, F.D (x-F.O)≠0 → |F.angle x-F.h b|<δ →
      |F.scale x-clipScale (F.scale x)|<δ → ‖F.err x‖<δ → False) :
    ∀ᶠ s in 𝓝 b, MarkedReturnMotion S (K.curve '' Icc F.l b) (K.curve '' Icc F.l s)
      (K.curve a) (K.curve b) (K.curve s) := by
  let c := F.h b
  let L := max (F.h F.l) (c-δ)
  let R := min (F.h F.r) (c+δ)
  have lr := F.lb.trans F.br
  have hb : b∈Icc F.l F.r := ⟨F.lb.le,F.br.le⟩
  have lb : F.h F.l<c := F.ordered (left_mem_Icc.mpr lr.le) hb F.lb
  have br : c<F.h F.r := F.ordered hb (right_mem_Icc.mpr lr.le) F.br
  have hc : c∈Ioo L R := ⟨max_lt lb (by linarith),lt_min br (by linarith)⟩
  have valid (q) (hq : q∈Ioo L R) := F.angular q ⟨(le_max_left ..).trans hq.1.le,hq.2.le.trans (min_le_left ..)⟩
  have neighborhood := (F.cont_at ⟨F.al.trans F.lb,F.br.trans F.ra⟩).eventually (isOpen_Ioo.mem_nhds hc)
  filter_upwards [neighborhood,isOpen_Ioo.mem_nhds (show b∈Ioo F.l F.r from ⟨F.lb,F.br⟩)] with s hd hs
  let d := F.h s
  let β := bend L R c d
  let M (x : Space) := F.move x (bend L R c (c+limitWeight (F.scale x) (F.err x) δ*(d-c)) (F.angle x))
  obtain ⟨H,cf,ci,zero,act⟩ := masked_maps F.toFan hδ hc hd valid
  have marked (t : Time) (x) (hx : x∈S) : H t x=x := by
    rw [act]
    by_cases nz : F.D (x-F.O)=0
    · exact F.move_plane nz _
    by_cases h : F.angle x∈Ioo L R
    · have close : |F.angle x-c|<δ := abs_lt.mpr ⟨by linarith [(le_max_right (F.h F.l) (c-δ)).trans_lt h.1],
        by linarith [h.2.trans_le (min_le_right (F.h F.r) (c+δ))]⟩
      have z : limitWeight (F.scale x) (F.err x) δ=0 := by
        by_contra ne;exact clear x hx nz close (weight_active hδ ne).1 (weight_active hδ ne).2
      rw [z,mul_zero,zero_mul,add_zero,bend_self,Fan.move_same]
    · have o : F.angle x≤L ∨ R≤F.angle x := by
        by_cases hL : L<F.angle x
        · exact Or.inr (le_of_not_gt (fun hR => h ⟨hL,hR⟩))
        · exact Or.inl (le_of_not_gt hL)
      change F.move x _=x;rw [outside hc _ _ o,Fan.move_same]
  have finish (x) : H 1 x=M x := by simpa [M] using! act 1 x
  have fixed (x) (hx : x∈S) : M x=x := (finish x).symm.trans (marked 1 x hx)
  have onRay {q k : ℝ} (vq : F.N (F.V q)=q*F.D (F.V q)) (hk : k∈Icc (0:ℝ) 1) :
      M (F.O+k • F.V q)=F.O+k • F.V (β q) := by
    by_cases z : k=0
    · subst k;simp only [zero_smul,add_zero];exact F.move_plane (by simp) _
    obtain ⟨A,B,C⟩ := F.at_ray z vq
    change F.move (F.O+k • F.V q) _=_
    rw [A,B,C,weight_full hk,one_mul,add_sub_cancel];exact F.move_ray vq _ _
  have atLeft : β (F.h F.l)=F.h F.l := outside hc _ _ (Or.inl (le_max_left ..))
  have atMark : β c=d := mark hc _
  have onArc := image_interval lb.le
    (continuous_bend L R continuous_const continuous_const continuous_id (fun _ => hc)).continuousOn
    ((strict hc hd).monotone.monotoneOn _)
  change β '' Icc (F.h F.l) c=Icc (β (F.h F.l)) (β c) at onArc
  rw [atLeft,atMark] at onArc
  refine ⟨H,cf,ci,zero,marked,?_,?_⟩
  · rw [(F.moving_pieces hb).1,(F.moving_pieces (Ioo_subset_Icc_self hs)).1]
    change H 1 '' ((fun q => F.O+F.V q) '' Icc (F.h F.l) c) =
      (fun q => F.O+F.V q) '' Icc (F.h F.l) d
    rw [←onArc,image_image,image_image]; apply image_congr; intro q hq
    rw [finish]; simpa only [one_smul] using!
      onRay (F.angular q ⟨hq.1,hq.2.trans br.le⟩) (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  · intro k hk
    have point (t) (ht : t∈Icc F.l F.r) :
        edge (K.curve a) (K.curve t) k=F.O+k • F.V (F.h t) := by
      rw [h,F.point t ht,F.origin]; unfold edge; module
    rw [point b hb,point s (Ioo_subset_Icc_self hs),finish]
    simpa only [atMark] using! onRay (F.angular c ⟨lb.le,br.le⟩) hk

theorem motion_fixing_exterior (F : SourceFan K a b) (S : Set Space) {δ : ℝ} (hδ : 0<δ)
    (clear : ∀ x ∈ S, F.D (x-F.O)≠0 → |F.angle x-F.h b|<δ →
      |F.scale x-clipScale (F.scale x)|<δ → ‖F.err x‖<δ → False) :
    ∀ᶠ s in 𝓝 b, RelativeMotion S (F.withExterior S b) (F.withExterior S s) := by
  filter_upwards [F.marked_motion_fixing_exterior S hδ clear,
    isOpen_Ioo.mem_nhds (show b∈Ioo F.l F.r from ⟨F.lb,F.br⟩)] with s m hs
  obtain ⟨H,cf,ci,z,fix,src,ret⟩ := m
  have point (t) (ht : t∈Icc F.l F.r) (k : ℝ) :
      F.O+k • F.V (F.h t)=edge (K.curve a) (K.curve t) k := by
    rw [h,F.point t ht,F.origin]; unfold edge; module
  have hb : b∈Icc F.l F.r := ⟨F.lb.le,F.br.le⟩
  refine ⟨H,cf,ci,z,fix,?_⟩
  simp only [withExterior,image_union]
  rw [EqOn.image_eq_self (fix 1),←(F.moving_pieces hb).1,←(F.moving_pieces (Ioo_subset_Icc_self hs)).1,src,image_image]
  congr 1; apply image_congr; intro k hk
  rw [point b hb,point s (Ioo_subset_Icc_self hs)]; exact ret k hk

theorem motion_with_exterior (F : SourceFan K a b) (S : Set Space) {δ : ℝ} (hδ : 0<δ)
    (clear : ∀ x ∈ S, F.D (x-F.O)≠0 → |F.angle x-F.h b|<δ →
      |F.scale x-clipScale (F.scale x)|<δ → ‖F.err x‖<δ → False) :
    ∀ᶠ s in 𝓝 b, AmbientIsotopic (F.withExterior S b) (F.withExterior S s) :=
  (F.motion_fixing_exterior S hδ clear).mono (fun _ m => m.ambient)
theorem regular_motion (F : SourceFan K a b) (ha : a∈Ico 0 1) (safe : ¬contact K a b) :
    ∀ᶠ s in 𝓝 b, AmbientIsotopic (shortcut K a b) (shortcut K a s) := by
  obtain ⟨δ,hδ,clear⟩ := remote_clearance F ha safe
  have mv := F.motion_with_exterior (K.curve '' Icc a F.l) hδ
    (fun x ⟨u,hu,e⟩ => e ▸ clear u hu)
  filter_upwards [mv,isOpen_Ioo.mem_nhds (show b∈Ioo F.l F.r from ⟨F.lb,F.br⟩)] with s hs h
  simpa only [F.decompose (show b∈Icc F.l F.r from ⟨F.lb.le,F.br.le⟩),F.decompose (Ioo_subset_Icc_self h)] using! hs

end SourceFan
end Trefoil.Slide
