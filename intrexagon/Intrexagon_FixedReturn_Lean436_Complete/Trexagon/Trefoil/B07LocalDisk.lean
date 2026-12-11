import TrexagonCompat
import Trefoil.B07AttachedDisk

namespace TrexagonTransfer
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim
open MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3:ℝ)) := ⟨by norm_num⟩
open private packed_axis_norm from Trefoil.RecenteredRailHit

private theorem extend_motion {e : Space → Space} (he : IsOpenEmbedding e)
    {K : Set Space} (ck : IsCompact K) (H : Space ≃ₜ Space) (fixed : EqOn H id Kᶜ) :
    ∃ G : Space ≃ₜ Space, (∀ x, G (e x)=e (H x)) ∧ EqOn G id (range e)ᶜ := by
  let f (h : Space ≃ₜ Space) := Function.extend e (e ∘ h) id
  have onChart (h : Space ≃ₜ Space) (x) : f h (e x)=e (h x) :=
    he.injective.extend_apply _ _ x
  have offChart (h : Space ≃ₜ Space) : EqOn (f h) id (range e)ᶜ :=
    fun x hx => Function.extend_apply' _ _ x hx
  have cont (h : Space ≃ₜ Space) (fix : EqOn h id Kᶜ) : Continuous (f h) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases mem : x∈range e
    · obtain ⟨p,rfl⟩ := mem
      apply he.continuousAt_iff.mp
      exact (show f h ∘ e=e ∘ h from funext (onChart h)) ▸ (he.continuous.comp h.continuous).continuousAt
    · have outside : x∉e '' K := fun ⟨p,_,eq⟩ => mem ⟨p,eq⟩
      apply continuousAt_id.congr_of_eventuallyEq
      filter_upwards [(ck.image he.continuous).isClosed.isOpen_compl.mem_nhds outside] with y hy
      by_cases memY : y∈range e
      · obtain ⟨p,rfl⟩ := memY
        rw [onChart, show h p=p from fix (fun hp => hy (mem_image_of_mem e hp))]
        rfl
      · exact offChart h memY
  have cancel (h g : Space ≃ₜ Space) (inv : Function.LeftInverse g h) (x) : f g (f h x)=x := by
    by_cases mem : x∈range e
    · obtain ⟨p,rfl⟩ := mem; rw [onChart,onChart,inv]
    · rw [show f h x=x from offChart h mem,show f g x=x from offChart g mem]
  have invFix : EqOn H.symm id Kᶜ := fun x hx => H.symm_apply_eq.mpr (fixed hx).symm
  exact ⟨{ toFun := f H, invFun := f H.symm
           left_inv := cancel H H.symm H.symm_apply_apply
           right_inv := cancel H.symm H H.apply_symm_apply
           continuous_toFun := cont H fixed, continuous_invFun := cont H.symm invFix },
         onChart H,offChart H⟩

private theorem shrink_in_chart {e : Space → Space} (he : IsOpenEmbedding e)
    {K T V : Set Space} (ck : IsCompact K)
    (radial : ∀ x∈K, ∀ t∈Icc (0:ℝ) 1, t • x∈K)
    (ct : IsClosed T) (touch : ∀ x∈K, e x∈T → x=0)
    (tip : e 0∈T) (v : IsOpen V) (base : e 0∈V) :
    ∃ G : Space ≃ₜ Space, MapsTo G (e '' K) V ∧ EqOn G id T := by
  obtain ⟨M,bound⟩ := ck.isBounded.exists_norm_le
  let R := M+1
  let Z := e ⁻¹' T ∪ (ball 0 R)ᶜ
  have inBall (x) (hx : x∈K) : x∈ball 0 R :=
    mem_ball_zero_iff.mpr ((bound x hx).trans_lt (lt_add_one M))
  have cz : IsClosed Z := (ct.preimage he.continuous).union isOpen_ball.isClosed_compl
  have contact (x) (hx : x∈K) (hz : x∈Z) : x=0 :=
    hz.elim (touch x hx) (fun off => (off (inBall x hx)).elim)
  obtain ⟨δ,dp,small⟩ := Metric.mem_nhds_iff.mp
    ((v.preimage he.continuous).mem_nhds (show (0:Space)∈e ⁻¹' V from base))
  obtain ⟨H,shrink,fix⟩ := compress_with_fixed_attachment ck radial cz ⟨0,.inl tip⟩ contact dp
  obtain ⟨G,acts,out⟩ := extend_motion he (isCompact_closedBall (0:Space) R) H
    (fun _ off => fix (.inr (fun b => off (ball_subset_closedBall b))))
  refine ⟨G,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [acts]; exact small (shrink hx)
  · intro y hy
    by_cases mem : y∈range e
    · obtain ⟨p,rfl⟩ := mem
      rw [acts,show H p=p from fix (.inl hy)]; rfl
    · exact out mem

private theorem in_center_neighborhood (E : Space ≃ₜ Space) {x : Space} (eq : E x=0)
    {r : ℝ} (rp : 0<r) : x∈E ⁻¹' ball (0:Space) r := by
  simp only [Set.mem_preimage,eq]
  exact mem_ball_self rp

set_option maxHeartbeats 450000 in

theorem span_of_local_disk (J : (ℝ × ℂ) ≃ₜ Space) {S : Set Space} {A : Bool → CircleMap}
    {i : Bool} (std : StandardBandSum S (J ∘ coord) A i)
    (C : ℝ × ℂ → Space) (ec : IsOpenEmbedding C)
    (inside : range (A i) ⊆ C '' bandFlatDisk)
    (apart : Disjoint (range (A (!i))) (C '' bandFlatDisk))
    (contact : ∀ z : Time, J (z.val,0)∈C '' bandFlatDisk → z=face i) :
    ∃ (V : Space ≃ₜ Space) (r : ℝ), (∀ e, range (A e)⊆side V r i e) ∧
      Nonempty (Span (J ∘ coord) V r) := by
  let z0 := face i
  let tip := J (z0.val,0)
  let rail (z : Time) := J (z.val,0)
  have cr : Continuous rail := J.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  have atTip : tip∈range (A i) := by simpa [tip,z0,coord] using! (std.short_sides i (face i,0)).mpr rfl
  obtain ⟨p,hp,center⟩ := inside atTip
  let P := packLinear.toHomeomorph
  let F := (Homeomorph.subRight p).trans P
  let e := C ∘ F.symm
  let K := F '' bandFlatDisk
  have he : IsOpenEmbedding e := ec.comp F.symm.isOpenEmbedding
  have origin : F p=0 := by change packLinear (p-p)=0; rw [sub_self,map_zero]
  have zero : e 0=tip := by change C (F.symm 0)=tip; rw [←origin,F.symm_apply_apply,center]
  have image : e '' K = C '' bandFlatDisk := by
    ext y; constructor
    · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
      exact ⟨q,hq,congrArg C (F.symm_apply_apply q).symm⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨_,⟨q,hq,rfl⟩,congrArg C (F.symm_apply_apply q)⟩
  have flat : bandFlatDisk=({0}:Set ℝ) ×ˢ closedBall (0:ℂ) 1 := by
    ext q; simp only [bandFlatDisk,mem_setOf_eq,mem_prod,mem_singleton_iff,mem_closedBall_zero_iff]
  have ck : IsCompact K := (flat ▸ isCompact_singleton.prod (isCompact_closedBall ..) :
      IsCompact bandFlatDisk).image F.continuous
  have cv : Convex ℝ bandFlatDisk := flat ▸ (convex_singleton (0:ℝ)).prod (convex_closedBall ..)
  have radial (x) (hx : x∈K) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : t • x∈K := by
    obtain ⟨q,hq,rfl⟩ := hx
    refine ⟨(1-t) • p+t • q,cv hp hq (sub_nonneg.mpr ht.2) ht.1 (by ring),?_⟩
    change packLinear ((1-t) • p+t • q-p)=t • packLinear (q-p)
    rw [←map_smul]; congr 1; module
  let T := range (A (!i)) ∪ range rail
  have ct : IsCompact T := (isCompact_range (std.circles_embedded (!i)).continuous).union (isCompact_range cr)
  have touch (x) (hx : x∈K) (ht : e x∈T) : x=0 := by
    have mem : e x∈C '' bandFlatDisk := image ▸ mem_image_of_mem e hx
    rcases ht with other|⟨z,hz⟩
    · exact (disjoint_left.mp apart other mem).elim
    · have atZ : rail z∈C '' bandFlatDisk := by rw [hz]; exact mem
      have eq := contact z atZ
      exact he.injective (hz.symm.trans ((congrArg rail eq).trans zero.symm))
  let E := J.symm.trans ((Homeomorph.subRight ((z0.val,0):ℝ × ℂ)).trans packLinear.toHomeomorph)
  have coords (q : ℝ × ℂ) : E (J q)=Planar.pack (q.1-z0.val) q.2 := by simp [E]
  have base : E tip=0 := by rw [show E tip=Planar.pack (z0.val-z0.val) 0 from coords _]; ext j; fin_cases j <;> simp
  have away : (0:Space)∉E '' range (A (!i)) := by
    rintro ⟨x,hx,h⟩
    exact disjoint_left.mp apart hx (E.injective (h.trans base.symm) ▸ inside atTip)
  obtain ⟨δ,dp,room⟩ := Metric.mem_nhds_iff.mp
    (((isCompact_range (std.circles_embedded (!i)).continuous).image E.continuous).isClosed.isOpen_compl.mem_nhds away)
  let r := min δ 1 / 2
  have rp : 0<r := half_pos (lt_min dp zero_lt_one)
  have small : r<min δ 1 := half_lt_self (lt_min dp zero_lt_one)
  have rd := small.trans_le (min_le_left δ 1)
  have r1 := small.trans_le (min_le_right δ 1)
  let V : Set Space := E ⁻¹' ball (0:Space) r
  have tipT : e 0∈T := by rw [zero]; exact Or.inr ⟨z0,rfl⟩
  have tipV : e 0∈V := in_center_neighborhood E ((congrArg E zero).trans base) rp
  have vOpen : IsOpen V := isOpen_ball.preimage E.continuous
  obtain ⟨G,shrink,fix⟩ := shrink_in_chart (e:=e) (K:=K) (T:=T) (V:=V)
    he ck radial ct.isClosed touch tipT vOpen tipV
  rw [image] at shrink
  let W := G.trans E
  have keep (x) (hx : x∈T) : W x=E x := congrArg E (fix hx)
  have lab (j) : range (A j)⊆side W r i j := by
    intro x hx
    by_cases eq : j=i
    · subst j
      have inner := Set.mem_preimage.mp (shrink (inside hx) : G x∈E ⁻¹' ball (0:Space) r)
      simpa only [side,if_true,mem_preimage,W,Homeomorph.trans_apply] using! inner
    · have flip : j=(!i) := by cases j <;> cases i <;> first | rfl | contradiction
      have other : x∈range (A (!i)) := flip ▸ hx
      simp only [side,if_neg eq,mem_preimage,mem_compl_iff]
      rw [keep x (.inl other)]
      exact fun h => room (closedBall_subset_ball rd h) (mem_image_of_mem E other)
  let c : Time := if i then ⟨r,rp.le,r1.le⟩ else ⟨1-r,by constructor <;> linarith⟩
  apply span_of_one_rail_hit J std W lab c
  intro z hz
  rw [keep (J (z,0)) (.inr ⟨(⟨z,hz⟩:Time),rfl⟩),coords,packed_axis_norm]
  cases i
  · change |z-1|=r ↔ z=1-r
    rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]; constructor <;> intro h <;> linarith
  · change |z-0|=r ↔ z=r
    rw [sub_zero,abs_of_nonneg hz.1]

end
end TrexagonTransfer
