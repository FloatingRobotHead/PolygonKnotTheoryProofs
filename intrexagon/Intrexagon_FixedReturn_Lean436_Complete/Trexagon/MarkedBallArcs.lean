import TrexagonCompat
import MarkedBandMeridians

namespace TrexagonTransfer.MarkedBandBall
open Set Metric Topology Trefoil Trefoil.Tangle Trefoil.Tangle.BandTrim MarkedCrossingChart
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

noncomputable def endX (e : Bool) (r : ℝ) : ℝ := if e then -r else 1+r

noncomputable def capAt (e : Bool) (s : ℝ) : XYZ :=
  (endX e (max 0 (-s) + max 0 (s-1)), max 0 (min 1 s), 0)

private theorem cap_lo (e : Bool) {s : ℝ} (hs : s ≤ 0) :
    capAt e s = (endX e (-s),0,0) := by
  simp [capAt, max_eq_right (show 0 ≤ -s by linarith),max_eq_left (show s-1 ≤ 0 by linarith),
    min_eq_right (show s ≤ 1 by linarith),max_eq_left hs]

private theorem cap_mid (e : Bool) {s : ℝ} (hs : s ∈ Icc 0 1) :
    capAt e s = (endX e 0,s,0) := by
  simp [capAt,max_eq_left (show -s ≤ 0 by linarith [hs.1]),max_eq_left (show s-1 ≤ 0 by linarith [hs.2]),
    min_eq_right hs.2,max_eq_right hs.1]

private theorem cap_hi (e : Bool) {s : ℝ} (hs : 1 ≤ s) :
    capAt e s = (endX e (s-1),1,0) := by
  simp [capAt, max_eq_left (show -s ≤ 0 by linarith),max_eq_right (show 0 ≤ s-1 by linarith),
    min_eq_left hs]

private noncomputable def readCap (e : Bool) (p : XYZ) : ℝ :=
  p.2.1 + (2*p.2.1-1)*(if e then -p.1 else p.1-1)

private theorem read_cap (e : Bool) (s : ℝ) : readCap e (capAt e s) = s := by
  rcases le_total s 0 with lo|lo
  · rw [cap_lo e lo]
    cases e <;> simp [readCap,endX]
  · rcases le_total s 1 with hi|hi
    · rw [cap_mid e ⟨lo,hi⟩]
      cases e <;> simp [readCap,endX]
    · rw [cap_hi e hi]
      cases e <;> simp [readCap,endX] <;> ring

noncomputable def capPath (d : ℝ) (e : Bool) (t : Time) : XYZ := capAt e ((1+2*d)*t.val-d)

theorem cap_embedded {d : ℝ} (hd : 0 < d) (e : Bool) : IsEmbedding (capPath d e) := by
  have cont : Continuous (capPath d e) := by cases e <;> unfold capPath capAt endX <;> simp only [if_true, Bool.false_eq_true,if_false] <;> fun_prop
  apply cont.isClosedEmbedding _ |>.isEmbedding
  intro t u h
  have g := congrArg (readCap e) h
  change readCap e (capAt e _) = readCap e (capAt e _) at g
  simp only [read_cap] at g
  apply Subtype.ext
  exact mul_left_cancel₀ (show 1+2*d ≠ 0 by linarith) (by linarith)

theorem cap_ends {d : ℝ} (hd : 0 < d) (e : Bool) :
    capPath d e 0 = port d (e,false) ∧ capPath d e 1 = port d (e,true) := by
  constructor
  · change capAt e ((1+2*d)*0-d) = _
    rw [mul_zero,zero_sub,cap_lo e (by linarith),neg_neg]
    rfl
  · change capAt e ((1+2*d)*1-d) = _
    rw [mul_one,cap_hi e (by linarith)]
    have h : 1+2*d-d-1=d := by ring
    rw [h]
    rfl

private theorem cap_range {d : ℝ} (hd : 0 < d) (e : Bool) :
    range (capPath d e) = capAt e '' Icc (-d) (1+d) := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨by nlinarith [t.property.1,mul_nonneg hd.le t.property.1],
      by nlinarith [t.property.2,mul_nonneg hd.le (sub_nonneg.mpr t.property.2)]⟩,rfl⟩
  · rintro ⟨s,⟨lo,hi⟩,rfl⟩
    have pos : 0 < 1+2*d := by linarith
    refine ⟨⟨(s+d)/(1+2*d), (div_nonneg (by linarith) pos.le), (div_le_one pos).mpr (by linarith)⟩,?_⟩
    change capAt e ((1+2*d)*((s+d)/(1+2*d))-d) = _
    congr 1
    field_simp <;> ring

private theorem caps_cover {d : ℝ} (hd : 0 < d) :
    box d ∩ caps = range (capPath d false) ∪ range (capPath d true) := by
  rw [cap_range hd,cap_range hd]
  ext p
  constructor
  · rintro ⟨⟨hx,_,_⟩,⟨hr,outside⟩ | ⟨tips,hy,hz⟩⟩
    · have lo := hx.1
      have hi := hx.2
      by_cases left : p.1 ≤ 0
      · right
        rcases hr with low|top
        · refine ⟨p.1,⟨lo,hi⟩,?_⟩
          rw [cap_lo _ left]
          exact Prod.ext (by simp [endX]) low.symm
        · refine ⟨1-p.1,⟨by linarith,by linarith⟩,?_⟩
          rw [cap_hi _ (by linarith)]
          exact Prod.ext (by dsimp [endX]; ring) top.symm
      · left
        have right : 1 ≤ p.1 := le_of_not_gt fun h => outside ⟨by linarith,h.le⟩
        rcases hr with low|top
        · refine ⟨1-p.1,⟨by linarith,by linarith⟩,?_⟩
          rw [cap_lo _ (by linarith)]
          exact Prod.ext (by dsimp [endX]; ring) low.symm
        · refine ⟨p.1,⟨lo,hi⟩,?_⟩
          rw [cap_hi _ right]
          exact Prod.ext (by dsimp [endX]; ring) top.symm
    · rcases tips with left|right
      · refine Or.inr ⟨p.2.1,⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
        rw [cap_mid _ hy]
        exact Prod.ext (by simp [endX,left]) (Prod.ext rfl hz.symm)
      · refine Or.inl ⟨p.2.1,⟨by linarith [hy.1],by linarith [hy.2]⟩,?_⟩
        rw [cap_mid _ hy]
        exact Prod.ext (by simp [endX,right]) (Prod.ext rfl hz.symm)
  · have side (e : Bool) {r y : ℝ} (rr : r ∈ Icc 0 d) (yr : y=0 ∨ y=1) :
        (endX e r,y,(0:ℝ)) ∈ box d ∩ caps := by
      obtain ⟨r0,rd⟩ := rr
      have ey : y ∈ Icc 0 1 := by rcases yr with rfl|rfl <;> norm_num
      have eb : endX e r ∈ Icc (-d) (1+d) := by cases e <;> constructor <;> dsimp [endX] <;> linarith
      refine ⟨⟨eb,⟨by dsimp; linarith [ey.1],by dsimp; linarith [ey.2]⟩,by dsimp; linarith,hd.le⟩,?_⟩
      by_cases zero : r=0
      · exact Or.inr ⟨by cases e <;> simp [endX,zero],ey,rfl⟩
      · refine Or.inl ⟨yr.elim (fun h => Or.inl (Prod.ext h rfl)) (fun h => Or.inr (Prod.ext h rfl)),?_⟩
        intro ⟨a,b⟩
        cases e <;> dsimp [endX] at a b <;> exact zero (by linarith)
    have cover (e : Bool) {s : ℝ} (hs : s ∈ Icc (-d) (1+d)) : capAt e s ∈ box d ∩ caps := by
      rcases le_total s 0 with lo|lo
      · rw [cap_lo e lo]
        exact side e ⟨by linarith,by linarith [hs.1]⟩ (Or.inl rfl)
      · rcases le_total s 1 with hi|hi
        · rw [cap_mid e ⟨lo,hi⟩]
          have eb : endX e 0 ∈ Icc (-d) (1+d) := by cases e <;> constructor <;> dsimp [endX] <;> linarith
          exact ⟨⟨eb,⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith,hd.le⟩,
            Or.inr ⟨by cases e <;> simp [endX],⟨lo,hi⟩,rfl⟩⟩
        · rw [cap_hi e hi]
          exact side e ⟨by linarith,by linarith [hs.2]⟩ (Or.inr rfl)
    rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    exacts [cover false hs,cover true hs]

open private exterior_of_cap from Trefoil.B07PhysicalFrame
open private choose_closed_side from Trefoil.SplitBandEndpointLabels

theorem exterior_strands (J : (ℝ × ℂ) ≃ₜ Space) {K : Set Space} {A : Bool → CircleMap} {i : Bool}
    (std : StandardBandSum K (J ∘ coord) A i) {d : ℝ} (hd : 0 < d)
    (tr : ∀ p ∈ box d, chart J p ∈ range (A false) ∪ range (A true) ↔ p ∈ caps)
    (shared : exterior J d K = exterior J d (range (A false) ∪ range (A true))) :
    ∃ X : Bool → Time → Space, Disjoint (range (X false)) (range (X true)) ∧
      exterior J d K = range (X false) ∪ range (X true) ∧
      ∀ e, IsEmbedding (X e) ∧ X e 0 = chart J (port d (e,true)) ∧
        X e 1 = chart J (port d (e,false)) ∧ range (X e) ⊆ range (A e) ∧
        range (A e) = range (X e) ∪ range (chart J ∘ capPath d e) ∧
        ∀ t, X e t ∈ chart J '' box d ↔ t=0 ∨ t=1 := by
  let C (e : Bool) := chart J ∘ capPath d e
  have ec (e) : IsEmbedding (C e) := (chart J).isEmbedding.comp (cap_embedded hd e)
  have localMem (e) {t : Time} : capPath d e t ∈ box d ∩ caps := by
    rw [caps_cover hd]
    cases e <;> first | exact Or.inl (mem_range_self t) | exact Or.inr (mem_range_self t)
  have inLink (e) : range (C e) ⊆ range (A false) ∪ range (A true) := by
    rintro _ ⟨t,rfl⟩
    exact (tr _ (localMem e (t:=t)).1).mpr (localMem e (t:=t)).2
  have apart (e : Bool) : Disjoint (range (A e)) (range (A (!e))) := by
    cases e <;> first | exact std.circles_disjoint | exact std.circles_disjoint.symm
  have inLabel (e : Bool) : range (C e) ⊆ range (A e) := by
    let q : Time × Time := (face e,0)
    have eq : capAt e 0 = core q := by
      rw [cap_mid _ (show (0:ℝ) ∈ Icc 0 1 by norm_num)]
      cases e <;> simp [q,core,endX,face]
    have mem : core q ∈ range (capPath d e) := by
      rw [cap_range hd,←eq]
      exact ⟨0,⟨by linarith,by linarith⟩,rfl⟩
    have on := (std.short_sides e q).mpr (rfl : q.1 = face e)
    have tip : chart J (core q) ∈ range (A e) := by
      change J (material (core q)) ∈ _
      rw [material_core]
      exact on
    have mc : chart J (core q) ∈ range (C e) := by
      obtain ⟨t,et⟩ := mem
      exact ⟨t,congrArg (chart J) et⟩
    have cover : range (C e) ⊆ range (A e) ∪ range (A (!e)) := by
      cases e <;> simpa [union_comm] using! inLink _
    exact (choose_closed_side (isPreconnected_range (ec e).continuous)
      (isCompact_range (std.circles_embedded e).continuous).isClosed
      (isCompact_range (std.circles_embedded (!e)).continuous).isClosed (apart e) cover).resolve_right
        (fun other => disjoint_left.mp (apart e) tip (other mc))
  choose X emb start finish parts inc using fun e =>
    exterior_of_cap (A e) (C e) (std.circles_embedded e) (ec e) (inLabel e)
  have sub (e) : range (X e) ⊆ range (A e) := (parts e) ▸ subset_union_left
  have top (e) : X e 0 = chart J (port d (e,true)) :=
    (start e).trans (congrArg (chart J) (cap_ends hd e).2)
  have bottom (e) : X e 1 = chart J (port d (e,false)) :=
    (finish e).trans (congrArg (chart J) (cap_ends hd e).1)
  have marks (e u : Bool) : chart J (port d (e,u)) ∈ range (X e) := by
    cases u <;> first | exact ⟨0,top e⟩ | exact ⟨1,bottom e⟩
  have same (e f : Bool) {x : Space} (a : x ∈ range (A e)) (b : x ∈ range (A f)) : e = f := by
    cases e <;> cases f <;> first | rfl | exact (disjoint_left.mp std.circles_disjoint a b).elim |
      exact (disjoint_left.mp std.circles_disjoint b a).elim
  have endOnly (e t) : X e t ∈ chart J '' box d ↔ t=0 ∨ t=1 := by
    constructor
    · rintro ⟨p,hp,eq⟩
      have hA : chart J p ∈ range (A e) := eq ▸ sub e (mem_range_self t)
      have unionMem : chart J p ∈ range (A false) ∪ range (A true) := by cases e <;> tauto
      have hc : p ∈ box d ∩ caps := ⟨hp,(tr p hp).mp unionMem⟩
      rw [caps_cover hd] at hc
      have endpoint (f) (h : p ∈ range (capPath d f)) : t=0 ∨ t=1 := by
        obtain ⟨u,rfl⟩ := h
        obtain rfl := same e f hA (inLabel f (mem_range_self u))
        exact (inc e t u eq.symm).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
      exact hc.elim (endpoint false) (endpoint true)
    · rintro (rfl|rfl)
      · rw [top]
        exact mem_image_of_mem _ ((wall_iff _ _).mp (port_wall hd _)).1
      · rw [bottom]
        exact mem_image_of_mem _ ((wall_iff _ _).mp (port_wall hd _)).1
  have outside (e) : range (X e) ⊆ exterior J d (range (A false) ∪ range (A true)) := by
    rintro _ ⟨t,rfl⟩
    refine ⟨by have m := sub e (mem_range_self t); cases e <;> tauto,?_⟩
    rintro ⟨p,hi,eq⟩
    have hp := interior_subset (box_interior d ▸ hi : p ∈ interior (box d))
    have exclude (k) (h : chart J p = chart J (port d k)) : False := by
      obtain rfl := (chart J).injective h
      exact ((wall_iff _ _).mp (port_wall hd k)).2 hi
    rcases (endOnly e t).mp ⟨p,hp,eq⟩ with rfl|rfl
    · exact exclude _ (eq.trans (top e))
    · exact exclude _ (eq.trans (bottom e))
  refine ⟨X,std.circles_disjoint.mono (sub false) (sub true),?_,
    fun e => ⟨emb e,top e,bottom e,sub e,parts e,endOnly e⟩⟩
  rw [shared]
  apply le_antisymm _ (union_subset (outside false) (outside true))
  rintro x ⟨hx,off⟩
  have split (e) (h : x ∈ range (A e)) : x ∈ range (X false) ∪ range (X true) := by
    rcases (parts e ▸ h : x ∈ range (X e) ∪ range (C e)) with m | ⟨t,rfl⟩
    · cases e <;> tauto
    · have localPoint := localMem e (t:=t)
      have wall := (wall_iff _ _).mpr ⟨localPoint.1,fun hi => off (mem_image_of_mem (chart J) hi)⟩
      obtain ⟨k,hk⟩ := (wall_caps hd ▸ (⟨wall,localPoint.2⟩ : capPath d e t ∈ frontier (box d) ∩ caps) :
        capPath d e t ∈ range (port d))
      have m := marks k.1 k.2
      rw [show (k.1,k.2)=k from rfl,hk] at m
      cases he : k.1 <;> rw [he] at m <;> first | exact Or.inl m | exact Or.inr m
  exact hx.elim (split false) (split true)

end
end TrexagonTransfer.MarkedBandBall
