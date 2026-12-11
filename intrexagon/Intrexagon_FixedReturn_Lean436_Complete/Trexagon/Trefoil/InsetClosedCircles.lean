import TrexagonCompat
import Trefoil.InsetSurgeryCap

namespace Trefoil.Tangle.BandTrim
open Set Topology
noncomputable section
local instance : Fact (0 < (3 : ℝ)) := ⟨by norm_num⟩

private noncomputable def low (t : Time) : Time := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
private noncomputable def high (t : Time) : Time := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem close_two_arcs (X Y : Time → Space) (hx : IsEmbedding X) (hy : IsEmbedding Y)
    (meet : ∀ t u, X t=Y u ↔ (t=0 ∧ u=1) ∨ (t=1 ∧ u=0)) :
    ∃ A : AddCircle (3:ℝ) → Space, IsEmbedding A ∧ range A=range X ∪ range Y := by
  have lc : Continuous low := Continuous.subtype_mk (by change Continuous (fun t : Time => t.val/2); fun_prop) _
  have hc : Continuous high := Continuous.subtype_mk (by change Continuous (fun t : Time => (1+t.val)/2); fun_prop) _
  have li : Function.Injective low := by
    intro x y eq
    have h := congrArg Subtype.val eq
    exact Subtype.ext (by change x.val/2=y.val/2 at h; linarith)
  have hi : Function.Injective high := by
    intro x y eq
    have h := congrArg Subtype.val eq
    exact Subtype.ext (by change (1+x.val)/2=(1+y.val)/2 at h; linarith)
  have lh (t u : Time) : X (low t)=X (high u) ↔ t=1 ∧ u=0 := by
    constructor
    · intro eq
      have h := congrArg Subtype.val (hx.injective eq)
      change t.val/2=(1+u.val)/2 at h
      exact ⟨Subtype.ext (by change t.val=1; linarith [t.property.2,u.property.1]),
        Subtype.ext (by change u.val=0; linarith [t.property.2,u.property.1])⟩
    · rintro ⟨rfl,rfl⟩
      exact congrArg X (Subtype.ext (by norm_num [low,high]))
  have hm (t u : Time) : X (high t)=Y u ↔ t=1 ∧ u=0 := by
    rw [meet]
    constructor
    · rintro (⟨bad,_⟩|⟨eq,hu⟩)
      · have h := congrArg Subtype.val bad
        change (1+t.val)/2=0 at h
        linarith [t.property.1]
      · exact ⟨hi (eq.trans (Subtype.ext (by norm_num [high]) : high 1=1).symm),hu⟩
    · rintro ⟨rfl,rfl⟩
      exact .inr ⟨Subtype.ext (by norm_num [high]),rfl⟩
  have lm (t u : Time) : Y t=X (low u) ↔ t=1 ∧ u=0 := by
    rw [eq_comm,meet]
    constructor
    · rintro (⟨eq,ht⟩|⟨bad,_⟩)
      · exact ⟨ht,li (eq.trans (Subtype.ext (by norm_num [low]) : low 0=0).symm)⟩
      · have h := congrArg Subtype.val bad
        change u.val/2=1 at h
        linarith [u.property.2]
    · rintro ⟨rfl,rfl⟩
      exact .inl ⟨Subtype.ext (by norm_num [low]),rfl⟩
  obtain ⟨emb,trace⟩ := triangle_circle (X ∘ low) (X ∘ high) Y (hx.continuous.comp lc)
    (hx.continuous.comp hc) hy.continuous (hx.injective.comp li) (hx.injective.comp hi) hy.injective lh hm lm
  refine ⟨_,emb,trace.trans (congrArg (· ∪ range Y) ?_)⟩
  apply Subset.antisymm (union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _))
  rintro _ ⟨t,rfl⟩
  by_cases h : 2*t.val≤1
  · let u : Time := ⟨2*t.val,by exact ⟨by linarith [t.property.1],h⟩⟩
    exact .inl ⟨u,congrArg X (Subtype.ext (by dsimp [low,u]; ring))⟩
  · let u : Time := ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩
    exact .inr ⟨u,congrArg X (Subtype.ext (by dsimp [high,u]; ring))⟩

noncomputable def mirror (e : Bool) (z : Time) : Time :=
  if e then z else ⟨1-z.val,by constructor <;> linarith [z.property.1,z.property.2]⟩

@[simp] theorem mirror_twice (e : Bool) (z : Time) : mirror e (mirror e z)=z := by
  cases e <;> apply Subtype.ext <;> simp [mirror]

theorem mirror_injective (e : Bool) : Function.Injective (mirror e) :=
  (show Function.LeftInverse (mirror e) (mirror e) from mirror_twice e).injective

theorem mirror_continuous (e : Bool) : Continuous (mirror e) := by
  cases e
  · exact Continuous.subtype_mk (by change Continuous (fun z : Time => 1-z.val); fun_prop) _
  · exact continuous_id

@[simp] theorem mirror_zero (e : Bool) : mirror e 0=MarkedCrossingChart.face e := by
  cases e <;> apply Subtype.ext <;> simp [mirror,MarkedCrossingChart.face]

noncomputable def rescale (d z : Time) : Time := ⟨d.val*z.val,mul_nonneg d.property.1 z.property.1,
  (mul_le_of_le_one_right d.property.1 z.property.2).trans d.property.2⟩

@[simp] theorem rescale_zero (d : Time) : rescale d 0=0 := Subtype.ext (mul_zero _)
@[simp] theorem rescale_one (d : Time) : rescale d 1=d := Subtype.ext (mul_one _)

noncomputable def wingMap (e : Bool) (d : Time) (q : Time × Time) : Time × Time :=
  (mirror e (rescale d q.1),q.2)

theorem wing_embedding (e : Bool) (d : Time) (hd : 0<d) : IsEmbedding (wingMap e d) := by
  have cont : Continuous (rescale d) := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
  have c := ((mirror_continuous e).comp (cont.comp continuous_fst)).prodMk (continuous_snd (X:=Time) (Y:=Time))
  apply (c.isClosedEmbedding ?_).isEmbedding
  intro p q eq
  have h := congrArg Subtype.val ((mirror_injective e) (congrArg Prod.fst eq))
  have second := congrArg (fun v : Time × Time => v.2) eq
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (ne_of_gt (show 0<d.val from hd)) h)) second

noncomputable def wing (e : Bool) (d : Time) (p : Time × Time) : Prop := mirror e p.1 ≤ d

noncomputable def rim (e : Bool) (d : Time) (p : Time × Time) : Prop :=
  wing e d p ∧ (p.2=0 ∨ mirror e p.1=d ∨ p.2=1)

theorem rim_iff (e : Bool) (d : Time) (hd : 0<d) (p : Time × Time) :
    p∈range (wingMap e d ∘ detour) ↔ rim e d p := by
  have dp : 0<d.val := hd
  have inj : Function.Injective (rescale d) := fun _ _ eq =>
    Subtype.ext (mul_left_cancel₀ dp.ne' (congrArg Subtype.val eq))
  constructor
  · rintro ⟨t,rfl⟩
    let u := detour t
    change mirror e (mirror e (rescale d u.1))≤d ∧
      (u.2=0 ∨ mirror e (mirror e (rescale d u.1))=d ∨ u.2=1)
    rw [mirror_twice]
    refine ⟨mul_le_of_le_one_right dp.le u.1.property.2,?_⟩
    rcases (detour_range u).1 (mem_range_self t) with h|h|h
    · exact .inl h
    · exact .inr (.inl (h ▸ rescale_one d))
    · exact .inr (.inr h)
  · rintro ⟨hz,edge⟩
    let v : Time := ⟨(mirror e p.1).val/d.val,div_nonneg (mirror e p.1).property.1 dp.le,(div_le_one dp).2 hz⟩
    have eq : rescale d v=mirror e p.1 := Subtype.ext (by dsimp [rescale,v]; field_simp)
    have mark : v=1 ↔ mirror e p.1=d := ⟨fun h => eq.symm.trans (h ▸ rescale_one d),
      fun h => inj (eq.trans (h.trans (rescale_one d).symm))⟩
    obtain ⟨t,ht⟩ := (detour_range (v,p.2)).2 (edge.imp_right (fun h => h.imp mark.mpr id))
    refine ⟨t,?_⟩
    change wingMap e d (detour t)=p
    rw [ht]
    exact Prod.ext ((congrArg (mirror e) eq).trans (mirror_twice e p.1)) rfl

end
end Trefoil.Tangle.BandTrim
