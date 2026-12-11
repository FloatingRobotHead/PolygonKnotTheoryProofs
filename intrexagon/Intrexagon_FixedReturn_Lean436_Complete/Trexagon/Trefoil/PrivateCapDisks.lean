import TrexagonCompat
import Trefoil.PrivateCapStrips

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle Topology
open scoped Topology
noncomputable section

noncomputable def capTriangle : Set (ℝ × ℝ) := {v | v.1∈Icc (0:ℝ) 1 ∧ 0≤v.2 ∧ v.2≤1-v.1}

noncomputable def triangleMark (p : Time × Time) : capTriangle :=
  ⟨(p.1.val,(1-p.1.val)*p.2.val),p.1.property,
    mul_nonneg (sub_nonneg.mpr p.1.property.2) p.2.property.1,
    by simpa using! mul_le_mul_of_nonneg_left p.2.property.2 (sub_nonneg.mpr p.1.property.2)⟩

private theorem mark_continuous : Continuous triangleMark :=
  Continuous.subtype_mk (by fun_prop) _

private theorem mark_surjective : Function.Surjective triangleMark := by
  rintro ⟨⟨x,y⟩,hx,hy,top⟩
  rcases lt_or_eq_of_le hx.2 with lt | rfl
  · have pos : 0<1-x := sub_pos.mpr lt
    refine ⟨(⟨x,hx⟩,⟨y/(1-x),div_nonneg hy pos.le,(div_le_one pos).mpr top⟩),Subtype.ext (Prod.ext rfl ?_)⟩
    change (1-x)*(y/(1-x))=y
    field_simp
  · have zero : y=0 := le_antisymm (by simpa using! top) hy
    subst y
    exact ⟨(1,0),Subtype.ext (Prod.ext rfl (by simp [triangleMark]))⟩

private theorem mark_kernel (u v : Time × Time) :
    triangleMark u=triangleMark v ↔ u.1=v.1 ∧ (u.2=v.2 ∨ u.1=1) := by
  constructor
  · intro eq
    have first : u.1=v.1 := Subtype.ext (congrArg (fun w : capTriangle => w.val.1) eq)
    have second := congrArg (fun w : capTriangle => w.val.2) eq
    change (1-(u.1:ℝ))*(u.2:ℝ)=(1-(v.1:ℝ))*(v.2:ℝ) at second
    rw [←first] at second
    by_cases tip : u.1=1
    · exact ⟨first,.inr tip⟩
    · have nz : 1-(u.1:ℝ)≠0 := sub_ne_zero.mpr (fun e => tip (Subtype.ext e.symm))
      exact ⟨first,.inl (Subtype.ext (mul_left_cancel₀ nz second))⟩
  · rintro ⟨first,other|tip⟩
    · rw [Prod.ext first other]
    · apply Subtype.ext
      apply Prod.ext (congrArg Subtype.val first)
      simp [triangleMark,←first,tip]

namespace CapData
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}
variable {i : Fin P.index.m} {z : Marks} (C : P.CapData i z)

noncomputable def level (b : Bool) (s : Time) : Time :=
  if b then ⟨1-(s:ℝ)*(1-C.right.val),by
    have ps := mul_nonneg s.property.1 (sub_nonneg.mpr C.right.property.2)
    have hs := mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.mpr C.right.property.2)
    constructor <;> nlinarith [C.right.property.1]⟩
  else ⟨(s:ℝ)*C.left.val,mul_nonneg s.property.1 C.left.property.1,
    (mul_le_mul_of_nonneg_right s.property.2 C.left.property.1).trans (by simpa using! C.left.property.2)⟩

theorem level_mem (b : Bool) (s : Time) : C.level b s∈C.slab b := by
  cases b
  · exact ⟨(C.level false s).property.1,by
      change (s:ℝ)*C.left.val≤C.left.val
      simpa using! mul_le_mul_of_nonneg_right s.property.2 C.left.property.1⟩
  · exact ⟨by
      change C.right.val≤1-(s:ℝ)*(1-C.right.val)
      have h := mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.mpr C.right.property.2)
      linarith, (C.level true s).property.2⟩

private theorem level_inj (b : Bool) : Function.Injective (C.level b) := by
  intro x y eq
  have e := congrArg Subtype.val eq
  cases b
  · exact Subtype.ext (mul_right_cancel₀ (ne_of_gt (show 0<C.left.val from C.order.1)) e)
  · change 1-(x:ℝ)*(1-C.right.val)=1-(y:ℝ)*(1-C.right.val) at e
    exact Subtype.ext (mul_right_cancel₀ (ne_of_gt (sub_pos.mpr (show C.right.val<1 from C.order.2.2))) (by linarith : (x:ℝ)*_= (y:ℝ)*(1-C.right.val)))

private theorem level_end (b : Bool) : C.level b 1=C.tip b := by
  apply Subtype.ext
  cases b <;> simp [level,tip]

private theorem level_continuous (b : Bool) : Continuous (C.level b) := by
  cases b <;> apply Continuous.subtype_mk <;> fun_prop

theorem embedded_cap_disks (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) :
    ∃ disk : Bool → capTriangle → Space,
      (∀ b, IsEmbedding (disk b)) ∧
      (∀ b (s u : Time), disk b (triangleMark (s,u)) = fiber (P:=P) (i:=i) (z:=z) b (C.level b s) u) ∧
      Disjoint (range (disk false)) (range (disk true)) := by
  let surface (b : Bool) (w : Time × Time) := fiber (P:=P) (i:=i) (z:=z) b (C.level b w.1) w.2
  have kernel (b) (u v : Time × Time) : surface b u=surface b v ↔ triangleMark u=triangleMark v := by
    rw [mark_kernel]
    have data := C.fiber_geometry G cut b (C.level b u.1) (C.level_mem b u.1)
    constructor
    · intro eq
      have first := C.level_inj b (data.2.2.2.1 _ _ _ eq)
      have e : fiber (P:=P) (i:=i) (z:=z) b (C.level b u.1) u.2 = fiber (P:=P) (i:=i) (z:=z) b (C.level b u.1) v.2 := by
        simpa only [surface,←first] using! eq
      exact ⟨first,((data.2.2.2.2 _ _).mp e).imp_right (fun h => C.level_inj b (h.trans (C.level_end b).symm))⟩
    · rintro ⟨first,other⟩
      change fiber _ _ _=fiber _ _ _
      rw [←first]
      exact (data.2.2.2.2 _ _).mpr (other.imp_right (fun (h : u.1=1) => (congrArg (C.level b) h).trans (C.level_end b)))
  let preimage (v : capTriangle) := (mark_surjective v).choose
  have pre (v : capTriangle) : triangleMark (preimage v)=v := (mark_surjective v).choose_spec
  let disk (b : Bool) (v : capTriangle) := surface b (preimage v)
  have factor (b) (w : Time × Time) : disk b (triangleMark w)=surface b w := (kernel b _ _).mpr (pre _)
  have quotient := mark_continuous.isClosedMap.isQuotientMap mark_continuous mark_surjective
  letI : CompactSpace capTriangle := ⟨mark_surjective.range_eq ▸ isCompact_range mark_continuous⟩
  have embed (b : Bool) : IsEmbedding (disk b) := by
    have cont : Continuous (disk b) := quotient.continuous_iff.mpr (by
      have surface_cont : Continuous (surface b) := (fiber_continuous (P:=P) (i:=i) (z:=z) b).comp
        (((C.level_continuous b).comp continuous_fst).prodMk continuous_snd)
      exact (show (disk b) ∘ triangleMark = surface b from funext (factor b)) ▸ surface_cont)
    refine (cont.isClosedEmbedding ?_).isEmbedding
    intro x y eq
    exact (pre x).symm.trans (((kernel b _ _).mp eq).trans (pre y))
  refine ⟨disk,embed,fun b s u => factor b (s,u),?_⟩
  apply disjoint_left.mpr
  rintro x ⟨p,rfl⟩ ⟨q,eq⟩
  have in_strip (b) (z' : capTriangle) :
      disk b z'∈⋃ v∈C.slab b, range (fiber (P:=P) (i:=i) (z:=z) b v) :=
    mem_iUnion₂.mpr ⟨_,C.level_mem b (preimage z').1,_,rfl⟩
  exact disjoint_left.mp C.strips_disjoint (in_strip false p) (eq ▸ in_strip true q)
end CapData
end
end Trefoil.Nondevelopable.WallData.ProtectedCube
