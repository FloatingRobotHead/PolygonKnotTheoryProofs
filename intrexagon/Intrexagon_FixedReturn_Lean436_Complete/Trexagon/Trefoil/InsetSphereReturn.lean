import TrexagonCompat
import Trefoil.InsetBandIncidence
import Trefoil.InsetWingCompression

namespace Trefoil.Tangle.BandTrim
open Set Filter Metric Topology
open scoped Topology
noncomputable section

private noncomputable def reflect : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun p := (1-p.1,p.2)
  invFun p := (1-p.1,p.2)
  left_inv p := Prod.ext (by dsimp; ring) rfl
  right_inv p := Prod.ext (by dsimp; ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def oriented (e : Bool) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) := if e then Homeomorph.refl _ else reflect

private theorem orient_coord (e : Bool) (p : Time × Time) :
    oriented e (coord p)=coord (mirror e p.1,p.2) := by cases e <;> rfl

private theorem orient_symm (e : Bool) : (oriented e).symm=oriented e := by cases e <;> rfl

private theorem opposite_wings (e : Bool) (d : Time) (sm : d.val<1/2) (p : Time × Time)
    (h : wing e d p) : d≤mirror (!e) p.1 := by
  cases e
  · change 1-p.1.val≤d.val at h
    change d.val≤p.1.val
    linarith
  · change p.1.val≤d.val at h
    change d.val≤1-p.1.val
    linarith

section
variable {S : Set Space} {B : Time × Time → Space} {A : Bool → CircleMap} {X : Bool → Time → Space}
variable (F : Frame S B A X) (J : (ℝ × ℂ) ≃ₜ Space) (rect : ∀ p, J (coord p)=B p)
include F rect

private theorem one_wing (closed : IsClosed S) (e : Bool) (d : Time) (hd : 0<d)
    {V : Set Space} (op : IsOpen V) (rim_in : B '' {p | rim e d p} ⊆ V) :
    ∃ H : Space ≃ₜ Space, (∀ x∈S, H x=x) ∧
      (∀ p : ℝ × ℂ, d.val≤(oriented e p).1 → H (J p)=J p) ∧
      ∀ p, wing e d p → H (B p)∈V ∧ ∃ q, wing e d q ∧ H (B p)=B q := by
  let K := (oriented e).trans J
  let Y := range (fun u : Time => (u.val:ℂ))
  have cy : IsCompact Y := isCompact_range (Complex.continuous_ofReal.comp continuous_subtype_val)
  have eval (z u : Time) : K (z.val,(u.val:ℂ))=B (mirror e z,u) :=
    (congrArg J (orient_coord e (z,u))).trans (rect (mirror e z,u))
  have inner (y : ℂ) (hy : y∈Y) : (d.val,y)∈K ⁻¹' V := by
    obtain ⟨u,rfl⟩ := hy
    change K (d.val,(u.val:ℂ))∈V
    rw [eval]
    exact rim_in ⟨(mirror e d,u),⟨(mirror_twice e d).le,.inr (.inl (mirror_twice e d))⟩,rfl⟩
  have keep (y : ℂ) (hy : y∈Y) (hit : ∃ z∈Icc (0:ℝ) d.val, (z,y)∈K ⁻¹' S) :
      ∀ z∈Icc (0:ℝ) d.val, (z,y)∈K ⁻¹' V := by
    obtain ⟨u,rfl⟩ := hy
    obtain ⟨z,hz,h⟩ := hit
    let t : Time := ⟨z,hz.1,hz.2.trans d.property.2⟩
    have old : B (mirror e t,u)∈S := (eval t u) ▸ h
    have rail := (F.trace _).1 old
    intro v hv
    let w : Time := ⟨v,hv.1,hv.2.trans d.property.2⟩
    change K (w.val,(u.val:ℂ))∈V
    rw [eval]
    exact rim_in ⟨(mirror e w,u),⟨show mirror e (mirror e w)≤d from (mirror_twice e w).le.trans (show w≤d from hv.2),
      rail.imp_right Or.inr⟩,rfl⟩
  obtain ⟨G,fixS,fixFar,ys,room⟩ := compress_wing (show 0<d.val from hd) cy
    (op.preimage K.continuous) (closed.preimage K.continuous) inner keep
  let H := K.symm.trans (G.trans K)
  have acts (p : ℝ × ℂ) : H (K p)=K (G p) := by
    change K (G (K.symm (K p)))=_
    rw [K.symm_apply_apply]
  have rev (p : ℝ × ℂ) : K (oriented e p)=J p := by
    change J (oriented e (oriented e p))=_
    exact congrArg J (by simpa only [orient_symm] using! (oriented e).symm_apply_apply p)
  refine ⟨H,?_,?_,?_⟩
  · intro x hx
    let p := K.symm x
    have h : K p=x := K.apply_symm_apply x
    rw [←h,acts,fixS p (show K p∈S from h ▸ hx)]
  · intro p hp
    rw [←rev p,acts,fixFar _ hp]
  · intro p hp
    let t := mirror e p.1
    have h : K (t.val,(p.2.val:ℂ))=B p := (eval t p.2).trans (congrArg B (Prod.ext (mirror_twice e p.1) rfl))
    obtain ⟨bounds,win⟩ := room t.val ⟨t.property.1,hp⟩ _ (mem_range_self p.2)
    let v : Time := ⟨_,bounds.1,bounds.2.trans d.property.2⟩
    have eq : G (t.val,(p.2.val:ℂ))=(v.val,(p.2.val:ℂ)) := Prod.ext rfl (ys _)
    rw [←h,acts]
    exact ⟨win,(mirror e v,p.2),show mirror e (mirror e v)≤d from (mirror_twice e v).le.trans (show v≤d from bounds.2),
      (congrArg K eq).trans (eval v p.2)⟩

theorem Frame.restore_wings (closed : IsClosed S) (d : Time) (hd : 0<d) (sm : d.val<1/2)
    (V : Bool → Set Space) (op : ∀ e, IsOpen (V e))
    (contained : ∀ e, range (X e) ∪ B '' {p | rim e d p} ⊆ V e) :
    ∃ H : Space ≃ₜ Space, (∀ x∈S, H x=x) ∧
      (∀ p : ℝ × ℂ, d.val≤p.1 → p.1≤(far d).val → H (J p)=J p) ∧
      (∀ e p, wing e d p → H (B p)∈V e) ∧
      ∀ e, MapsTo H (range (A e)) (V e) := by
  choose He keeps slab endmem using fun e => one_wing F J rect closed e d hd (op e)
    (fun x hx => contained e (Or.inr hx))
  let H := (He true).trans (He false)
  have fixed (x : Space) (hx : x∈S) : H x=x := by
    change He false (He true x)=x; rw [keeps true x hx,keeps false x hx]
  have stays (e : Bool) (p : Time × Time) (h : d≤mirror e p.1) : He e (B p)=B p := by
    rw [←rect p]
    apply slab
    rw [orient_coord]
    exact h
  have wings (e : Bool) (p : Time × Time) (hp : wing e d p) : H (B p)∈V e := by
    change He false (He true (B p))∈_
    cases e
    · rw [stays true p (opposite_wings false d sm p hp)]
      exact (endmem false p hp).1
    · obtain ⟨mem,q,hq,atq⟩ := endmem true p hp
      rw [atq,stays false q (opposite_wings true d sm q hq)]
      exact atq ▸ mem
  refine ⟨H,fixed,?_,wings,?_⟩
  · intro p left right
    change He false (He true (J p))=J p
    rw [slab true p left,slab false p (by change d.val≤1-p.1; change p.1≤1-d.val at right; linarith)]
  · intro e x hx
    rw [F.components] at hx
    rcases hx with outer|⟨u,rfl⟩
    · rw [fixed x (F.exterior e outer)]
      exact contained e (.inl outer)
    · exact wings e _ (show mirror e (MarkedCrossingChart.face e)≤d from
        ((mirror_zero e) ▸ mirror_twice e 0) ▸ d.property.1)
end

end
end Trefoil.Tangle.BandTrim
