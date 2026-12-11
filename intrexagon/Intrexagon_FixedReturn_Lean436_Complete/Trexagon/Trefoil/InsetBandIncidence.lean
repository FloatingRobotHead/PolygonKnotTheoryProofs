import TrexagonCompat
import Trefoil.InsetPhysicalFrame

namespace Trefoil.Tangle.BandTrim
open Set Topology MarkedCrossingChart
noncomputable section

noncomputable def far (d : Time) : Time := mirror false d

theorem ordered {d : Time} (small : d.val<1/2) : d<far d := by
  change d.val<1-d.val
  linarith

noncomputable def core (d : Time) (small : d.val<1/2) (p : Time × Time) : Time × Time :=
  (inset d (far d) (ordered small) p.1,p.2)

private theorem core_coord {d : Time} {small : d.val<1/2} (p : Time × Time) :
    (core d small p).1.val=d.val+(1-2*d.val)*p.1.val := by
  change d.val+(1-d.val-d.val)*p.1.val=_
  ring

theorem core_embedding (d : Time) (small : d.val<1/2) : IsEmbedding (core d small) := by
  have c : Continuous (fun p : Time × Time => (core d small p).1) := Continuous.subtype_mk
    (show Continuous (fun p : Time × Time => d.val+((far d).val-d.val)*p.1.val) by fun_prop) _
  apply (c.prodMk continuous_snd |>.isClosedEmbedding ?_).isEmbedding
  intro p q eq
  have hz := congrArg (fun v : Time × Time => v.1.val) eq
  have hu := congrArg (fun v : Time × Time => v.2) eq
  change (core d small p).1.val=(core d small q).1.val at hz
  rw [core_coord,core_coord] at hz
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (by linarith : 1-2*d.val≠0) (add_left_cancel hz))) hu

theorem core_range (d : Time) (small : d.val<1/2) (p : Time × Time) :
    p∈range (core d small) ↔ d≤p.1 ∧ p.1≤far d := by
  constructor
  · rintro ⟨q,rfl⟩; exact inset_bounds d (far d) (ordered small) q.1
  · rintro ⟨lo,hi⟩
    let L := 1-2*d.val
    have pos : 0<L := by dsimp [L]; linarith
    let z : Time := ⟨(p.1.val-d.val)/L, div_nonneg (sub_nonneg.mpr lo) pos.le,
      (div_le_one pos).2 (by change p.1.val≤1-d.val at hi; dsimp [L]; linarith)⟩
    refine ⟨(z,p.2),Prod.ext (Subtype.ext ?_) rfl⟩
    rw [core_coord]
    change d.val+L*((p.1.val-d.val)/L)=p.1.val
    field_simp <;> ring

theorem core_face (d : Time) (small : d.val<1/2) (e : Bool) (p : Time × Time) :
    mirror e (core d small p).1=d ↔ p.1=face e := by
  have pos : 0<1-2*d.val := by linarith
  rw [Subtype.ext_iff,Subtype.ext_iff]
  cases e
  · change 1-(core d small p).1.val=d.val ↔ p.1.val=1
    rw [core_coord]
    constructor
    · intro h
      apply mul_left_cancel₀ pos.ne'
      linarith
    · intro h; rw [h]; ring
  · change (core d small p).1.val=d.val ↔ p.1.val=0
    rw [core_coord]
    constructor
    · intro h
      exact (mul_eq_zero.mp (by linarith : (1-2*d.val)*p.1.val=0)).resolve_left pos.ne'
    · intro h; rw [h]; ring

theorem core_wing (d : Time) (small : d.val<1/2) (e : Bool) (p : Time × Time) :
    wing e d (core d small p) ↔ p.1=face e := by
  have bounds := inset_bounds d (far d) (ordered small) p.1
  have lower : d≤mirror e (core d small p).1 := by
    cases e
    · change d.val≤1-(core d small p).1.val
      have upper : (core d small p).1.val≤1-d.val := bounds.2
      linarith
    · exact bounds.1
  exact (show wing e d (core d small p) ↔ mirror e (core d small p).1=d from
    ⟨fun h => le_antisymm h lower,fun h => h.le⟩).trans (core_face d small e p)

theorem core_excludes_face (d : Time) (hd : 0<d) (small : d.val<1/2) (p : Time × Time) (e : Bool) :
    (core d small p).1≠face e := by
  obtain ⟨l,r⟩ := inset_bounds d (far d) (ordered small) p.1
  have zero : (0:Time)<(core d small p).1 := lt_of_lt_of_le hd l
  have one : (core d small p).1<(1:Time) := lt_of_le_of_lt r (by change 1-d.val<1; linarith [show 0<d.val from hd])
  cases e
  · exact one.ne
  · exact zero.ne'

private theorem in_rim_at_original_face (e : Bool) (d u : Time) (hu : u=0 ∨ u=1) :
    rim e d (face e,u) := by
  have eq : mirror e (face e)=0 := (mirror_zero e) ▸ mirror_twice e 0
  exact ⟨show mirror e (face e)≤d from eq ▸ d.property.1,hu.imp_right Or.inr⟩

section
variable {S : Set Space} {B : Time × Time → Space} {A : Bool → CircleMap} {X : Bool → Time → Space}
variable (F : Frame S B A X)
include F

theorem Frame.inset_circles (d : Time) (hd : 0<d) :
    ∃ A' : Bool → CircleMap, (∀ e, IsEmbedding (A' e)) ∧
      ∀ e, range (A' e)=range (X e) ∪ B '' {p | rim e d p} := by
  have per (e : Bool) : ∃ A' : CircleMap, IsEmbedding A' ∧
      range A'=range (X e) ∪ B '' {p | rim e d p} := by
    let P := wingMap e d ∘ detour
    let Y := B ∘ P
    have pe : IsEmbedding P := (wing_embedding e d hd).comp detour_embedding
    have first : P 0=(face e,0) := by simp [P,wingMap]
    have last : P 1=(face e,1) := by simp [P,wingMap]
    have meet (t u : Time) : X e t=Y u ↔ (t=0 ∧ u=1) ∨ (t=1 ∧ u=0) := by
      constructor
      · intro eq
        have hit := (F.incidence e (P u)).1 ⟨t,eq⟩
        rcases hit.2 with low|hi
        · have ends : P u=(face e,0) := Prod.ext hit.1 low
          have same := pe.injective (ends.trans first.symm)
          have eqt := (F.arc_emb e).injective ((eq.trans (congrArg B ends)).trans (F.finish e).symm)
          exact .inr ⟨eqt,same⟩
        · have ends : P u=(face e,1) := Prod.ext hit.1 hi
          have same := pe.injective (ends.trans last.symm)
          have eqt := (F.arc_emb e).injective ((eq.trans (congrArg B ends)).trans (F.start e).symm)
          exact .inl ⟨eqt,same⟩
      · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact (F.start e).trans (congrArg B last.symm)
        · exact (F.finish e).trans (congrArg B first.symm)
    obtain ⟨A',emb,cover⟩ := close_two_arcs _ _ (F.arc_emb e) (F.band_emb.comp pe) meet
    have same : range Y=B '' {p | rim e d p} := by
      rw [show range Y=B '' range P from range_comp B P]
      exact congrArg (B '' ·) (Set.ext (rim_iff e d hd))
    exact ⟨A',emb,cover.trans (congrArg (range (X e) ∪ ·) same)⟩
  choose A' h using per
  exact ⟨A',fun e => (h e).1,fun e => (h e).2⟩

theorem Frame.inset_surgery (d : Time) (hd : 0<d) (small : d.val<1/2)
    (A' : Bool → CircleMap) (parts : ∀ e, range (A' e)=range (X e) ∪ B '' {p | rim e d p}) :
    let T := core d small
    bandSmoothing (B ∘ T) S=range (A' false) ∪ range (A' true) ∧
    bandSmoothing ((B ∘ T) ∘ Prod.swap) (range (A' false) ∪ range (A' true))=S ∧
      ∀ e p, (B ∘ T) p∈range (A' e) ↔ p.1=face e := by
  let T := core d small
  have inj := F.band_emb.injective
  have atCore (p : Time × Time) : B p∈range (B ∘ T) ↔ p∈range T := by
    constructor
    · rintro ⟨q,h⟩; exact ⟨q,inj h⟩
    · rintro ⟨q,rfl⟩; exact mem_range_self q
  have on (x : Space) : x∈range (A' false) ∪ range (A' true) ↔ ∃ e, x∈range (A' e) := by
    constructor
    · rintro (h|h); exact ⟨false,h⟩; exact ⟨true,h⟩
    · rintro ⟨e,h⟩; cases e; exact .inl h; exact .inr h
  have foot (e : Bool) (p : Time × Time) : (B ∘ T) p∈range (A' e) ↔ p.1=face e := by
    rw [parts]
    constructor
    · rintro (hx|⟨q,hq,h⟩)
      · exact (core_excludes_face d hd small p e ((F.incidence e _).1 hx).1).elim
      · have same : q=T p := inj h
        subst q
        exact (core_wing d small e p).1 hq.1
    · intro eq
      exact .inr ⟨T p,⟨(core_wing d small e p).2 eq,.inr (.inl ((core_face d small e p).2 eq))⟩,rfl⟩
  have surgery : bandSmoothing (B ∘ T) S=range (A' false) ∪ range (A' true) := by
    ext x
    rw [on]
    constructor
    · rintro (⟨knot,off⟩|⟨q,hq,rfl⟩)
      · by_cases orig : x∈range B
        · obtain ⟨p,rfl⟩ := orig
          have outside := mt (atCore p).2 off
          have limits := mt (core_range d small p).2 outside
          have rails := (F.trace p).1 knot
          by_cases early : p.1≤d
          · exact ⟨true,(parts true).ge (.inr ⟨p,⟨early,rails.imp_right Or.inr⟩,rfl⟩)⟩
          · have past : far d<p.1 := lt_of_not_ge (fun h => limits ⟨(le_of_not_ge early),h⟩)
            have late : mirror false p.1≤d := by
              change 1-p.1.val≤d.val
              change 1-d.val<p.1.val at past
              linarith
            exact ⟨false,(parts false).ge (.inr ⟨p,⟨late,rails.imp_right Or.inr⟩,rfl⟩)⟩
        · obtain ⟨e,h⟩ := F.outside x knot orig
          exact ⟨e,(parts e).ge (.inl h)⟩
      · rcases hq with l|r
        · exact ⟨true,(foot true q).2 l⟩
        · exact ⟨false,(foot false q).2 r⟩
    · rintro ⟨e,h⟩
      rcases (parts e).le h with ext|⟨p,hp,rfl⟩
      · left
        refine ⟨F.exterior e ext,?_⟩
        rintro ⟨q,rfl⟩
        exact core_excludes_face d hd small q e ((F.incidence e _).1 ext).1
      · by_cases core : p∈range T
        · obtain ⟨q,rfl⟩ := core
          have eq := (core_wing d small e q).1 hp.1
          refine .inr ⟨q,?_,rfl⟩
          cases e
          · exact .inr eq
          · exact .inl eq
        · have rail : p.2=0 ∨ p.2=1 := by
            rcases hp.2 with l|atcap|r
            · exact .inl l
            · exfalso
              apply core
              apply (core_range d small p).2
              have ord := (ordered small).le
              cases e
              · have hv := congrArg Subtype.val atcap
                change 1-p.1.val=d.val at hv
                change d.val≤p.1.val ∧ p.1.val≤1-d.val
                constructor <;> linarith
              · change p.1=d at atcap
                rw [atcap]; exact ⟨le_rfl,ord⟩
            · exact .inr r
          exact .inl ⟨(F.trace _).2 rail,mt (atCore p).1 core⟩
  refine ⟨surgery,surgery ▸ (band_surgery_inverse (inj.comp (core_embedding d small).injective)
    (fun p => F.trace (T p))).2,foot⟩

end
end
end Trefoil.Tangle.BandTrim
