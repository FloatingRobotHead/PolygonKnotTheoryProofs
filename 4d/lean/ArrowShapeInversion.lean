module

public import KnotRemanence.GPVCompression
public import KnotRemanence.SubdiagramInversion
public section
namespace KnotRemanence.ArrowShape
open Finset
noncomputable section

variable {A B G : Type*} [AddCommGroup G]

/-- The enumeration is used only to construct a representative of a quotient. -/
private def enumFin (s : Finset A) : Fin s.card ≃ s :=
  (Equiv.cast (by simp : Fin s.card = Fin (Fintype.card s))).trans (Fintype.equivFin s).symm

private def label (s : Finset A) (i : Fin s.card) : A := (enumFin s i).1

private theorem label_injective (s : Finset A) : Function.Injective (label s) :=
  Subtype.val_injective.comp (enumFin s).injective

private theorem label_image [DecidableEq A] (s : Finset A) :
    univ.image (label s) = s := by
  ext a
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (enumFin s i).2
  · intro h
    obtain ⟨i,hi⟩ := (enumFin s).surjective ⟨a,h⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩

/-- A presentation whose endpoint names have already been fixed. Restricting it
does not change endpoint names, even for a matrix which is not a linear order. -/
private def packed (D : DiagramData A) (s : Finset A) : PackedArrowPattern :=
  ⟨s.card, {
    sign := fun i => D.sign (label s i)
    direction := fun i => D.direction (label s i)
    before := fun i j => D.before (label s i.1,i.2) (label s j.1,j.2) }⟩

private def rawShape (D : DiagramData A) (s : Finset A) : ArrowShape :=
  Quotient.mk _ (packed D s)

private def diagram (p : PackedArrowPattern) : DiagramData (Fin p.1) :=
  ⟨fun _ => true,p.2.sign,p.2.direction,p.2.before⟩

private theorem full_shape (p : PackedArrowPattern) :
    rawShape (diagram p) univ = Quotient.mk _ p := by
  let e := (enumFin (univ : Finset (Fin p.1))).trans (Equiv.subtypeUnivEquiv mem_univ)
  exact Quotient.sound ⟨⟨e,fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl⟩⟩

private structure Preserves (D : DiagramData A) (E : DiagramData B) (f : A → B) : Prop where
  sign : ∀ i, D.sign i = E.sign (f i)
  direction : ∀ i, D.direction i = E.direction (f i)
  before : ∀ i j e g, D.before (i,e) (j,g) = E.before (f i,e) (f j,g)

private theorem rawShape_image [DecidableEq B] {D : DiagramData A} {E : DiagramData B}
    {f : A → B} (hf : Function.Injective f) (hp : Preserves D E f) (s : Finset A) :
    rawShape D s = rawShape E (s.image f) := by
  let liftLabel : s → s.image f := fun i => ⟨f i,mem_image_of_mem _ i.2⟩
  let e : s ≃ s.image f := Equiv.ofBijective liftLabel ⟨
    fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)), by
      intro b
      obtain ⟨a,ha,hab⟩ := mem_image.mp b.2
      exact ⟨⟨a,ha⟩,Subtype.ext hab⟩⟩
  let perm := (enumFin s).trans (e.trans (enumFin (s.image f)).symm)
  have he (i : Fin s.card) : label (s.image f) (perm i) = f (label s i) := by
    change ((enumFin (s.image f)) ((enumFin (s.image f)).symm (e (enumFin s i)))).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  apply Quotient.sound
  refine ⟨⟨perm,?_,?_,?_⟩⟩
  · intro i
    exact (hp.sign _).trans (congrArg E.sign (he i).symm)
  · intro i
    exact (hp.direction _).trans (congrArg E.direction (he i).symm)
  · intro i j a b
    exact (hp.before _ _ a b).trans (congrArg₂ (fun x y => E.before (x,a) (y,b))
      (he i).symm (he j).symm)

/-- Normalize endpoint names exactly once, before taking any subsets.
The project's direction bit changes when the two names are interchanged. -/
private def normalized (D : DiagramData A) : DiagramData A :=
  let swap := fun i => !(D.before (i,false) (i,true))
  { D with
    direction := fun i => Bool.xor (D.direction i) (swap i)
    before := fun i j => D.before (i.1,Bool.xor i.2 (swap i.1)) (j.1,Bool.xor j.2 (swap j.1)) }

private theorem shape_normalized (D : DiagramData A) (s : Finset A) :
    rawShape (normalized D) s = (selectData D s).arrowShape := rfl

private def powersetSum (g : Finset A → G) (s : Finset A) : G := ∑ t ∈ s.powerset, g t

private theorem powersetSum_image [DecidableEq B] (f : A → B) (hf : Function.Injective f)
    (g : Finset A → G) (h : Finset B → G) (s : Finset A)
    (agree : ∀ t ⊆ s, h (t.image f) = g t) : powersetSum h (s.image f) = powersetSum g s := by
  unfold powersetSum
  rw [powerset_image, sum_image (image_injOn_powerset_of_injOn hf.injOn)]
  exact sum_congr rfl fun _ ht => agree _ (mem_powerset.mp ht)

private theorem iso_preserves {p q : PackedArrowPattern} (h : ArrowPatternIso p q) :
    Preserves (diagram p) (diagram q) h.rename :=
  ⟨h.sign_eq,h.direction_eq,h.before_eq⟩

private theorem equiv_image {n m : ℕ} (e : Fin n ≃ Fin m) :
    univ.image (e : Fin n → Fin m) = univ := by
  ext i
  simp

/-- Signed deletion on unlabeled arrow patterns. Every subset is counted with
its multiplicity, including different subsets giving the same shape. -/
def mobius (F : ArrowShape → G) : ArrowShape → G :=
  Quotient.lift (fun p : PackedArrowPattern =>
    subdiagramCoefficient (fun t => F (rawShape (diagram p) t)) univ) (by
    rintro p q ⟨e⟩
    have h := subdiagramCoefficient_image _ e.rename.injective
      (fun t => F (rawShape (diagram p) t)) (fun t => F (rawShape (diagram q) t)) univ
      (fun t _ => congrArg F (rawShape_image e.rename.injective (iso_preserves e) t).symm)
    rw [equiv_image] at h
    exact h.symm)

/-- Sum the weight over all subpatterns of an unlabeled arrow pattern. -/
def zeta (w : ArrowShape → G) : ArrowShape → G :=
  Quotient.lift (fun p : PackedArrowPattern =>
    powersetSum (fun t => w (rawShape (diagram p) t)) univ) (by
    rintro p q ⟨e⟩
    have h := powersetSum_image _ e.rename.injective
      (fun t => w (rawShape (diagram p) t)) (fun t => w (rawShape (diagram q) t)) univ
      (fun t _ => congrArg w (rawShape_image e.rename.injective (iso_preserves e) t).symm)
    rw [equiv_image] at h
    exact h.symm)

private theorem packed_preserves (D : DiagramData A) (s : Finset A) :
    Preserves (diagram (packed D s)) D (label s) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ _ => rfl⟩

private theorem mobius_raw [DecidableEq A] (F : ArrowShape → G) (D : DiagramData A) (s : Finset A) :
    mobius F (rawShape D s) = subdiagramCoefficient (fun t => F (rawShape D t)) s := by
  have h := subdiagramCoefficient_image _ (label_injective s)
    (fun t => F (rawShape (diagram (packed D s)) t)) (fun t => F (rawShape D t)) univ
    (fun t _ => congrArg F (rawShape_image (label_injective s) (packed_preserves D s) t).symm)
  rw [label_image] at h
  exact h.symm

private theorem zeta_raw [DecidableEq A] (w : ArrowShape → G) (D : DiagramData A) (s : Finset A) :
    zeta w (rawShape D s) = powersetSum (fun t => w (rawShape D t)) s := by
  have h := powersetSum_image _ (label_injective s)
    (fun t => w (rawShape (diagram (packed D s)) t)) (fun t => w (rawShape D t)) univ
    (fun t _ => congrArg w (rawShape_image (label_injective s) (packed_preserves D s) t).symm)
  rw [label_image] at h
  exact h.symm

theorem zeta_mobius (F : ArrowShape → G) : zeta (mobius F) = F := by
  funext x
  induction x using Quotient.inductionOn with
  | _ p =>
    rw [← full_shape p, zeta_raw]
    simp only [powersetSum,mobius_raw,subdiagram_inversion]

theorem mobius_zeta (w : ArrowShape → G) : mobius (zeta w) = w := by
  funext x
  induction x using Quotient.inductionOn with
  | _ p =>
    rw [← full_shape p, mobius_raw]
    simp only [zeta_raw,powersetSum,subdiagram_inversion_reverse]

/-- Every occurrence of a shape computes the same signed coefficient by deleting
its own arrows. The ambient diagram may have other crossings or unused labels. -/
theorem mobius_selected [DecidableEq A] (F : ArrowShape → G) (D : DiagramData A) (s : Finset A) :
    mobius F (selectData D s).arrowShape =
      subdiagramCoefficient (fun t => F (selectData D t).arrowShape) s :=
  mobius_raw F (normalized D) s

theorem zeta_selected [DecidableEq A] (w : ArrowShape → G) (D : DiagramData A) (s : Finset A) :
    zeta w (selectData D s).arrowShape = ∑ t ∈ s.powerset, w (selectData D t).arrowShape :=
  zeta_raw w (normalized D) s

/-- A single extension of realized values to arrow shapes supplies the weight
in the existing polygon formula if its high deletion coefficients vanish. -/
theorem reconstruct_bounded [DecidableEq A] [Fintype A] (F : ArrowShape → G) (d : ℕ)
    (D : DiagramData A)
    (cutoff : ∀ t ⊆ D.activeArrows, d < t.card → mobius F (selectData D t).arrowShape = 0) :
    F (selectData D D.activeArrows).arrowShape = shapeValue (mobius F) d D := by
  rw [← subdiagram_inversion_truncated (fun t => F (selectData D t).arrowShape) D.activeArrows d
    (fun t ht hd => (mobius_selected F D t).symm.trans (cutoff t ht hd))]
  exact Finset.sum_congr rfl fun t _ => (mobius_selected F D t).symm

end
end KnotRemanence.ArrowShape
