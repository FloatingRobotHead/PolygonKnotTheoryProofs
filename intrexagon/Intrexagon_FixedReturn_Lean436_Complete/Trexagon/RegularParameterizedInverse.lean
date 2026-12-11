import TrexagonCompat
import RegularGraphParameters

namespace Trefoil.Cone
open Set
open scoped Topology
noncomputable section

theorem parameterized_interval_inverse
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : X → ℝ → ℝ) {l r : ℝ} (lr : l<r)
    (joint : Continuous (fun p : X × Icc l r => f p.1 p.2))
    (mono : ∀ x, StrictMonoOn (f x) (Icc l r)) :
    ∃ parameter : X × Time → Icc l r,
      Continuous parameter ∧
      (∀ x, (parameter (x,0)).val=l ∧ (parameter (x,1)).val=r) ∧
      (∀ x z, f x (parameter (x,z))=f x l+(f x r-f x l)*z.val) ∧
      (∀ x, Function.Bijective (fun z : Time => parameter (x,z))) := by
  classical
  have hl : l∈Icc l r := left_mem_Icc.mpr lr.le
  have hr : r∈Icc l r := right_mem_Icc.mpr lr.le
  have gap (x : X) : 0<f x r-f x l := sub_pos.mpr (mono x hl hr lr)
  let normalized (x : X) (s : ℝ) := (f x s-f x l)/(f x r-f x l)
  have atLeft (x : X) : normalized x l=0 := by simp [normalized]
  have atRight (x : X) : normalized x r=1 := by simp [normalized,(gap x).ne']
  have increasing (x : X) : StrictMonoOn (normalized x) (Icc l r) := by
    intro s hs t ht st
    exact div_lt_div_of_pos_right (sub_lt_sub_right (mono x hs ht st) _) (gap x)
  have lowerCont : Continuous (fun x : X => f x l) :=
    joint.comp (continuous_id.prodMk (continuous_const (y:=(⟨l,hl⟩ : Icc l r))))
  have upperCont : Continuous (fun x : X => f x r) :=
    joint.comp (continuous_id.prodMk (continuous_const (y:=(⟨r,hr⟩ : Icc l r))))
  have normalizedCont : Continuous (fun p : X × Icc l r => normalized p.1 p.2) :=
    (joint.sub (lowerCont.comp continuous_fst)).div
      ((upperCont.sub lowerCont).comp continuous_fst) (fun p => (gap p.1).ne')
  let mark (x : X) (s : Icc l r) : Time := ⟨normalized x s,
    atLeft x ▸ (increasing x).monotoneOn hl s.property s.property.1,
    atRight x ▸ (increasing x).monotoneOn s.property hr s.property.2⟩
  let forward (p : X × Icc l r) : X × Time := (p.1,mark p.1 p.2)
  have injective : Function.Injective forward := by
    rintro ⟨x,s⟩ ⟨y,t⟩ eq
    have xy : x=y := congrArg Prod.fst eq
    subst y
    have st : s=t := Subtype.ext ((increasing x).injOn s.property t.property
      (congrArg (fun p : X × Time => p.2.val) eq))
    rw [st]
  have onto : Function.Surjective forward := by
    rintro ⟨x,z⟩
    have co : ContinuousOn (normalized x) (Icc l r) :=
      continuousOn_iff_continuous_restrict.mpr
        (normalizedCont.comp (continuous_const.prodMk continuous_id))
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc lr.le co
      (show z.val∈Icc (normalized x l) (normalized x r) by
        rw [atLeft,atRight]
        exact z.property)
    exact ⟨(x,⟨s,hs⟩),Prod.ext rfl (Subtype.ext eq)⟩
  let equiv := Equiv.ofBijective forward ⟨injective,onto⟩
  have continuousEquiv : Continuous equiv :=
    continuous_fst.prodMk (normalizedCont.subtype_mk _)
  let E := continuousEquiv.homeoOfEquivCompactToT2
  have first (p : X × Time) : (E.symm p).1=p.1 :=
    congrArg Prod.fst (E.apply_symm_apply p)
  let parameter (p : X × Time) := (E.symm p).2
  have undo (x : X) (z : Time) : E (x,parameter (x,z))=(x,z) := by
    have ee : (x,parameter (x,z))=E.symm (x,z) := by
      apply Prod.ext
      · exact (first (x,z)).symm
      · rfl
    rw [ee,E.apply_symm_apply]
  refine ⟨parameter,continuous_snd.comp E.symm.continuous,?_,?_,?_⟩
  · intro x
    have el : E (x,⟨l,hl⟩)=(x,0) := Prod.ext rfl (Subtype.ext (atLeft x))
    have er : E (x,⟨r,hr⟩)=(x,1) := Prod.ext rfl (Subtype.ext (atRight x))
    constructor
    · have eq := congrArg (fun p : X × Icc l r => p.2.val) (E.injective ((undo x 0).trans el.symm))
      exact eq
    · exact congrArg (fun p : X × Icc l r => p.2.val) (E.injective ((undo x 1).trans er.symm))
  · intro x z
    have eq := congrArg (fun p : X × Time => p.2.val) (undo x z)
    change (f x (parameter (x,z))-f x l)/(f x r-f x l)=z.val at eq
    have value := (div_eq_iff (gap x).ne').mp eq
    linarith
  · intro x
    constructor
    · intro z w eq
      change parameter (x,z)=parameter (x,w) at eq
      have pairEq : (x,parameter (x,z))=(x,parameter (x,w)) := congrArg (fun s : Icc l r => (x,s)) eq
      have eq' := congrArg E pairEq
      rw [undo,undo] at eq'
      exact congrArg Prod.snd eq'
    · intro s
      refine ⟨mark x s,?_⟩
      have eq : E (x,s)=(x,mark x s) := rfl
      exact congrArg Prod.snd (E.injective ((undo x (mark x s)).trans eq.symm))

theorem parameterized_slab_inverse
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : X → ℝ → ℝ) {l r L R : ℝ} (lr : l<r) (LR : L<R)
    (joint : Continuous (fun p : X × Icc l r => f p.1 p.2))
    (mono : ∀ x, StrictMonoOn (f x) (Icc l r))
    (covers : ∀ x, f x l≤L ∧ R≤f x r) :
    ∃ parameter : X × Time → Icc l r,
      Continuous parameter ∧
      (∀ x z, f x (parameter (x,z))=L+(R-L)*z.val) ∧
      (∀ x (s : Icc l r), f x s∈Icc L R → ∃ z : Time, parameter (x,z)=s) ∧
      (∀ x, StrictMono (fun z : Time => (parameter (x,z)).val)) ∧
      (∀ x, f x l=L → (parameter (x,0)).val=l) ∧
      (∀ x, f x r=R → (parameter (x,1)).val=r) := by
  classical
  have hl : l∈Icc l r := left_mem_Icc.mpr lr.le
  have hr : r∈Icc l r := right_mem_Icc.mpr lr.le
  have gap (x : X) : 0<f x r-f x l := sub_pos.mpr (mono x hl hr lr)
  obtain ⟨parameter,cp,ends,coord,bij⟩ := parameterized_interval_inverse f lr joint mono
  let value (z : Time) := L+(R-L)*z.val
  have inside (z : Time) : value z∈Icc L R := by
    dsimp [value]
    constructor
    · nlinarith [z.property.1]
    · nlinarith [z.property.2]
  let time (x : X) (z : Time) : Time := ⟨(value z-f x l)/(f x r-f x l),
    div_nonneg (sub_nonneg.mpr ((covers x).1.trans (inside z).1)) (gap x).le,
    (div_le_one (gap x)).mpr (by linarith [(inside z).2,(covers x).2])⟩
  have lowerCont : Continuous (fun x : X => f x l) :=
    joint.comp (continuous_id.prodMk (continuous_const (y:=(⟨l,hl⟩ : Icc l r))))
  have upperCont : Continuous (fun x : X => f x r) :=
    joint.comp (continuous_id.prodMk (continuous_const (y:=(⟨r,hr⟩ : Icc l r))))
  have cv : Continuous value := by dsimp [value]; fun_prop
  have ct : Continuous (fun p : X × Time => time p.1 p.2) :=
    (((cv.comp continuous_snd).sub (lowerCont.comp continuous_fst)).div
      ((upperCont.sub lowerCont).comp continuous_fst) (fun p => (gap p.1).ne')).subtype_mk _
  let inverse (p : X × Time) := parameter (p.1,time p.1 p.2)
  have exactCoord (x : X) (z : Time) : f x (inverse (x,z))=value z := by
    rw [show inverse (x,z)=parameter (x,time x z) from rfl,coord]
    change f x l+(f x r-f x l)*((value z-f x l)/(f x r-f x l))=value z
    field_simp [(gap x).ne'] <;> ring
  refine ⟨inverse,cp.comp (continuous_fst.prodMk ct),exactCoord,?_,?_,?_,?_⟩
  · intro x s hs
    let z : Time := ⟨(f x s-L)/(R-L),div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr LR).le,
      (div_le_one (sub_pos.mpr LR)).mpr (by linarith [hs.2])⟩
    refine ⟨z,Subtype.ext ((mono x).injOn (inverse (x,z)).property s.property ?_)⟩
    rw [exactCoord]
    dsimp [value,z]
    field_simp [(sub_pos.mpr LR).ne'] <;> ring
  · intro x z w zw
    have lt : value z<value w := by
      dsimp [value]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (show (z:ℝ)<w from zw) (sub_pos.mpr LR)) _
    apply lt_of_not_ge
    intro bad
    have backwards := (mono x).monotoneOn (inverse (x,w)).property (inverse (x,z)).property bad
    rw [exactCoord,exactCoord] at backwards
    exact (not_lt_of_ge backwards) lt
  · intro x eq
    apply (mono x).injOn (inverse (x,0)).property hl
    rw [exactCoord,eq]
    simp [value]
  · intro x eq
    apply (mono x).injOn (inverse (x,1)).property hr
    rw [exactCoord,eq]
    simp [value]

end
end Trefoil.Cone
