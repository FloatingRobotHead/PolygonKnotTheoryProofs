import OneHoleDefinitions
/-! Smooth periodic resolutions of a fixed closed shadow and finite-type
cancellation on every cube of more than d of its crossings. -/
namespace KnotRemanence.OneHole
open Set Real Topology
open scoped ContDiff
noncomputable section

private def kernelWeight (s t : ℝ) := 1 - Real.cos ((t-s)*(2*Real.pi))

private theorem weight_periodic (s : ℝ) : Function.Periodic (kernelWeight s) 1 := by
  intro t
  rw [kernelWeight,kernelWeight,show (t+1-s)*(2*π)=(t-s)*(2*π)+2*π by ring,cos_add_two_pi]

private theorem weight_ne_zero {s t : ℝ} (hs : s∈Ico (0:ℝ) 1) (ht : t∈Ico (0:ℝ) 1)
    (diff : t≠s) : kernelWeight s t ≠ 0 := by
  intro bad
  have h : Real.cos ((t-s)*(2*π))=1 := (sub_eq_zero.mp bad).symm
  have bounds : -1<t-s ∧ t-s<1 := by constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]
  have l : -(2*π)<(t-s)*(2*π) := by nlinarith [mul_pos (by linarith [bounds.1] : 0<t-s+1) Real.pi_pos]
  have r : (t-s)*(2*π)<2*π := by nlinarith [mul_pos (by linarith [bounds.2] : 0<1-(t-s)) Real.pi_pos]
  exact diff (sub_eq_zero.mp ((mul_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt l r).mp h)).resolve_right two_pi_pos.ne'))

/-- An explicit trigonometric interpolation of arbitrary labeled heights.
The half-open parameter convention makes visits near the seam harmless. -/
def periodicVisitHeight {J : Type*} [Fintype J] [DecidableEq J] (p : J → ℝ) (values : J → ℝ)
    (t : ℝ) : ℝ :=
  ∑ j, values j * ∏ i ∈ Finset.univ.erase j, kernelWeight (p i) t / kernelWeight (p i) (p j)

theorem periodicVisitHeight_periodic {J : Type*} [Fintype J] [DecidableEq J] (p values : J → ℝ) :
    Function.Periodic (periodicVisitHeight p values) 1 := by
  intro t
  simp only [periodicVisitHeight, weight_periodic _ t]

theorem periodicVisitHeight_smooth {J : Type*} [Fintype J] [DecidableEq J] (p values : J → ℝ) :
    ContDiff ℝ ∞ (periodicVisitHeight p values) := by
  unfold periodicVisitHeight
  apply ContDiff.sum; intro j _
  apply contDiff_const.mul
  apply contDiff_prod; intro i _
  unfold kernelWeight; fun_prop

theorem periodicVisitHeight_at {J : Type*} [Fintype J] [DecidableEq J] (p values : J → ℝ)
    (inPeriod : ∀ j, p j∈Ico (0:ℝ) 1) (hi : Function.Injective p) (k : J) :
    periodicVisitHeight p values (p k)=values k := by
  unfold periodicVisitHeight
  rw [Finset.sum_eq_single k]
  · have each (i) (h : i∈Finset.univ.erase k) :
        kernelWeight (p i) (p k)/kernelWeight (p i) (p k)=1 :=
      div_self (weight_ne_zero (inPeriod _) (inPeriod _) (hi.ne (Finset.ne_of_mem_erase h).symm))
    rw [Finset.prod_eq_one each,mul_one]
  · intro j _ diff
    have z : kernelWeight (p k) (p k)/kernelWeight (p k) (p j)=0 := by simp [kernelWeight]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨diff.symm,Finset.mem_univ _⟩) z,mul_zero]
  · simp

/-- A closed regular smooth projection with its complete crossing visits,
before any marked subset or height choices are supplied. -/
structure PeriodicShadow (n : ℕ) where
  curve : ℝ → ProjectionPlane
  periodic : Function.Periodic curve 1
  smooth : ContDiff ℝ ∞ curve
  regular : ∀ t, deriv curve t≠0
  visit : Fin n × Bool → ℝ
  inPeriod : ∀ j, visit j∈Ico 0 1
  distinct : Function.Injective visit
  pair : ∀ j, curve (visit (j,false))=curve (visit (j,true))
  transverse : ∀ j, pullPlaneDet (deriv curve (visit (j,false))) (deriv curve (visit (j,true)))≠0
  complete : ∀ s∈Ico 0 1, ∀ t∈Ico 0 1, s≠t → curve s=curve t →
    ∃ j e, s=visit (j,e) ∧ t=visit (j,!e)

namespace PeriodicShadow
variable {n m : ℕ} (S : PeriodicShadow n)

def values (σ : Cube n) (j : Fin n × Bool) : ℝ := if j.2=σ j.1 then -1 else 1

def lift (σ : Cube n) (t : ℝ) : Point3 :=
  pullPoint (S.curve t).1 (S.curve t).2 (periodicVisitHeight S.visit (values σ) t)

theorem lift_injOn (σ : Cube n) : InjOn (S.lift σ) (Ico 0 1) := by
  intro s hs t ht eq
  by_contra diff
  have plane : S.curve s=S.curve t := congrArg pullProjection eq
  obtain ⟨j,e,rfl,rfl⟩ := S.complete s hs t ht diff plane
  have h := congrFun eq 2
  change periodicVisitHeight _ _ _ = periodicVisitHeight _ _ _ at h
  rw [periodicVisitHeight_at _ _ S.inPeriod S.distinct,periodicVisitHeight_at _ _ S.inPeriod S.distinct] at h
  cases e <;> cases b : σ j <;> norm_num [values,b] at h

def faceBits (mark : Fin m ↪ Fin n) (x : Cube m) (background : Cube n) : Cube n :=
  Function.extend mark x background

theorem marked (mark : Fin m ↪ Fin n) (x : Cube m) (background : Cube n) (i : Fin m) :
    faceBits mark x background (mark i)=x i := mark.injective.extend_apply _ _ _

theorem unmarked (mark : Fin m ↪ Fin n) (x : Cube m) (background : Cube n) {j : Fin n}
    (outside : j∉range mark) : faceBits mark x background j=background j :=
  Function.extend_apply' _ _ _ outside

def cube (mark : Fin m ↪ Fin n) (background : Cube n) : ClosedCrossingCube m where
  count := n
  shadow := S.curve
  periodic := S.periodic
  smooth := S.smooth
  regular := S.regular
  visit := S.visit
  inPeriod := S.inPeriod
  distinctVisits := S.distinct
  paired := S.pair
  transverse := S.transverse
  complete := S.complete
  mark := mark
  height x := periodicVisitHeight S.visit (values (faceBits mark x background))
  heightPeriodic _ := periodicVisitHeight_periodic _ _
  heightSmooth _ := periodicVisitHeight_smooth _ _
  switched x i := by
    simp only [periodicVisitHeight_at _ _ S.inPeriod S.distinct,values,marked]
    cases x i <;> norm_num
  fixedOver := background
  fixed x j hj := by
    simp only [periodicVisitHeight_at _ _ S.inPeriod S.distinct,values,unmarked _ _ _ hj]
    cases background j <;> norm_num

/-- The finite-type test applies to any selected face of the smoothly
realized crossing cube. There are no additional height-realization inputs. -/
theorem face_vanishes {d : ℕ} {G : Type*} [AddCommGroup G] (v : Set Point3 → G)
    (finiteType : FiniteTypeOnClosedDiagrams d v) (mark : Fin (d+1) ↪ Fin n) (background : Cube n) :
    altSum (d+1) (fun x => v (range (S.lift (faceBits mark x background)))) = 0 :=
  finiteType (S.cube mark background)

private theorem split_assignment {k : ℕ} (mark : Fin (k+1) ↪ Fin n)
    (b : Bool) (x : Cube k) (bg : Cube n) :
    faceBits mark (cubeCons b x) bg =
      faceBits ((Fin.succEmb k).trans mark) x (Function.update bg (mark 0) b) := by
  classical
  funext j
  by_cases hj : j∈range mark
  · obtain ⟨i,rfl⟩ := hj
    rw [marked]
    cases i using Fin.cases with
    | zero =>
      rw [unmarked,Function.update_self]
      · rfl
      · rintro ⟨i,e⟩
        exact Fin.succ_ne_zero i (mark.injective e)
    | succ i => exact (marked ((Fin.succEmb k).trans mark) x _ i).symm
  · rw [unmarked _ _ _ hj,unmarked]
    · exact (Function.update_of_ne (fun e => hj ⟨0,e.symm⟩) _ _).symm
    · rintro ⟨i,e⟩; exact hj ⟨i.succ,e⟩

/-- All higher crossing differences vanish on the same smooth periodic
shadow, for every choice and ordering of marked crossings. -/
theorem higher_faces_vanish {d : ℕ} {G : Type*} [AddCommGroup G] (v : Set Point3 → G)
    (finiteType : FiniteTypeOnClosedDiagrams d v) (extra : ℕ)
    (mark : Fin ((d+1)+extra) ↪ Fin n) (bg : Cube n) :
    altSum ((d+1)+extra) (fun x => v (range (S.lift (faceBits mark x bg))))=0 := by
  induction extra generalizing bg with
  | zero => exact S.face_vanishes v finiteType mark bg
  | succ k ih =>
    change altSum _ (fun x => v (range (S.lift (faceBits mark (cubeCons false x) bg)))) -
      altSum _ (fun x => v (range (S.lift (faceBits mark (cubeCons true x) bg))))=0
    simp_rw [split_assignment]
    exact sub_eq_zero.mpr ((ih _ _).trans (ih _ _).symm)

private def falseSet {k : ℕ} (x : Cube k) : Finset (Fin k) := Finset.univ.filter (fun i => x i=false)

private theorem image_cons {k n : ℕ} (mark : Fin (k+1) ↪ Fin n) (x : Cube k) (b : Bool) :
    (falseSet (cubeCons b x)).map mark =
      if b then (falseSet x).map ((Fin.succEmb k).trans mark)
      else insert (mark 0) ((falseSet x).map ((Fin.succEmb k).trans mark)) := by
  classical
  ext j
  by_cases hj : j∈range mark
  · obtain ⟨i,rfl⟩ := hj
    cases i using Fin.cases with
    | zero =>
      have out : mark 0 ∉ (falseSet x).map ((Fin.succEmb k).trans mark) := by
        rintro h; obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
        exact Fin.succ_ne_zero i (mark.injective e)
      cases b <;> simp [falseSet,cubeCons]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      · intro h
        exact Bool.noConfusion (show true=false from (Finset.mem_filter.mp h).2)
    | succ i =>
      have test : mark i.succ∈(falseSet x).map ((Fin.succEmb k).trans mark) ↔ i∈falseSet x := by
        exact Finset.mem_map' _ 
      have nz := mark.injective.ne (Fin.succ_ne_zero i)
      cases b <;> simp [nz,falseSet,cubeCons] <;> exact Finset.mem_filter.trans (by simp)
  · have out (s : Finset (Fin (k+1))) : j∉s.map mark :=
      fun h => hj (let ⟨i,_,e⟩ := Finset.mem_map.mp h; ⟨i,e⟩)
    have out' : j∉(falseSet x).map ((Fin.succEmb k).trans mark) :=
      fun h => hj (let ⟨i,_,e⟩ := Finset.mem_map.mp h; ⟨i.succ,e⟩)
    have nz : j≠mark 0 := fun e => hj ⟨0,e.symm⟩
    cases b <;> simp [out,out',nz]

private theorem subset_difference {n k : ℕ} {G : Type*} [AddCommGroup G]
    (mark : Fin k ↪ Fin n) (f : Finset (Fin n) → G) :
    altSum k (fun x => f ((falseSet x).map mark)) =
      subdiagramCoefficient f (Finset.univ.map mark) := by
  classical
  induction k generalizing f with
  | zero => simp [altSum,falseSet,subdiagramCoefficient_empty]
  | succ k ih =>
    let tail := (Fin.succEmb k).trans mark
    have fresh : mark 0∉Finset.univ.map tail := by
      intro h; obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
      exact Fin.succ_ne_zero i (mark.injective e)
    have all : Finset.univ.map mark=insert (mark 0) (Finset.univ.map tail) := by
      ext j; constructor
      · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
        cases i using Fin.cases with
        | zero => exact Finset.mem_insert_self ..
        | succ i => exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      · intro h; rcases Finset.mem_insert.mp h with e|h
        · exact Finset.mem_map.mpr ⟨0,Finset.mem_univ _,e.symm⟩
        · obtain ⟨i,_,e⟩ := Finset.mem_map.mp h; exact Finset.mem_map.mpr ⟨i.succ,Finset.mem_univ _,e⟩
    change altSum k (fun x => f ((falseSet (cubeCons false x)).map mark))-
        altSum k (fun x => f ((falseSet (cubeCons true x)).map mark))=_
    simp_rw [image_cons]
    rw [all,subdiagramCoefficient_insert f fresh]
    exact congrArg₂ (·-·) (ih tail (fun t => f (insert (mark 0) t))) (ih tail f)

def subsetValue {G : Type*} [AddCommGroup G] (v : Set Point3 → G) (s : Finset (Fin n)) : G :=
  v (range (S.lift (fun j => decide (j∉s))))

private theorem bits_on_image {k n : ℕ} (mark : Fin k ↪ Fin n) (x : Cube k) :
    (fun j => decide (j∉(falseSet x).map mark))=faceBits mark x (fun _ => true) := by
  funext j
  by_cases hj : j∈range mark
  · obtain ⟨i,rfl⟩ := hj
    rw [marked]; cases h : x i <;> simp [falseSet,h]
  · have absent : j∉(falseSet x).map mark :=
      fun h => hj (let ⟨i,_,e⟩ := Finset.mem_map.mp h; ⟨i,e⟩)
    simp [unmarked _ _ _ hj,absent]

/-- A degree-bounded expansion on one actual smooth shadow. Its coefficients
are computed from that shadow's resolutions and are independent of the
resolution being evaluated. They may still depend on the shadow itself. -/
theorem bounded_expansion_on_shadow {d : ℕ} {G : Type*} [AddCommGroup G]
    (v : Set Point3 → G) (finiteType : FiniteTypeOnClosedDiagrams d v) (s : Finset (Fin n)) :
    (∑ t ∈ s.powerset.filter (fun t => t.card≤d), subdiagramCoefficient (S.subsetValue v) t) =
      S.subsetValue v s := by
  classical
  apply subdiagram_inversion_truncated
  intro t _ high
  let e := (Equiv.cast (by simp : Fin t.card = Fin (Fintype.card t))).trans (Fintype.equivFin t).symm
  let mark := e.toEmbedding.trans (Function.Embedding.subtype (fun j => j∈t))
  have cover : Finset.univ.map mark=t := by
    ext j; constructor
    · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h; exact (e i).property
    · intro h; exact Finset.mem_map.mpr ⟨e.symm ⟨j,h⟩,Finset.mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
  rw [←cover,←subset_difference mark (S.subsetValue v)]
  simp only [subsetValue,bits_on_image]
  have large {m : ℕ} (big : d<m) (j : Fin m ↪ Fin n) :
      altSum m (fun x => v (range (S.lift (faceBits j x (fun _ => true)))))=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt big)
    exact S.higher_faces_vanish v finiteType k j _
  exact large high mark

private theorem reduce_time {Y : Type*} {f : ℝ → Y} (period : Function.Periodic f 1) (t : ℝ) :
    f (Int.fract t)=f t := by
  simpa only [Int.fract, mul_one] using period.sub_int_mul_eq (x:=t) ⌊t⌋

/-- Factor a continuous, fiber-constant periodic function through the
closed shadow. Quotient descent uses one compact period, including its seam. -/
private theorem periodic_plane_factor {p : ℝ → ProjectionPlane} (cp : Continuous p)
    (pp : Function.Periodic p 1) {f : ℝ → ℝ} (cf : Continuous f) (pf : Function.Periodic f 1)
    (fiber : ∀ s∈Ico (0:ℝ) 1, ∀ t∈Ico (0:ℝ) 1, p s=p t → f s=f t) :
    ∃ g : ProjectionPlane → ℝ, Continuous g ∧ ∀ t, g (p t)=f t := by
  let u : unitInterval → ProjectionPlane := fun x => p x
  have cu : Continuous u := cp.comp continuous_subtype_val
  have closed := cu.isClosedMap
  let X := range u
  let q : unitInterval → X := rangeFactorization u
  have quot : IsQuotientMap q := (closed.subtype_mk (fun x => ⟨x,rfl⟩)).isQuotientMap
    cu.rangeFactorization rangeFactorization_surjective
  have all (s t : ℝ) (e : p s=p t) : f s=f t := by
    rw [←reduce_time pf s,←reduce_time pf t]
    apply fiber _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ _ ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    simpa [reduce_time pp] using e
  let d (x : X) := f (Classical.choose x.property : unitInterval)
  have atQ (t : unitInterval) : d (q t)=f t := all _ _ (Classical.choose_spec (q t).property)
  have cd : Continuous d := quot.continuous_iff.mpr (by
    have eq : d ∘ q=fun t : unitInterval => f t := funext atQ
    rw [eq]; exact cf.comp continuous_subtype_val)
  obtain ⟨g,hg⟩ := (⟨d,cd⟩ : C(X,ℝ)).exists_restrict_eq closed.isClosed_range
  refine ⟨g,g.continuous,fun t => ?_⟩
  let t' : unitInterval := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have atT := congrArg (fun G : C(X,ℝ) => G (q t')) hg
  calc
    g (p t) = g (u t') := congrArg g (reduce_time pp t).symm
    _ = f t' := atT.trans (atQ t')
    _ = f t := reduce_time pf t

def heightGap (h : ℝ → ℝ) (j : Fin n) := h (S.visit (j,false))-h (S.visit (j,true))

/-- Heights realizing the same strict crossing orders differ by an actual
ambient isotopy of three-space. The height functions need only be continuous. -/
theorem periodic_height_isotopy (h k : ℝ → ℝ) (ch : Continuous h) (ck : Continuous k)
    (ph : Function.Periodic h 1) (pk : Function.Periodic k 1)
    (same : ∀ j, 0<S.heightGap k j / S.heightGap h j) :
    AmbientRelated (fun t => pullPoint (S.curve t).1 (S.curve t).2 (h t))
      (fun t => pullPoint (S.curve t).1 (S.curve t).2 (k t)) := by
  let pt (j : Fin n) := S.curve (S.visit (j,false))
  have distinct : Function.Injective pt := by
    intro i j e
    by_contra ne
    have dt := S.distinct.ne (show (i,false)≠(j,false) from fun H => ne (congrArg Prod.fst H))
    obtain ⟨j',b,l,r⟩ := S.complete _ (S.inPeriod _) _ (S.inPeriod _) dt e
    have z := congrArg Prod.snd (S.distinct l)
    have o := congrArg Prod.snd (S.distinct r)
    cases b <;> contradiction
  obtain ⟨a,ca,pos,atPt⟩ := exists_positive_plane_extension pt distinct _ same
  let f (t : ℝ) := k t-a (S.curve t)*h t
  have cont := S.smooth.continuous
  have cf : Continuous f := ck.sub ((ca.comp cont).mul ch)
  have period : Function.Periodic f 1 := fun t => by simp only [f,pk t,ph t,S.periodic t]
  have pairEq (j) : f (S.visit (j,false))=f (S.visit (j,true)) := by
    have nz : S.heightGap h j≠0 := by intro z; simpa [z] using same j
    have eq := div_mul_cancel₀ (S.heightGap k j) nz
    rw [←atPt j] at eq
    dsimp [heightGap,pt] at eq
    unfold f
    rw [←S.pair j]
    linear_combination -eq
  have fiber (s) (hs : s∈Ico (0:ℝ) 1) (t) (ht : t∈Ico (0:ℝ) 1) (e : S.curve s=S.curve t) : f s=f t := by
    by_cases st : s=t
    · rw [st]
    obtain ⟨j,b,rfl,rfl⟩ := S.complete _ hs _ ht st e
    cases b
    · exact pairEq j
    · exact (pairEq j).symm
  obtain ⟨b,cb,atB⟩ := periodic_plane_factor cont S.periodic cf period fiber
  refine ⟨verticalAffineIsotopy a b ca cb pos,fun t => ?_⟩
  rw [verticalAffineIsotopy_end]
  funext i
  fin_cases i
  · rfl
  · rfl
  · change a (S.curve t)*h t+b (S.curve t)=k t
    rw [atB]; dsimp [f]; ring

/-- The same coefficients on one shadow evaluate every continuous periodic
height lift with the indicated over/under choices, including lifts other
than the trigonometric interpolation used to define the coefficients. -/
theorem bounded_expansion_for_height {d : ℕ} {G : Type*} [AddCommGroup G]
    (v : Set Point3 → G) (inv : TraceIsotopyInvariant v) (finiteType : FiniteTypeOnClosedDiagrams d v)
    (s : Finset (Fin n)) (h : ℝ → ℝ) (ch : Continuous h) (ph : Function.Periodic h 1)
    (crossings : ∀ j, if j∈s then S.heightGap h j<0 else 0<S.heightGap h j) :
    (∑ t ∈ s.powerset.filter (fun t => t.card≤d), subdiagramCoefficient (S.subsetValue v) t) =
      v (range (fun t => pullPoint (S.curve t).1 (S.curve t).2 (h t))) := by
  rw [S.bounded_expansion_on_shadow v finiteType s]
  let σ (j : Fin n) := decide (j∉s)
  let c := periodicVisitHeight S.visit (values σ)
  apply inv _ _ (AmbientRelated.trace (S.periodic_height_isotopy c h
    (periodicVisitHeight_smooth _ _).continuous ch (periodicVisitHeight_periodic _ _) ph ?_))
  intro j
  have gap : S.heightGap c j = if j∈s then -2 else 2 := by
    unfold heightGap c
    rw [periodicVisitHeight_at _ _ S.inPeriod S.distinct,periodicVisitHeight_at _ _ S.inPeriod S.distinct]
    by_cases mem : j∈s <;> norm_num [values,σ,mem]
  rw [gap]
  by_cases mem : j∈s
  · simp only [mem, ↓reduceIte]; exact div_pos_of_neg_of_neg (by simpa [mem] using crossings j) (by norm_num)
  · simp only [mem, ↓reduceIte]; exact div_pos (by simpa [mem] using crossings j) (by norm_num)

end PeriodicShadow
end
end KnotRemanence.OneHole
