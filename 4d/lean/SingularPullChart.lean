import GeometricPullValue
namespace KnotRemanence.Oriented.PullValue
open Set Topology
open GPVPositionedWord GPVPositionedWord.BackwardSplit BackwardValue
open scoped ContDiff
noncomputable section

private def bound (x : ℝ) := 2*x / (1+x^2)
private theorem bd (x : ℝ) : 0 < 1+x^2 := by positivity
private theorem bound_abs (x : ℝ) : |bound x| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ (bd x)).mpr
    nlinarith [sq_nonneg (x+1)]
  · apply (div_le_iff₀ (bd x)).mpr
    nlinarith [sq_nonneg (x-1)]

private def pin (z h : ℝ) := (h-z)^2/(1+(h-z)^2)
private theorem pin_range (z h : ℝ) : pin z h ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg _) (bd _).le,(div_le_iff₀ (bd _)).mpr (by linarith)⟩
private theorem pin_pos {z h : ℝ} (ne : h ≠ z) : 0 < pin z h :=
  div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (bd _)

def polarity {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool) (S : OneHole.PeriodicShadow n)
    (L : W.ActiveLabel ≃ Fin n) (j : Fin n) (e : Bool) : Option (ℕ × Bool) :=
  (key W (L.symm j)).map (fun k => (k, e != bits W sg S L (fun _ => true) j))

private theorem bits_marked {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n) (j : Fin n)
    (hj : (L.symm j).val ∉ W.arrows) :
    bits W sg S L (fun _ => false) j = !bits W sg S L (fun _ => true) j := by
  simp only [bits,heightBits,resolvedBy,mixed,hj,ite_false,Option.map_some,GaussMark.resolve]
  unfold rawBit
  split <;> cases sg (L.symm j).val <;> rfl

/-- All visits refer to the same traversal parameter. Ordinary visits are
unmarked. At a singular visit the sign specifies which branch is higher in
the positive resolution. The data concern a single singular curve. -/
structure VisitData {n : ℕ} (W : GPVPositionedWord) (sg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (L : W.ActiveLabel ≃ Fin n)
    (g : ℝ → ℝ) (z : ℝ) (tag : ℝ → Option (ℕ × Bool)) : Prop where
  labels : ∀ j e, tag (S.visit (j,e)) = polarity W sg S L j e
  singular : ∀ j, (L.symm j).val ∉ W.arrows →
    g (S.visit (j,false)) = g (S.visit (j,true)) ∧ g (S.visit (j,false)) ≠ z
  ordinary : ∀ j, (L.symm j).val ∈ W.arrows →
    if bits W sg S L (fun _ => false) j then g (S.visit (j,true)) < g (S.visit (j,false))
    else g (S.visit (j,false)) < g (S.visit (j,true))

/-- The separated local chart supplied by geometric move realization.
No smooth resolutions or knot-invariant hypotheses are fields. -/
structure SingularChart {n m : ℕ} (W V : GPVPositionedWord) (sg tg : ℕ → Bool)
    (S : OneHole.PeriodicShadow n) (T : OneHole.PeriodicShadow m)
    (L : W.ActiveLabel ≃ Fin n) (M : V.ActiveLabel ≃ Fin m) where
  frame : ProjectionPlane ≃ₜ ProjectionPlane
  z : ℝ
  g : ℝ → ℝ
  smooth : ContDiff ℝ ∞ g
  periodic : Function.Periodic g 1
  tag : ℝ → Option (ℕ × Bool)
  oldVisits : VisitData W sg S L g z tag
  newVisits : VisitData V tg T M g z tag
  pieces : ∀ t,
    (∃ y, frame (S.curve t) = pullProjection (SmoothPull.strand z 0 y) ∧
      frame (T.curve t) = pullProjection (SmoothPull.strand z 1 y) ∧ g t = z) ∨
    (S.curve t = T.curve t ∧
      (2 ≤ |(frame (S.curve t)).1| ∨ 1 ≤ |(frame (S.curve t)).2| ∨
      g t ≤ z-2 ∨ z+2 ≤ g t))

private def target (v : Option (ℕ × Bool)) (b : Bool) : ℝ :=
  match v with
  | none => 0
  | some (_,s) => if s == b then 1 else -1

private theorem bound_target (v : Option (ℕ × Bool)) (b : Bool) : bound (target v b) = target v b := by
  rcases v with _|⟨k,s⟩
  · norm_num [target,bound]
  · cases s <;> cases b <;> norm_num [target,bound]

private def refHeight (E : Sites) (tag : ℝ → Option (ℕ × Bool)) (g : ℝ → ℝ) (z : ℝ) (b : Bool) (t : ℝ) :=
  g t + pin z (g t) * bound (OneHole.periodicVisitHeight (fun i : E.points => i.val)
    (fun i => target (tag i.val) b) t)

private theorem ref_smooth (E : Sites) (tag : ℝ → Option (ℕ × Bool)) {g : ℝ → ℝ} (gs : ContDiff ℝ ∞ g)
    (z : ℝ) (b : Bool) : ContDiff ℝ ∞ (refHeight E tag g z b) := by
  have pinS : ContDiff ℝ ∞ (pin z) :=
    (by apply ContDiff.div (by fun_prop) (by fun_prop) (fun x => (bd _).ne'))
  have boundS : ContDiff ℝ ∞ bound :=
    (by apply ContDiff.div (by fun_prop) (by fun_prop) (fun x => (bd _).ne'))
  exact gs.add ((pinS.comp gs).mul (boundS.comp (OneHole.periodicVisitHeight_smooth _ _)))

private theorem ref_periodic (E : Sites) (tag : ℝ → Option (ℕ × Bool)) {g : ℝ → ℝ}
    (gp : Function.Periodic g 1) (z : ℝ) (b : Bool) : Function.Periodic (refHeight E tag g z b) 1 :=
  fun t => by simp only [refHeight,gp t,OneHole.periodicVisitHeight_periodic _ _ t]

private theorem ref_room (E : Sites) (tag : ℝ → Option (ℕ × Bool)) (g : ℝ → ℝ) (z : ℝ) (b : Bool) (t : ℝ) :
    |refHeight E tag g z b t - g t| ≤ 1 := by
  simp only [refHeight,add_sub_cancel_left,abs_mul,abs_of_nonneg (pin_range z (g t)).1]
  exact (mul_le_of_le_one_right (pin_range z (g t)).1 (bound_abs _)).trans (pin_range z (g t)).2

private theorem ref_at (E : Sites) (tag : ℝ → Option (ℕ × Bool)) (g : ℝ → ℝ) (z : ℝ) (b : Bool)
    (t : ℝ) (inE : t ∈ E.points) :
    refHeight E tag g z b t = g t + pin z (g t) * target (tag t) b := by
  unfold refHeight
  rw [show t = (⟨t,inE⟩ : E.points).val from rfl,
    OneHole.periodicVisitHeight_at _ _ (fun j => E.inPeriod _ j.property) Subtype.val_injective,bound_target]

private theorem ref_fits {n : ℕ} {W : GPVPositionedWord} {sg : ℕ → Bool}
    {S : OneHole.PeriodicShadow n} {L : W.ActiveLabel ≃ Fin n} {g : ℝ → ℝ} {z : ℝ}
    {tag : ℝ → Option (ℕ × Bool)} (h : VisitData W sg S L g z tag) (E : Sites)
    (cover : ∀ j, S.visit j ∈ E.points) (b : Bool) :
    fits S (bits W sg S L (fun _ => b)) (refHeight E tag g z b) := by
  intro j
  simp only [ref_at E tag g z b _ (cover _),h.labels,polarity]
  by_cases ha : (L.symm j).val ∈ W.arrows
  · have bk := bits_at_key W sg S L (fun _ => b) j
    simp [key,ha] at bk
    simpa [key,ha,target,bk] using h.ordinary j ha
  · obtain ⟨eq,ne⟩ := h.singular j ha
    have pn := pin_pos ne
    have flip := bits_marked W sg S L j ha
    rw [←eq]
    cases b <;> cases hb : bits W sg S L (fun _ => true) j <;>
      simp_all [key,target]

/-- A single singular pull supplies every corner of both full resolution
cubes, even when the global carriers and the numbers of crossings differ. -/
def SingularChart.resolutions {n m : ℕ} {W V : GPVPositionedWord} {sg tg : ℕ → Bool}
    {S : OneHole.PeriodicShadow n} {T : OneHole.PeriodicShadow m}
    {L : W.ActiveLabel ≃ Fin n} {M : V.ActiveLabel ≃ Fin m}
    (C : SingularChart W V sg tg S T L M) : PullChart W V sg tg S T L M := by
  classical
  let U := Finset.univ.image S.visit ∪ Finset.univ.image T.visit
  have cvS (j) : S.visit j ∈ U := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have cvT (j) : T.visit j ∈ U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let E : Sites := ⟨U,fun r h => by
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact S.inPeriod j
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact T.inPeriod j,
    fun r => (C.tag r).map Prod.fst⟩
  have label {k : ℕ} {X : GPVPositionedWord} {s : ℕ → Bool} {Y : OneHole.PeriodicShadow k}
      {J : X.ActiveLabel ≃ Fin k} (h : VisitData X s Y J C.g C.z C.tag) (j e) :
      E.tag (Y.visit (j,e)) = key X (J.symm j) := by
    change (C.tag _).map Prod.fst = _
    rw [h.labels,polarity]
    cases key X (J.symm j) <;> rfl
  refine ⟨E,⟨cvS,label C.oldVisits⟩,⟨cvT,label C.newVisits⟩,refHeight E C.tag C.g C.z,
    ref_smooth E C.tag C.smooth C.z,ref_periodic E C.tag C.periodic C.z,
    ref_fits C.oldVisits E cvS,ref_fits C.newVisits E cvT,⟨C.frame,C.z,fun t => ?_⟩⟩
  rcases C.pieces t with ⟨y,hs,ht,hz⟩ | ⟨eq,out⟩
  · exact Or.inl ⟨y,hs,ht,fun b => by simp [refHeight,hz,pin]⟩
  · refine Or.inr ⟨eq,out.imp_right (Or.imp_right ?_)⟩
    apply Or.imp
    · intro low b
      have room := (abs_le.mp (ref_room E C.tag C.g C.z b t)).2
      linarith
    · intro high b
      have room := (abs_le.mp (ref_room E C.tag C.g C.z b t)).1
      linarith

end
end KnotRemanence.Oriented.PullValue
