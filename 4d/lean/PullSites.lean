import PullTangent
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

theorem timeEq_refl (t : ℝ) : TimeEq t t := ⟨0,by simp⟩
theorem timeEq_symm {s t : ℝ} (h : TimeEq s t) : TimeEq t s :=
  (timeEq_iff_clock 0 t s).mpr ((timeEq_iff_clock 0 s t).mp h).symm
theorem timeEq_trans {s t u : ℝ} (a : TimeEq s t) (b : TimeEq t u) : TimeEq s u :=
  (timeEq_iff_clock 0 s u).mpr (((timeEq_iff_clock 0 s t).mp a).trans ((timeEq_iff_clock 0 t u).mp b))

theorem old_stationary {ρ : ℝ} (hw : ρ ≤ B.width) {q : Fin n × Bool}
    (nq : q ≠ (E.i,!E.e)) : ρ < |clock E.remote (S.visit q)| := by
  by_contra! bad
  let u := clock E.remote (S.visit q)
  let p : Plane := (E.a,u)
  have hp : p∈E.box B.width :=
    ⟨⟨by linarith [B.positive],by linarith [B.positive,E.before]⟩,abs_le.mp (bad.trans hw)⟩
  have h : S.curve (S.visit (q.1,!q.2)) = B.chart p := by
    have e : S.curve (S.visit (q.1,!q.2))=S.curve (S.visit q) := by
      obtain ⟨i,b⟩ := q; cases b
      · exact (S.pair _).symm
      · exact S.pair _
    exact e.trans (original_clock B _)
  have v := timeEq_clock E.remote (S.visit q)
  rcases B.only p hp _ h with ⟨hu,_⟩|⟨_,eq⟩|⟨eq,_⟩
  · change u=0 at hu
    change TimeEq _ (E.remote+u) at v
    rw [hu,add_zero] at v
    exact nq (S.distinct (timeEq_same (S.inPeriod _) (S.inPeriod _) v))
  · have same := timeEq_trans v (timeEq_symm eq)
    have d := congrArg Prod.snd (S.distinct (timeEq_same (S.inPeriod _) (S.inPeriod _) same))
    simp at d
  · exact E.before.ne eq

abbrev PullLabel (E : Selected S) := Sum {j : Fin n // j ≠ E.i} (Option Bool)

def offset (ρ : ℝ) : Option Bool → ℝ
  | none => 0
  | some false => -(ρ/2)
  | some true => ρ/2

theorem offset_small {ρ : ℝ} (hr : 0<ρ) (j : Option Bool) : |offset ρ j| < ρ := by
  rcases j with _|(_|_) <;> rw [abs_lt] <;> constructor <;> simp [offset] <;> linarith

theorem offset_inj {ρ : ℝ} (hr : 0<ρ) : Function.Injective (offset ρ) := by
  rintro (_|(_|_)) (_|(_|_)) h <;> try rfl
  all_goals simp [offset] at h; linarith

def still (ρ : ℝ) : Option Bool → ℝ
  | none => L.f (1/16)
  | some f => E.other+B.k*offset ρ (some f)

def raw (ρ : ℝ) : PullLabel E → Bool → ℝ
  | .inl j,b => S.visit (j.val,b)
  | .inr j,false => E.remote+offset ρ j
  | .inr j,true => still B L ρ j

def point (ρ : ℝ) : PullLabel E → Plane
  | .inl j => S.curve (S.visit (j.val,false))
  | .inr j => moved B L ρ (offset ρ j)

theorem new_at {ρ : ℝ} (hr : 0<ρ) (hs : ρ≤1/4) (j : Option Bool) :
    newPair B L ρ (E.remote+offset ρ j) (still B L ρ j) := by
  have near : |offset ρ j| < 1/2 := by linarith [offset_small hr j]
  have c := clock_near (r:=E.remote) (abs_lt.mp near).1.le (abs_lt.mp near).2
  unfold newPair; rw [c]
  rcases j with _|(_|_)
  · exact Or.inl ⟨rfl,timeEq_refl _⟩
  · exact Or.inr ⟨Or.inl rfl,timeEq_refl _⟩
  · exact Or.inr ⟨Or.inr rfl,timeEq_refl _⟩

theorem raw_at {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4)
    (j : PullLabel E) (b : Bool) : pulled B L ρ (raw B L ρ j b) = point B L ρ j := by
  rcases j with j|j
  · have h := old_stationary B hw (q:=(j.val,b)) (fun eq => j.property (congrArg Prod.fst eq))
    change pulled B L ρ (S.visit (j.val,b))=S.curve (S.visit (j.val,false))
    rw [pulled_fixed B L hr h.le]
    cases b
    · rfl
    · exact (S.pair _).symm
  · have near : |offset ρ j| < 1/2 := by linarith [offset_small hr j]
    have eq := pulled_local B L (ρ:=ρ) (u:=offset ρ j) (abs_lt.mp near).1.le (abs_lt.mp near).2
    cases b
    · exact eq
    · exact (newPair_hit B L hr hw (new_at B L hr hs j)).1.symm.trans eq

private theorem unique_original {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (j : Option Bool) (t : ℝ)
    (h : S.curve t = point B L ρ (.inr j)) : TimeEq t (still B L ρ j) := by
  let u := offset ρ j
  have hu : |u|≤B.width := (offset_small hr j).le.trans hw
  rcases B.only _ (in_box B L (ρ:=ρ) hu) t h with ⟨z,e⟩|⟨z,_⟩|⟨z,e⟩
  · change u=0 at z
    have j0 : j=none := offset_inj hr z
    subst j; simpa [u,offset,still,pushed_center,TimeEq] using e
  · have impossible : pushed L ρ u ≠ E.a := by
      rcases j with _|(_|_) <;> dsimp [u,offset]
      · rw [pushed_center]; exact (E.before.trans (pivot_beyond B L)).ne'
      · rw [(pushed_crossings L hr _).mpr (Or.inl rfl)]; exact E.before.ne'
      · rw [(pushed_crossings L hr _).mpr (Or.inr rfl)]; exact E.before.ne'
    exact (impossible z).elim
  · rcases j with _|j
    · change pushed L ρ 0=E.b at z
      rw [pushed_center] at z
      exact ((pivot_beyond B L).ne' z).elim
    · exact e

theorem point_injective {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) : Function.Injective (point B L ρ) := by
  have diff (i : {j : Fin n // j≠E.i}) (j : Option Bool) :
      point B L ρ (.inl i) ≠ point B L ρ (.inr j) := by
    intro eq
    have a := unique_original B L hr hw j _ eq
    have b := unique_original B L hr hw j _ ((S.pair i.val).symm.trans eq)
    have d := timeEq_same (S.inPeriod _) (S.inPeriod _) (timeEq_trans a (timeEq_symm b))
    simpa using congrArg Prod.snd (S.distinct d)
  rintro (i|i) (j|j) eq
  · by_cases same : i=j
    · exact congrArg Sum.inl same
    have ne : S.visit (i.val,false)≠S.visit (j.val,false) :=
      fun e => same (Subtype.ext (congrArg Prod.fst (S.distinct e)))
    obtain ⟨k,b,h,g⟩ := S.complete _ (S.inPeriod _) _ (S.inPeriod _) ne eq
    exact congrArg Sum.inl (Subtype.ext ((congrArg Prod.fst (S.distinct h)).trans (congrArg Prod.fst (S.distinct g)).symm))
  · exact (diff _ _ eq).elim
  · exact (diff _ _ eq.symm).elim
  · exact congrArg Sum.inr (offset_inj hr (moved_injective B L ((offset_small hr i).le.trans hw)
      ((offset_small hr j).le.trans hw) eq))

end
end KnotRemanence.Oriented.EdgeStrip.Selected
