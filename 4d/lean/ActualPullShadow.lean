import PullSites
import Mathlib.Analysis.Calculus.Deriv.Shift
namespace KnotRemanence.Oriented.EdgeStrip.Selected
open Set Filter Topology
open scoped ContDiff
noncomputable section
variable {n : ℕ} {S : OneHole.PeriodicShadow n} {E : Selected S}
variable (B : E.CleanBox) (L : Scale E.a E.b B.width)

theorem raw_transverse {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) (j : PullLabel E) :
    pullPlaneDet (deriv (pulled B L ρ) (raw B L ρ j false)) (deriv (pulled B L ρ) (raw B L ρ j true)) ≠ 0 := by
  rcases j with j|(_|b)
  · have off (b : Bool) := old_stationary B hw (q:=(j.val,b)) (fun h => j.property (congrArg Prod.fst h))
    change pullPlaneDet (deriv _ (S.visit (j.val,false))) (deriv _ (S.visit (j.val,true)))≠0
    rw [(pulled_eq_near_stationary B L hr hs (off false)).deriv_eq,(pulled_eq_near_stationary B L hr hs (off true)).deriv_eq]
    exact S.transverse _
  · have hin := B.inside (in_box B L (ρ:=ρ) (u:=0) (by simpa using B.positive.le))
    rw [pushed_center] at hin
    have eq := pivot_transversality B L hr hw hs
    intro zero
    apply B.nondegenerate _ hin
    rw [←eq]
    simpa [raw,offset,still,pullPlaneDet] using (show _ from
      (by dsimp [raw,offset,still,pullPlaneDet] at zero ⊢; rw [add_zero] at zero; linarith : pullPlaneDet
       (deriv (pulled B L ρ) (L.f (1/16))) (deriv (pulled B L ρ) E.remote)=0))
  · let u := offset ρ (some b)
    have root : u= -(ρ/2) ∨ u=ρ/2 := by cases b <;> simp [u,offset]
    have hin := B.inside (in_box B L (ρ:=ρ) (u:=u) ((offset_small hr _).le.trans hw))
    rw [(pushed_crossings L hr u).mpr root] at hin
    change pullPlaneDet (deriv _ (E.remote+u)) (deriv _ (E.other+B.k*u))≠0
    rw [fresh_transversality B L hr hw hs root]
    have nz : deriv (pushed L ρ) u ≠ 0 := by
      rcases root with h|h <;> rw [h]
      · exact (pushed_transverse L hr).1.ne'
      · exact (pushed_transverse L hr).2.ne
    exact mul_ne_zero (mul_ne_zero nz (by rcases B.sign with h|h <;> rw [h] <;> norm_num)) (B.nondegenerate _ hin)

theorem timeEq_fract (x : ℝ) : TimeEq x (Int.fract x) :=
  ⟨-⌊x⌋,by unfold Int.fract; push_cast; ring⟩

theorem timeEq_deriv {f : ℝ → Plane} (per : Function.Periodic f 1) {s t : ℝ} :
    TimeEq s t → deriv f s = deriv f t := by
  rintro ⟨m,rfl⟩
  have h : (fun x : ℝ => f (x+(m:ℝ))) = f := funext (fun x => by simpa using per.int_mul m x)
  rw [←deriv_comp_add_const f (m:ℝ) s,h]

private theorem timeEq_iff_fract {s t : ℝ} : TimeEq s t ↔ Int.fract s=Int.fract t := by
  unfold TimeEq; rw [Int.fract_eq_fract]
  constructor <;> rintro ⟨m,h⟩ <;> refine ⟨-m,?_⟩ <;> push_cast <;> linarith

theorem raw_injective {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) :
    Function.Injective (fun q : PullLabel E × Bool => Int.fract (raw B L ρ q.1 q.2)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have eq := timeEq_iff_fract.mpr h
  have same := timeEq_apply (pulled_periodic B L ρ) eq
  rw [raw_at B L hr hw hs,raw_at B L hr hw hs] at same
  obtain rfl := point_injective B L hr hw same
  have dz (v : Plane) : pullPlaneDet v v=0 := by unfold pullPlaneDet; ring
  cases b <;> cases c <;> try rfl
  · exact ((raw_transverse B L hr hw hs i) (by rw [timeEq_deriv (pulled_periodic B L ρ) eq,dz])).elim
  · exact ((raw_transverse B L hr hw hs i) (by rw [←timeEq_deriv (pulled_periodic B L ρ) eq,dz])).elim

private theorem same_frac {s t : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (h : TimeEq s t) :
    s = Int.fract t := (Int.fract_eq_self.mpr hs).symm.trans (timeEq_iff_fract.mp h)

private theorem raw_new {ρ s t : ℝ} (h : newPair B L ρ s t) :
    ∃ j : Option Bool, TimeEq s (raw B L ρ (.inr j) false) ∧ TimeEq t (raw B L ρ (.inr j) true) := by
  have e := timeEq_clock E.remote s
  rcases h with ⟨hu,h⟩|⟨hu|hu,h⟩
  · exact ⟨none,by rwa [hu] at e,h⟩
  · exact ⟨some false,by rwa [hu] at e,by rwa [hu] at h⟩
  · exact ⟨some true,by rwa [hu] at e,by rwa [hu] at h⟩

theorem raw_complete {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) {s t : ℝ}
    (ps : s ∈ Ico (0:ℝ) 1) (pt : t ∈ Ico (0:ℝ) 1) (ne : s≠t)
    (hit : pulled B L ρ s=pulled B L ρ t) :
    ∃ j : PullLabel E, ∃ b, s=Int.fract (raw B L ρ j b) ∧ t=Int.fract (raw B L ρ j (!b)) := by
  rcases (pulled_double_points B L hr hw (fun h => ne (timeEq_same ps pt h))).mp hit with ⟨os,ot,eq⟩|h|h
  · obtain ⟨k,b,h,g⟩ := S.complete s ps t pt ne eq
    have nk : k≠E.i := by
      intro same
      subst k
      have atR : clock E.remote E.remote=0 := by simpa using (clock_near (r:=E.remote) (u:=0) (by norm_num) (by norm_num))
      have e : b=(!E.e) ∨ (!b)=(!E.e) := by cases b <;> cases E.e <;> decide
      rcases e with e|e
      · rw [h,e,atR,abs_zero] at os; linarith
      · rw [g,e,atR,abs_zero] at ot; linarith
    exact ⟨.inl ⟨k,nk⟩,b,h.trans (Int.fract_eq_self.mpr (S.inPeriod _)).symm,
      g.trans (Int.fract_eq_self.mpr (S.inPeriod _)).symm⟩
  · obtain ⟨j,e,f⟩ := raw_new B L h
    exact ⟨.inr j,false,same_frac ps e,same_frac pt f⟩
  · obtain ⟨j,e,f⟩ := raw_new B L h
    exact ⟨.inr j,true,same_frac ps f,same_frac pt e⟩

theorem card_pull_label (E : Selected S) : Fintype.card (PullLabel E) = n+2 := by
  have pos := E.i.isLt
  simp [PullLabel,Fintype.card_subtype_compl]
  omega

/-- The actual pulled curve with its complete finite, injectively indexed
crossing catalogue and the two additional crossing labels. -/
def pulledShadow {ρ : ℝ} (hr : 0<ρ) (hw : ρ≤B.width) (hs : ρ≤1/4) : OneHole.PeriodicShadow (n+2) := by
  let e := Fintype.equivFinOfCardEq (card_pull_label E)
  let visit := fun j : Fin (n+2) × Bool => Int.fract (raw B L ρ (e.symm j.1) j.2)
  have val (j : Fin (n+2)) (b : Bool) :
      pulled B L ρ (visit (j,b))=point B L ρ (e.symm j) :=
    (timeEq_apply (pulled_periodic B L ρ) (timeEq_fract _)).symm.trans (raw_at B L hr hw hs _ _)
  refine ⟨pulled B L ρ,pulled_periodic B L ρ,pulled_smooth B L hr hs,pulled_regular B L hr hs hw,
    visit,fun j => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_,
    fun j => (val j false).trans (val j true).symm,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have same := raw_injective B L hr hw hs (a₁:=(e.symm i,b)) (a₂:=(e.symm j,c)) eq
    exact Prod.ext (e.symm.injective (congrArg Prod.fst same)) (congrArg (fun q : PullLabel E × Bool => q.2) same)
  · intro j
    have d (b : Bool) := timeEq_deriv (pulled_periodic B L ρ) (timeEq_fract (raw B L ρ (e.symm j) b))
    change pullPlaneDet (deriv _ (Int.fract _)) (deriv _ (Int.fract _)) ≠ 0
    rw [←d false,←d true]
    exact raw_transverse B L hr hw hs _
  · intro s ps t pt ne eq
    obtain ⟨j,b,h,g⟩ := raw_complete B L hr hw ps pt ne eq
    exact ⟨e j,b,by simpa [visit] using h,by simpa [visit] using g⟩

end
end KnotRemanence.Oriented.EdgeStrip.Selected
