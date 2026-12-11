import OrientedRemanenceCore
namespace KnotRemanence.Oriented.DegreeOne
open Set Topology
noncomputable section
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def branchTime (A B : ℝ) (u : Flat.D) : ℝ :=
  u.elim (fun s : Flat.I => A+(B-A)*(s.val+1)/2) (fun s : Flat.I => A+1-(A+1-B)*(s.val+1)/2)

private def bend (d x : ℝ) : ℝ := if x ≤ 1/2 then 2*d*x else d+2*(1-d)*(x-1/2)
private theorem bend_left {d x : ℝ} (h : x ≤ 1/2) : bend d x = 2*d*x := if_pos h
private theorem bend_right {d x : ℝ} (h : 1/2 ≤ x) : bend d x = d+2*(1-d)*(x-1/2) := by
  rcases h.eq_or_lt with rfl|h
  · simp [bend];ring
  · exact if_neg (not_le.mpr h)

private theorem increasing {d : ℝ} (hd : 0<d) (h1 : d<1) : StrictMono (bend d) := by
  intro x y xy
  by_cases hx : x ≤ 1/2
  · by_cases hy : y ≤ 1/2
    · rw [bend_left hx,bend_left hy]; exact mul_lt_mul_of_pos_left xy (by positivity)
    · rw [bend_left hx,bend_right (le_of_not_ge hy)]
      have h : 2*d*x ≤ 2*d*(1/2) := mul_le_mul_of_nonneg_left hx (by positivity)
      nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr (lt_of_not_ge hy))]
  · rw [bend_right (le_of_not_ge hx),bend_right ((le_of_not_ge hx).trans xy.le)]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right xy _) (by positivity)) _

private def fold (x : ℝ) := 1-4*|x-1/2|
private theorem fold_on (u : Flat.D) : fold (Flat.param u) = Flat.pos u := by
  rcases u with v|v
  · change 1-4*|((v:ℝ)+1)/4-1/2| = v.val
    rw [abs_of_nonpos (by linarith [v.property.2] : ((v:ℝ)+1)/4-1/2 ≤ 0)]; ring
  · change 1-4*|(1-((v:ℝ)+1)/4)-1/2| = v.val
    rw [abs_of_nonneg (by linarith [v.property.2] : 0 ≤ (1-((v:ℝ)+1)/4)-1/2)]; ring

private theorem lift_endpoints {F : ℝ → ℝ} (eq : F 0 = F 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    AddCircle.liftIco 1 0 F (x : AddCircle (1:ℝ)) = F x := by
  rcases hx.2.eq_or_lt with he|h
  · subst x
    have h : ((1:ℝ):AddCircle (1:ℝ)) = ((0:ℝ):AddCircle (1:ℝ)) := by simp
    rw [h,AddCircle.liftIco_zero_coe_apply (show (0:ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩),eq]
  · exact AddCircle.liftIco_zero_coe_apply ⟨hx.1,h⟩

/-- The inverse of a positive degree-one clock is positive. -/
theorem positive_inverse {e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)} (pos : PositiveClock e) :
    PositiveClock e.symm := by
  obtain ⟨f,inc,per,val⟩ := pos
  have p : Function.Periodic (fun t => f t-t) 1 := by intro t; dsimp;rw [per];ring
  have onto : Function.Surjective f := by
    intro t
    let a := (AddCircle.equivIco (1:ℝ) 0 (e.symm (t : AddCircle (1:ℝ)))).val
    have aeq : (a : AddCircle (1:ℝ)) = e.symm (t : AddCircle (1:ℝ)) := AddCircle.coe_equivIco
    have eq : (f a : AddCircle (1:ℝ)) = (t : AddCircle (1:ℝ)) := by rw [←val,aeq,e.apply_symm_apply]
    obtain ⟨n,hn⟩ : ∃ n : ℤ, n • (1:ℝ) = t-f a := by
      rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub,eq,sub_self]
    have hp := p.zsmul n a
    refine ⟨a+n • (1:ℝ),?_⟩
    change f (a+n • (1:ℝ)) - (a+n • (1:ℝ)) = f a-a at hp
    linarith
  let g := inc.orderIsoOfSurjective f onto
  refine ⟨g.symm,g.symm.strictMono,fun t => ?_,fun t => ?_⟩
  · apply g.injective
    rw [g.apply_symm_apply]
    change t + 1 = f (g.symm t + 1)
    rw [per,show f (g.symm t)=t from g.apply_symm_apply t]
  · apply e.injective
    rw [e.apply_symm_apply,val,show f (g.symm t)=t from g.apply_symm_apply t]

/-- The positive circle clock puts the two height branches on the complementary
arcs cut at A and B. The height is a continuous periodic triangular wave. -/
theorem bridge_clock {A B : ℝ} (lt : A < B) (gap : B < A+1) :
    ∃ (e : AddCircle (1:ℝ) ≃ₜ AddCircle (1:ℝ)) (H : ℝ → ℝ),
      PositiveClock e ∧ Continuous H ∧ Function.Periodic H 1 ∧
      (∀ u, e ((Flat.param u : ℝ) : AddCircle (1:ℝ)) = (branchTime A B u : AddCircle (1:ℝ))) ∧
      (∀ u, H (branchTime A B u) = Flat.pos u) := by
  let d := B-A
  have d0 : 0<d := sub_pos.mpr lt
  have d1 : d<1 := by dsimp [d]; linarith
  have z : bend d 0 = 0 := by norm_num [bend]
  have o : bend d 1 = 1 := by rw [bend_right (by norm_num)]; ring
  have cont : Continuous (bend d) := by
    apply Continuous.if_le <;> first | fun_prop | intro x h; rw [h]; ring
  obtain ⟨c,pc,ec⟩ := clock_of_interval _ cont (increasing d0 d1) z o
  let e := c.trans (Homeomorph.addRight (A : AddCircle (1:ℝ)))
  have clock (x : ℝ) (h : x ∈ Icc (0:ℝ) 1) :
      e (x : AddCircle (1:ℝ)) = ((A+bend d x : ℝ) : AddCircle (1:ℝ)) := by
    change c _ + (A : AddCircle (1:ℝ)) = _
    rw [AddCircle.coe_add,add_comm]
    congr 1
    rcases h.2.eq_or_lt with eq|h1
    · subst x; rw [o]
      have cc : ((1:ℝ) : AddCircle (1:ℝ)) = ((0:ℝ) : AddCircle (1:ℝ)) := by simp
      rw [cc,ec 0 ⟨le_rfl,zero_lt_one⟩,z]
    · exact ec x ⟨h.1,h1⟩
  have bounds (u : Flat.D) : Flat.param u ∈ Icc (0:ℝ) 1 := by
    cases u with
    | inl v => change 0≤((v:ℝ)+1)/4 ∧ ((v:ℝ)+1)/4≤1; constructor <;> linarith [v.property.1,v.property.2]
    | inr v => change 0≤1-((v:ℝ)+1)/4 ∧ 1-((v:ℝ)+1)/4≤1; constructor <;> linarith [v.property.1,v.property.2]
  have aligned (u : Flat.D) : e ((Flat.param u : ℝ) : AddCircle (1:ℝ)) =
      (branchTime A B u : AddCircle (1:ℝ)) := by
    rw [clock _ (bounds _)]
    congr 1
    rcases u with v|v
    · change A+bend d (((v:ℝ)+1)/4) = A+(B-A)*(v.val+1)/2
      rw [bend_left (by linarith [v.property.2])]; dsimp [d]; ring
    · change A+bend d (1-((v:ℝ)+1)/4) = A+1-(A+1-B)*(v.val+1)/2
      rw [bend_right (by linarith [v.property.2])]; dsimp [d]; ring
  let φ := AddCircle.liftIco 1 0 fold
  let H (x : ℝ) := φ (e.symm (x : AddCircle (1:ℝ)))
  have ends : fold 0 = fold 1 := by norm_num [fold]
  have cφ : Continuous φ := AddCircle.liftIco_zero_continuous ends (by unfold fold;fun_prop)
  refine ⟨e,H,?_,cφ.comp (e.symm.continuous.comp (AddCircle.continuous_mk' (1:ℝ))),?_,aligned,?_⟩
  · obtain ⟨f,mono,per,val⟩ := pc
    refine ⟨fun t => f t+A,fun _ _ h => add_lt_add_left (mono h) _,fun t => ?_,fun t => ?_⟩
    · change f (t+1)+A = f t+A+1
      rw [per]; ring
    · change c (t : AddCircle (1:ℝ)) + (A:AddCircle (1:ℝ)) = _
      rw [val,AddCircle.coe_add]
  · intro x; unfold H; rw [AddCircle.coe_add_period]
  · intro u
    unfold H
    rw [← aligned,e.symm_apply_apply]
    exact (lift_endpoints ends (bounds u)).trans (fold_on u)

#print axioms positive_inverse
#print axioms bridge_clock
end
end KnotRemanence.Oriented.DegreeOne
