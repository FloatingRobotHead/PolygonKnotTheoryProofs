import TrexagonCompat
import Trefoil.Ambient

namespace Trefoil.Tangle
open Set Metric
open scoped NNReal Topology

private theorem push_mark {B : Type*} [TopologicalSpace B] (p q : C(B,ℂ)) {r : ℝ}
    (hr : 0 < r) (close : ∀ b, dist (q b) (p b) ≤ r/2) :
    ∃ H : B × ℂ ≃ₜ B × ℂ, (∀ z, (H z).1 = z.1) ∧
      (∀ b, H (b,p b) = (b,q b)) ∧
      (∀ b x, r ≤ dist x (p b) → H (b,x) = (b,x)) ∧
      (∀ b x, p b = q b → H (b,x) = (b,x)) := by
  let d (b : B) := r⁻¹ • (q b - p b)
  have small (b) : ‖d b‖ ≤ 1/2 := by
    simp only [d,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),←dist_eq_norm,
      inv_mul_eq_div,div_le_iff₀ hr]
    linarith [close b]
  let w (b : B) (x : ℂ) := max (r - dist x (p b)) 0
  have lip (b) : LipschitzWith 1 (w b) := by
    apply LipschitzWith.max_const
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    exact abs_dist_sub_le x y _
  let f (z : B × ℂ) (x : ℂ) := z.2 - w z.1 x • d z.1
  have contr (z) : ContractingWith (1/2) (f z) := by
    refine ⟨by apply NNReal.coe_lt_coe.mp; norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (z.2-_) (z.2-_) ≤ _
    rw [dist_eq_norm,sub_sub_sub_cancel_left,←sub_smul,norm_smul,Real.norm_eq_abs,←Real.dist_eq]
    have L := (lip z.1).dist_le_mul y x
    simp only [NNReal.coe_one,one_mul, dist_comm y x] at L
    calc
      _ ≤ dist x y * (1/2 : ℝ) := mul_le_mul L (small _) (norm_nonneg _) dist_nonneg
      _ = _ := by norm_num; ring
  let inv (z : B × ℂ) := (contr z).fixedPoint (f z)
  have ci : Continuous inv := continuous_fixed f contr (fun _ => by dsimp [f,w,d]; fun_prop)
  let F (z : B × ℂ) := (z.1,z.2+w z.1 z.2 • d z.1)
  let H : B × ℂ ≃ₜ B × ℂ := {
    toFun := F
    invFun := fun z => (z.1,inv z)
    left_inv := fun z => Prod.ext rfl ((contr (F z)).fixedPoint_unique (x := z.2)
      (by change (z.2+_)-_=z.2; abel)).symm
    right_inv := fun z => Prod.ext rfl (eq_add_of_sub_eq ((contr z).fixedPoint_isFixedPt.eq)).symm
    continuous_toFun := by dsimp [F,w,d]; fun_prop
    continuous_invFun := continuous_fst.prodMk ci }
  refine ⟨H,fun _ => rfl,?_,?_,?_⟩
  · intro b
    change F (b,p b) = _
    simp [F,w,d,hr.le,smul_smul,hr.ne']
  · intro b x hx
    change F (b,x) = _
    simp [F,w,max_eq_right (sub_nonpos.mpr hx)]
  · intro b x eq
    change F (b,x) = _
    simp [F,d,eq]

private theorem push_pair {B : Type*} [TopologicalSpace B]
    (p q P Q : C(B,ℂ)) {r : ℝ} (hr : 0 < r)
    (cp : ∀ b, dist (P b) (p b) ≤ r/2) (cq : ∀ b, dist (Q b) (q b) ≤ r/2)
    (gap : ∀ b, 2*r ≤ dist (p b) (q b))
    (inside : ∀ b, ‖p b‖ + r ≤ 1 ∧ ‖q b‖ + r ≤ 1) :
    ∃ H : B × ℂ ≃ₜ B × ℂ, (∀ z, (H z).1 = z.1) ∧
      (∀ b, H (b,p b) = (b,P b) ∧ H (b,q b) = (b,Q b)) ∧
      (∀ b x, 1 ≤ ‖x‖ → H (b,x) = (b,x)) ∧
      (∀ b x, p b = P b → q b = Q b → H (b,x) = (b,x)) := by
  obtain ⟨F,levelF,moveF,outF,eqF⟩ := push_mark p P hr cp
  obtain ⟨G,levelG,moveG,outG,eqG⟩ := push_mark q Q hr cq
  refine ⟨F.trans G,fun z => (levelG _).trans (levelF z),?_,?_,?_⟩
  · intro b
    have farP : r ≤ dist (P b) (q b) := by
      linarith [gap b, cp b, dist_triangle_left (p b) (q b) (P b), dist_comm (q b) (P b),
        dist_comm (p b) (P b)]
    have farQ : r ≤ dist (q b) (p b) := by rw [dist_comm]; linarith [gap b]
    change G (F _) = _ ∧ G (F _) = _
    rw [moveF,outF _ _ farQ,outG _ _ farP,moveG]
    exact ⟨rfl,rfl⟩
  · intro b x hx
    have far {v : ℂ} (hv : ‖v‖ + r ≤ 1) : r ≤ dist x v := by
      linarith [norm_sub_norm_le x v, dist_eq_norm x v]
    change G (F _) = _
    rw [outF _ _ (far (inside b).1), outG _ _ (far (inside b).2)]
  · intro b x ep eq
    change G (F _) = _
    rw [eqF _ _ ep,eqG _ _ eq]

theorem time_subdivision {h : ℝ} (hpos : 0 < h) :
    ∃ (n : ℕ) (time : ℕ → Time → Time), (∀ j, Continuous (time j)) ∧
      (∀ t, time 0 t = 0) ∧ (∀ j, time j 0 = 0) ∧ (∀ t, time n t = t) ∧
      ∀ j t, dist (time (j+1) t) (time j t) ≤ h := by
  let time (j : ℕ) (t : Time) : Time := ⟨min (t:ℝ) (j*h),
    le_min t.property.1 (mul_nonneg (Nat.cast_nonneg _) hpos.le),
    (min_le_left ..).trans t.property.2⟩
  have start (t : Time) : time 0 t = 0 := Subtype.ext (by simp [time,t.property.1])
  have zero (j : ℕ) : time j 0 = 0 := Subtype.ext (by simp [time,mul_nonneg (Nat.cast_nonneg j) hpos.le])
  have ct (j : ℕ) : Continuous (time j) := Continuous.subtype_mk (by fun_prop :
    Continuous (fun t : Time => min (t:ℝ) (j*h))) _
  obtain ⟨n,hn⟩ := exists_nat_gt (1/h)
  refine ⟨n,time,ct,start,zero,fun t => Subtype.ext (min_eq_left
    (t.property.2.trans ((div_lt_iff₀ hpos).mp hn).le)),?_⟩
  intro j v
  change dist ((time (j+1) v):ℝ) ((time j v):ℝ) ≤ h
  rw [Real.dist_eq,abs_le]
  change -h ≤ min _ (((j+1:ℕ):ℝ)*h) - min _ ((j:ℝ)*h) ∧
    min _ (((j+1:ℕ):ℝ)*h) - min _ ((j:ℝ)*h) ≤ h
  rw [Nat.cast_succ, add_mul,one_mul]
  have a : (j:ℝ)*h ≤ j*h+h := by linarith
  have b := min_le_min_left (v:ℝ) a
  refine ⟨by linarith,?_⟩
  rcases le_total (v:ℝ) (j*h) with low|high
  · rw [min_eq_left low, min_eq_left (low.trans a)]
    linarith
  · rw [min_eq_right high]
    linarith [min_le_right (v:ℝ) (j*h+h)]

theorem extend_two_strands (p q : C(Time × Time, ℂ))
    (inside : ∀ v, ‖p v‖ < 1 ∧ ‖q v‖ < 1) (apart : ∀ v, p v ≠ q v) :
    ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
      (∀ v, (H v).1 = v.1) ∧
      (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
      (∀ t z, H ((t,z),p (0,z)) = ((t,z),p (t,z)) ∧
              H ((t,z),q (0,z)) = ((t,z),q (t,z))) ∧
      (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
      (∀ z, (∀ t, p (t,z) = p (0,z) ∧ q (t,z) = q (0,z)) →
        ∀ t x, H ((t,z),x) = ((t,z),x)) := by
  let m (v : Time × Time) := min (1-‖p v‖) (min (1-‖q v‖) (dist (p v) (q v)/2))
  have cm : Continuous m := by dsimp [m]; fun_prop
  obtain ⟨v₀,_,best⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ : Set (Time × Time)).Nonempty) cm.continuousOn
  let r := m v₀
  have hr : 0 < r := lt_min (sub_pos.mpr (inside _).1)
    (lt_min (sub_pos.mpr (inside _).2) (half_pos (dist_pos.mpr (apart _))))
  have bounds (v : Time × Time) :
      ‖p v‖+r ≤ 1 ∧ ‖q v‖+r ≤ 1 ∧ 2*r ≤ dist (p v) (q v) := by
    have H : r ≤ m v := best (mem_univ v)
    obtain ⟨a,b,c⟩ := (le_min_iff.mp H).imp_right le_min_iff.mp
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨dp,hp,moveP⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (r/2) (half_pos hr)
  obtain ⟨dq,hq,moveQ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous q.continuous) (r/2) (half_pos hr)
  let h := min dp dq / 2
  have hpos : 0 < h := half_pos (lt_min hp hq)
  have hdp : h < dp := (half_lt_self (lt_min hp hq)).trans_le (min_le_left ..)
  have hdq : h < dq := (half_lt_self (lt_min hp hq)).trans_le (min_le_right ..)
  obtain ⟨n,time,ct,start,zero,doneAt,step⟩ := time_subdivision hpos
  let atStep (j : ℕ) : C(Time × Time, Time × Time) :=
    ⟨fun v => (time j v.1,v.2), ((ct j).comp continuous_fst).prodMk continuous_snd⟩
  have near (j : ℕ) (v : Time × Time) : dist (atStep (j+1) v) (atStep j v) ≤ h := by
    simpa [atStep,Prod.dist_eq, max_le_iff, hpos.le] using! step j v.1
  let Good (j : ℕ) := ∃ H : (Time × Time) × ℂ ≃ₜ (Time × Time) × ℂ,
    (∀ v, (H v).1 = v.1) ∧ (∀ z x, H ((0,z),x) = ((0,z),x)) ∧
    (∀ v, H (v,p (0,v.2)) = (v,p (atStep j v)) ∧ H (v,q (0,v.2)) = (v,q (atStep j v))) ∧
    (∀ v x, 1 ≤ ‖x‖ → H (v,x) = (v,x)) ∧
    (∀ z, (∀ t, p (t,z) = p (0,z) ∧ q (t,z) = q (0,z)) →
      ∀ t x, H ((t,z),x) = ((t,z),x))
  have all (j) : Good j := by
    induction j with
    | zero =>
      refine ⟨Homeomorph.refl _,fun _ => rfl,fun _ _ => rfl,?_,fun _ _ _ => rfl,fun _ _ _ _ => rfl⟩
      intro v
      change (_,_) = (_,p (time 0 v.1,v.2)) ∧ (_,_) = (_,q (time 0 v.1,v.2))
      rw [start]
      exact ⟨rfl,rfl⟩
    | succ j ih =>
      obtain ⟨F,levF,startF,markF,rimF,faceF⟩ := ih
      obtain ⟨G,levG,markG,rimG,faceG⟩ := push_pair
        (p.comp (atStep j)) (q.comp (atStep j)) (p.comp (atStep (j+1))) (q.comp (atStep (j+1)))
        hr (fun v => (moveP ((near j v).trans_lt hdp)).le) (fun v => (moveQ ((near j v).trans_lt hdq)).le)
        (fun v => (bounds (atStep j v)).2.2) (fun v => ⟨(bounds _).1,(bounds _).2.1⟩)
      refine ⟨F.trans G,fun v => (levG _).trans (levF v),?_,?_,?_,?_⟩
      · intro z x
        change G (F _) = _
        rw [startF]
        apply faceG <;> simp [atStep,zero]
      · intro v
        change G (F _) = _ ∧ G (F _) = _
        rw [(markF v).1,(markF v).2]
        exact markG v
      · intro v x hx
        change G (F _) = _
        rw [rimF _ _ hx,rimG _ _ hx]
      · intro z hz t x
        change G (F _) = _
        rw [faceF _ hz]
        apply faceG
        · exact (hz _).1.trans (hz _).1.symm
        · exact (hz _).2.trans (hz _).2.symm
  obtain ⟨H,level,st,marks,rim,face⟩ := all n
  exact ⟨H,level,st,fun t z => by simpa [atStep,doneAt] using! marks (t,z),rim,face⟩

end Trefoil.Tangle
