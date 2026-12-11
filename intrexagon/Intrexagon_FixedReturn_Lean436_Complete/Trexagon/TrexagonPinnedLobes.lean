import TrexagonCompat
import ExteriorFiberOrder

namespace TrexagonTransfer.MarkedBandBall.DirectPin
open Set Metric Topology Filter
noncomputable section

theorem cylinder_of_local {L bad : Set XYZ} (lc : IsCompact L) (bc : IsClosed bad)
    (germ : ∀ᶠ p in 𝓝 (0 : XYZ), p ∈ L → p ∈ bad → p = 0)
    (fiber : ∀ p ∈ L, p ∈ bad → p.2 = 0 → p = 0) :
    ∃ r > (0 : ℝ), ∀ p ∈ L, ‖p.2‖ ≤ r → p ∈ bad → p = 0 := by
  obtain ⟨d, hd, localPart⟩ := Metric.eventually_nhds_iff.mp germ
  let remote := (L ∩ bad) ∩ (ball (0 : XYZ) d)ᶜ
  have hc : IsCompact remote := (lc.inter_right bc).inter_right isOpen_ball.isClosed_compl
  have away : ∀ p ∈ remote, 0 < ‖p.2‖ := by
    intro p hp
    apply norm_pos_iff.mpr
    intro eq
    have pp := fiber p hp.1.1 hp.1.2 eq
    exact hp.2 (pp ▸ mem_ball_self hd)
  obtain ⟨r, hr, lower⟩ := hc.exists_forall_le'
    (f := fun p : XYZ => ‖p.2‖) (continuous_norm.comp continuous_snd).continuousOn away
  refine ⟨r/2, half_pos hr, ?_⟩
  intro p hp pr pb
  by_cases h : p ∈ ball (0 : XYZ) d
  · exact localPart h hp pb
  · have bd := lower p ⟨⟨hp,pb⟩,h⟩
    linarith

theorem image_germ {α : Type*} [TopologicalSpace α] {K W : Set α}
    {f : α → XYZ} {P : XYZ → Prop}
    (kc : IsCompact K) (cf : ContinuousOn f K) (wo : IsOpen W)
    (central : ∀ u ∈ K, f u = 0 → u ∈ W)
    (nearby : ∀ u ∈ K, u ∈ W → P (f u)) :
    ∀ᶠ p in 𝓝 (0 : XYZ), p ∈ f '' K → P p := by
  have cut : IsCompact (K ∩ Wᶜ) := kc.inter_right wo.isClosed_compl
  have ck := cut.image_of_continuousOn (cf.mono inter_subset_left)
  have zeroAway : (0 : XYZ) ∉ f '' (K ∩ Wᶜ) := by
    rintro ⟨u,hu,eq⟩
    exact hu.2 (central u hu.1 eq)
  filter_upwards [ck.isClosed.isOpen_compl.mem_nhds zeroAway] with p hp
  rintro ⟨u,hu,rfl⟩
  apply nearby u hu
  by_contra h
  exact hp ⟨u,⟨hu,h⟩,rfl⟩

theorem pinned_lobe_graph {L U : Set XYZ} (lc : IsCompact L) (uc : IsCompact U)
    (lower : ∀ p ∈ L, p.1 ≤ 0) (upper : ∀ p ∈ U, 0 ≤ p.1)
    (meet : ∀ p ∈ L, p ∈ U → p = 0)
    (farPoint : ∃ p ∈ L, p.2 ≠ 0)
    (tilt : Plane → ℝ) (ct : Continuous tilt) (t0 : tilt 0 = 0)
    (localLow : ∀ᶠ p in 𝓝 (0 : XYZ), p ∈ L → p ≠ 0 → p.1 + tilt p.2 < 0)
    (localHigh : ∀ᶠ p in 𝓝 (0 : XYZ), p ∈ U → p ≠ 0 → 0 < p.1 + tilt p.2) :
    ∃ r > (0:ℝ), ∃ g : Plane → ℝ, Continuous g ∧
      (∀ v, ‖v‖ ≤ r → g v = 0) ∧
      (∀ p ∈ L, p ≠ 0 → p.1 + tilt p.2 < g p.2) ∧
      (∀ p ∈ U, p ≠ 0 → g p.2 < p.1 + tilt p.2) := by
  let h (p : XYZ) := p.1 + tilt p.2
  have ch : Continuous h := continuous_fst.add (ct.comp continuous_snd)
  have lowerCore : ∃ r > (0:ℝ), ∀ p ∈ L, ‖p.2‖ ≤ r → p ≠ 0 → h p < 0 := by
    obtain ⟨r,hr,clear⟩ := cylinder_of_local (bad := {p | 0 ≤ h p}) lc
      (isClosed_le continuous_const ch)
      (localLow.mono (fun p hp pL bad => by
        by_contra nz
        exact (not_lt_of_ge bad) (hp pL nz)))
      (fun p pL bad zero => by
        have b : 0 ≤ p.1 + tilt p.2 := bad
        rw [zero,t0,add_zero] at b
        exact Prod.ext (le_antisymm (lower p pL) b) zero)
    exact ⟨r,hr,fun p hp small nz => lt_of_not_ge (fun bad => nz (clear p hp small bad))⟩
  have upperCore : ∃ r > (0:ℝ), ∀ p ∈ U, ‖p.2‖ ≤ r → p ≠ 0 → 0 < h p := by
    obtain ⟨r,hr,clear⟩ := cylinder_of_local (bad := {p | h p ≤ 0}) uc
      (isClosed_le ch continuous_const)
      (localHigh.mono (fun p hp pU bad => by
        by_contra nz
        exact (not_lt_of_ge bad) (hp pU nz)))
      (fun p pU bad zero => by
        have b : p.1 + tilt p.2 ≤ 0 := bad
        rw [zero,t0,add_zero] at b
        exact Prod.ext (le_antisymm b (upper p pU)) zero)
    exact ⟨r,hr,fun p hp small nz => lt_of_not_ge (fun bad => nz (clear p hp small bad))⟩
  obtain ⟨s,hs,smallL⟩ := lowerCore
  obtain ⟨t,ht,smallU⟩ := upperCore
  obtain ⟨A,hA,Anz⟩ := farPoint
  let r := min (min s t) ‖A.2‖
  have rp : 0 < r := lt_min (lt_min hs ht) (norm_pos_iff.mpr Anz)
  have rs : r ≤ s := (min_le_left ..).trans (min_le_left s t)
  have rt : r ≤ t := (min_le_left ..).trans (min_le_right s t)
  let scale (v : Plane) := r⁻¹ • v
  have cs : Continuous scale := (continuous_const (y := r⁻¹)).smul continuous_id
  have scaleNorm (v : Plane) : ‖scale v‖ = ‖v‖/r := by
    simp [scale,norm_smul,Real.norm_eq_abs,abs_of_pos rp,div_eq_inv_mul]
  have si : Function.Injective scale := by
    intro v w eq
    have e := congrArg (fun q : Plane => r • q) eq
    simpa [scale,smul_smul,rp.ne'] using! e
  let lift (p : XYZ) : XYZ := (h p,scale p.2)
  have cl : Continuous lift := ch.prodMk (cs.comp continuous_snd)
  let outside : Set XYZ := {p | r ≤ ‖p.2‖}
  have co : IsClosed outside := isClosed_le continuous_const (continuous_norm.comp continuous_snd)
  let L' := lift '' (L ∩ outside)
  let U' := lift '' (U ∩ outside)
  have lc' : IsCompact L' := (lc.inter_right co).image cl
  have uc' : IsCompact U' := (uc.inter_right co).image cl
  have nl : L'.Nonempty := ⟨lift A,⟨A,⟨hA,(show r ≤ ‖A.2‖ from min_le_right _ _)⟩,rfl⟩⟩
  have nz {p : XYZ} (po : p ∈ outside) : p ≠ 0 := by
    intro eq
    have pe : r ≤ ‖p.2‖ := po
    exact (not_le_of_gt rp) (by simpa [eq] using! pe)
  have ord : BelowOnFibers L' U' := by
    rintro _ ⟨p,⟨pL,po⟩,rfl⟩ _ ⟨q,⟨qU,_⟩,rfl⟩ same
    have eq : p.2 = q.2 := si same
    have raw : p.1 < q.1 := by
      refine lt_of_le_of_ne ((lower p pL).trans (upper q qU)) ?_
      intro heights
      have pq : p = q := Prod.ext heights eq
      exact nz po (meet p pL (pq ▸ qU))
    change p.1 + tilt p.2 < q.1 + tilt q.2
    rw [eq]
    linarith
  have anchorMem (p : XYZ) (hp : p ∈ anchors) : p.1=0 ∧ ‖p.2‖ ≤ 1 :=
    ⟨hp.1,mem_closedBall_zero_iff.mp hp.2⟩
  have leftPin : BelowOnFibers L' anchors := by
    rintro _ ⟨p,⟨pL,po⟩,rfl⟩ q hq same
    obtain ⟨height,bd⟩ := anchorMem q hq
    change scale p.2 = q.2 at same
    have bound : ‖scale p.2‖ ≤ 1 := by rwa [same]
    rw [scaleNorm,div_le_one rp] at bound
    rw [height]
    exact smallL p pL (bound.trans rs) (nz po)
  have rightPin : BelowOnFibers anchors U' := by
    rintro p hp _ ⟨q,⟨qU,qo⟩,rfl⟩ same
    obtain ⟨height,bd⟩ := anchorMem p hp
    change p.2 = scale q.2 at same
    have bound : ‖scale q.2‖ ≤ 1 := by rwa [←same]
    rw [scaleNorm,div_le_one rp] at bound
    rw [height]
    exact smallU q qU (bound.trans rt) (nz qo)
  obtain ⟨G,cG,pin,lo,hi⟩ := (pinned_graph_iff lc' uc' nl).mpr ⟨ord,leftPin,rightPin⟩
  have pin' (v : Plane) (small : ‖v‖ ≤ r) : G (scale v) = 0 :=
    pin _ (by rw [scaleNorm,div_le_one rp]; exact small)
  refine ⟨r,rp,G ∘ scale,cG.comp cs,pin',?_,?_⟩
  · intro p pL pn
    by_cases po : r ≤ ‖p.2‖
    · exact lo (lift p) ⟨p,⟨pL,po⟩,rfl⟩
    · change h p < G (scale p.2)
      rw [pin' _ (le_of_not_ge po)]
      exact smallL p pL ((le_of_not_ge po).trans rs) pn
  · intro p pU pn
    by_cases po : r ≤ ‖p.2‖
    · exact hi (lift p) ⟨p,⟨pU,po⟩,rfl⟩
    · change G (scale p.2) < h p
      rw [pin' _ (le_of_not_ge po)]
      exact smallU p pU ((le_of_not_ge po).trans rt) pn

end
end TrexagonTransfer.MarkedBandBall.DirectPin
