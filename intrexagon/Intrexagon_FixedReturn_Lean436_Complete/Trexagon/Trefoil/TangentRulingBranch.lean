import TrexagonCompat
import Trefoil.TangentRulingJets
import PhysicalWallTransition

namespace Trefoil
open Set Metric Filter TopologicalSpace
open scoped Topology
noncomputable section

private theorem tangent_coordinates (K : AnalyticKnot) {a b k : ℝ} (nk : k≠0)
    (hit : K.curve a=K.curve b+k • deriv K.curve b) (frame : TangentJetFrame K b) :
    ∃ g : ℝ → Space, AnalyticAt ℝ g a ∧
      (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (a,b,k),
        K.curve p.1 = K.curve p.2.1+p.2.2 • deriv K.curve p.2.1 →
        g p.1 = !₂[p.2.1,p.2.2,0]) := by
  let V := deriv K.curve
  let W := deriv V
  let J := deriv W b
  let P : Space := !₂[b,k,0]
  let X (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i
  let surf (u : Space) := K.curve (u 0)+u 1 • V (u 0)+u 2 • J
  have ds : AnalyticAt ℝ surf P := (((K.analytic (X 0 P) trivial).comp ((X 0).analyticAt P)).add
    (((X 1).analyticAt P).fun_smul ((K.analytic (X 0 P) trivial).deriv.comp ((X 0).analyticAt P)))).add
      (((X 2).analyticAt P).fun_smul analyticAt_const)
  let L := (X 0).smulRight (V b) + (k • (X 0).smulRight (W b) + (X 1).smulRight (V b)) +
    (X 2).smulRight J
  have h₀ : HasFDerivAt (fun u : Space => K.curve (u 0)) ((X 0).smulRight (V b)) P :=
    ((K.analytic (X 0 P) trivial).differentiableAt.hasDerivAt.hasFDerivAt.comp P (X 0).hasFDerivAt)
  have h₁ : HasFDerivAt (fun u : Space => V (u 0)) ((X 0).smulRight (W b)) P :=
    ((K.analytic (X 0 P) trivial).deriv.differentiableAt.hasDerivAt.hasFDerivAt.comp P (X 0).hasFDerivAt)
  have derivS : HasFDerivAt surf L P := (h₀.add ((X 1).hasFDerivAt.smul h₁)).add
    (((X 2).smulRight J).hasFDerivAt)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y eq
    change y 0 • V b+(k • (y 0 • W b)+y 1 • V b)+y 2 • J=0 at eq
    have vals := congrArg frame.frame eq
    simp only [map_add,map_smul,map_zero,show frame.frame (V b)=_ from frame.tangent,
      show frame.frame (W b)=_ from frame.acceleration,show frame.frame J=_ from frame.jerk] at vals
    have c (i : Fin 3) := congrFun vals i
    have g : y 0=0 := (mul_eq_zero.mp (by simpa using! c 1 : k*y 0=0)).resolve_left nk
    ext i
    fin_cases i
    · exact g
    · simpa [g] using! c 0
    · simpa using! c 2
  let iso := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj))
  have strict : HasStrictFDerivAt surf iso.toContinuousLinearMap P :=
    (ds.contDiffAt (n:=1)).hasStrictFDerivAt' derivS (by norm_num)
  let e := strict.toOpenPartialHomeomorph surf
  have inside : P ∈ e.source := strict.mem_toOpenPartialHomeomorph_source
  have onAxis (u c : ℝ) : surf !₂[u,c,0]=K.curve u+c • V u := by simp [surf]
  have base : surf P=K.curve a := (onAxis b k).trans hit.symm
  have inv : AnalyticAt ℝ e.symm (K.curve a) := by
    rw [←base]; exact e.analyticAt_symm' (i := iso) inside ds strict.hasFDerivAt.fderiv
  let point (p : ℝ × ℝ × ℝ) : Space := !₂[p.2.1,p.2.2,0]
  have cp : Continuous point := by
    apply (PiLp.continuous_toLp 2 (β := fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro j; fin_cases j <;> simp <;> fun_prop
  refine ⟨e.symm ∘ K.curve,inv.comp (K.analytic a trivial),?_⟩
  filter_upwards [cp.continuousAt (x := (a,b,k)) (e.open_source.mem_nhds inside)] with p hp
  intro eq
  change e.symm (K.curve p.1)=point p
  rw [eq,←onAxis]
  exact e.left_inv hp

private noncomputable def tangentHit (K : AnalyticKnot) (p : ℝ × ℝ × ℝ) :=
  K.curve p.1=K.curve p.2.1+p.2.2 • deriv K.curve p.2.1

private structure TangentChart (K : AnalyticKnot) where
  I : Set ℝ
  op : IsOpen I
  conn : IsPreconnected I
  g : ℝ → Space
  an : AnalyticOnNhd ℝ g I
  tube : Set (ℝ × ℝ × ℝ)
  openTube : IsOpen tube
  project : ∀ p ∈ tube, p.1 ∈ I
  unique : ∀ p ∈ tube, tangentHit K p → g p.1 = !₂[p.2.1,p.2.2,0]

private theorem tangent_chart_at (K : AnalyticKnot) {a b k : ℝ} (nk : k≠0)
    (hit : tangentHit K (a,b,k)) (frame : TangentJetFrame K b) :
    ∃ c : TangentChart K, (a,b,k) ∈ c.tube := by
  obtain ⟨g,an,unique⟩ := tangent_coordinates K nk hit frame
  obtain ⟨r,rp,valid⟩ := Metric.mem_nhds_iff.mp an.eventually_analyticAt
  obtain ⟨U,sub,op,mem⟩ := _root_.mem_nhds_iff.mp unique
  exact ⟨⟨ball a r,isOpen_ball,(convex_ball ..).isPreconnected,g,fun _ h => valid h,
    U ∩ Prod.fst ⁻¹' ball a r,op.inter (isOpen_ball.preimage continuous_fst),fun _ h => h.2,
    fun _ h => sub h.1⟩,mem,(show (a,b,k).1 ∈ ball a r from mem_ball_self rp)⟩

private noncomputable def TangentChart.residual {K : AnalyticKnot} (c : TangentChart K) (s : ℝ) :=
  K.curve s-(K.curve (c.g s 0)+c.g s 1 • deriv K.curve (c.g s 0))

private theorem TangentChart.analyticResidual {K : AnalyticKnot} (c : TangentChart K) :
    AnalyticOnNhd ℝ c.residual c.I := by
  intro s hs
  have co (i : Fin 3) := ((EuclideanSpace.proj (𝕜 := ℝ) i).analyticAt (c.g s)).comp (c.an s hs)
  exact (K.analytic s trivial).sub (((K.analytic _ trivial).comp (co 0)).add
    ((co 1).fun_smul ((K.analytic _ trivial).deriv.comp (co 0))))

theorem generic_tangent_ruling_branches (K : AnalyticKnot) (np : ¬LiesInPlane K) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∈ Ico (0:ℝ) 1, a ∉ bad →
      ∀ b ∈ Icc a (a+1), ∀ k : ℝ, k≠0 → K.curve a=K.curve b+k • deriv K.curve b →
      Nonempty (TangentJetFrame K b) ∧
      ∃ u c : ℝ → ℝ, AnalyticAt ℝ u a ∧ AnalyticAt ℝ c a ∧ u a=b ∧ c a=k ∧
        (∀ᶠ s in 𝓝 a, K.curve s=K.curve (u s)+c s • deriv K.curve (u s)) ∧
        (∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (a,b,k), K.curve p.1=K.curve p.2.1+p.2.2 • deriv K.curve p.2.1 →
          u p.1=p.2.1 ∧ c p.1=p.2.2) := by
  classical
  obtain ⟨flat,fin,ordinary⟩ := generic_tangent_torsion K np
  obtain ⟨charts,count,cover⟩ := isOpen_iUnion_countable (fun c : TangentChart K => c.tube) (fun c => c.openTube)
  let skip (c : TangentChart K) := {s ∈ c.I | c.residual s=0 ∧ ¬∀ᶠ x in 𝓝 s, c.residual x=0}
  have small (c : TangentChart K) : (skip c).Countable := by
    by_cases all : ∀ s ∈ c.I, c.residual s=0
    · have empty : skip c=∅ := Set.eq_empty_iff_forall_notMem.mpr
        (fun _ hs => hs.2.2 (Filter.mem_of_superset (c.op.mem_nhds hs.1) all))
      rw [empty]; exact countable_empty
    push_neg at all
    exact (countable_analytic_zeros c.analyticResidual c.conn all).mono (fun s (h : s ∈ skip c) => And.intro h.1 h.2.1)
  refine ⟨flat ∪ ⋃ q ∈ charts, skip q,fin.countable.union (count.biUnion (fun q _ => small q)),?_⟩
  intro a ha avoid b hb k nk hit
  have tangent : endpointTangent K a b := ⟨-k,by rw [hit,neg_smul]; abel⟩
  obtain ⟨fr⟩ := tangent_jet_frame K b (ordinary a ha (fun h => avoid (.inl h)) b hb tangent)
  obtain ⟨c,hc⟩ := tangent_chart_at K nk hit fr
  obtain ⟨d,hd,member⟩ := mem_iUnion₂.mp (cover.symm ▸ (mem_iUnion.mpr ⟨c,hc⟩ : (a,b,k) ∈ ⋃ c : TangentChart K, c.tube))
  have ia := d.project _ member
  have eu := d.unique _ member hit
  have residual : d.residual a=0 := by unfold TangentChart.residual; rw [eu]; exact sub_eq_zero.mpr hit
  have persists : ∀ᶠ x in 𝓝 a, d.residual x=0 := by
    apply Classical.byContradiction
    intro h
    exact avoid (.inr (mem_iUnion₂.mpr ⟨d,hd,ia,residual,h⟩))
  refine ⟨⟨fr⟩,fun s => d.g s 0,fun s => d.g s 1,
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).analyticAt _).comp (d.an _ ia),
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).analyticAt _).comp (d.an _ ia),
    congrArg (fun v : Space => v 0) eu,congrArg (fun v : Space => v 1) eu,
    persists.mono (fun _ e => sub_eq_zero.mp e),?_⟩
  filter_upwards [d.openTube.mem_nhds member] with p hp
  intro h
  exact ⟨congrArg (fun v : Space => v 0) (d.unique _ hp h),congrArg (fun v : Space => v 1) (d.unique _ hp h)⟩

theorem tangent_branch_speed (K : AnalyticKnot) {a b k : ℝ} (ex : Exposed K a)
    (distinct : K.curve b ≠ K.curve a) (F : TangentJetFrame K b) {u c : ℝ → ℝ}
    (au : AnalyticAt ℝ u a) (ac : AnalyticAt ℝ c a) (ub : u a=b) (ck : c a=k)
    (inc : ∀ᶠ s in 𝓝 a, K.curve s=K.curve (u s)+c s • deriv K.curve (u s)) :
    deriv u a≠0 ∧ F.frame (deriv K.curve a) 1=k*deriv u a ∧ F.frame (deriv K.curve a) 2=0 := by
  have dv := ((K.analytic (u a) trivial).differentiableAt.hasDerivAt.scomp a au.differentiableAt.hasDerivAt)
  have dw := ((K.analytic (u a) trivial).deriv.differentiableAt.hasDerivAt.scomp a au.differentiableAt.hasDerivAt)
  have rhs := dv.add (ac.differentiableAt.hasDerivAt.smul dw)
  have eq := (K.analytic a trivial).differentiableAt.hasDerivAt.unique (rhs.congr_of_eventuallyEq inc)
  change deriv K.curve a=deriv u a • deriv K.curve (u a) +
    (c a • (deriv u a • deriv (deriv K.curve) (u a)) + deriv c a • deriv K.curve (u a)) at eq
  rw [ub,ck] at eq
  have val := congrArg F.frame eq
  simp only [map_add,map_smul,F.tangent,F.acceleration] at val
  refine ⟨?_,by simpa using! congrFun val 1,by simpa using! congrFun val 2⟩
  intro z
  simp only [z,zero_smul,smul_zero,zero_add] at eq
  have nc : deriv c a≠0 := by intro h; rw [h,zero_smul] at eq; exact K.regular a eq
  have hit := inc.self_of_nhds
  rw [ub,ck] at hit
  apply PhysicalWall.exposed_no_tangent_secant ex distinct (-k/deriv c a)
  rw [eq,smul_smul,div_mul_cancel₀ _ nc,neg_smul,hit]; abel

namespace OneHole.Extraction

theorem selected_loss_with_tangent_rulings (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve)) :
    ∃ a ∈ Ico (0:ℝ) 1, Exposed K a ∧ RegularRulingSpeeds K a ∧
      (∀ s ∈ Ioo a (a+1), Nonempty (Slide.SourceFan K a s)) ∧
      ∃ t ∈ Ioo a (a+1), contact K a t ∧ ∃ i ∈ physicalSites K a t,
        LossAtAllScales K a t i ∧ (supportingLineHits K a t a (a+1)).Finite ∧ TracksTransverseHits K a t ∧
        ∀ b ∈ Icc a (a+1), ∀ k : ℝ, k≠0 → K.curve a=K.curve b+k • deriv K.curve b →
          ∃ (F : TangentJetFrame K b) (u c : ℝ → ℝ), AnalyticAt ℝ u a ∧ AnalyticAt ℝ c a ∧
            u a=b ∧ c a=k ∧ (∀ᶠ s in 𝓝 a, K.curve s=K.curve (u s)+c s • deriv K.curve (u s)) ∧
            deriv u a ≠ 0 ∧ F.frame (deriv K.curve a) 1=k*deriv u a ∧ F.frame (deriv K.curve a) 2=0 := by
  obtain ⟨bad,count,track⟩ := generic_tangent_ruling_branches K (nonplanar_of_knotted K knotted)
  obtain ⟨a,ha,avoid,ex,reg,fans,t,ht,ct,i,hi,loss,fin,branches⟩ :=
    selected_loss_with_regular_ruling_speeds K knotted bad count
  refine ⟨a,ha,ex,reg,fans,t,ht,ct,i,hi,loss,fin,branches,?_⟩
  intro b hb k nk hit
  obtain ⟨⟨F⟩,u,c,au,ac,ub,ck,inc,_⟩ := track a ha avoid b hb k nk hit
  have ne : K.curve b ≠ K.curve a := by
    intro eq
    have z : k • deriv K.curve b = 0 := by rw [eq] at hit; exact add_eq_left.mp hit.symm
    exact (smul_ne_zero nk (K.regular b)) z
  exact ⟨F,u,c,au,ac,ub,ck,inc,tangent_branch_speed K ex ne F au ac ub ck inc⟩

end OneHole.Extraction
end
end Trefoil
