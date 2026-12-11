import TrexagonCompat
import LoopPersistence
import TransferProgress
import Trefoil.SingleSiteCornerSplit

namespace Trefoil.OneHole.Extraction
open Set Filter Metric
open scoped Topology
open private compact_closed_arc from LoopPersistence

theorem dilation_motion (F : Space ≃ₜ Space) {M : ℝ}
    (bound : ∀ x, ‖F x-x‖ ≤ M) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧ H 1=F ∧
      ∀ t x, H t x = x+t.val • (F (t.val⁻¹ • x)-t.val⁻¹ • x) := by
  let move (G : Space ≃ₜ Space) (r : ℝ) (x : Space) := x+r • (G (r⁻¹ • x) - r⁻¹ • x)
  have away (G : Space ≃ₜ Space) {r : ℝ} (nz : r≠0) (x : Space) :
      move G r x = r • G (r⁻¹ • x) := by simp [move,smul_sub,smul_smul,nz]
  have undo (G : Space ≃ₜ Space) (r : ℝ) (x : Space) : move G.symm r (move G r x) = x := by
    by_cases zero : r=0
    · simp [move,zero]
    · rw [away _ zero,away _ zero]; simp [smul_smul,zero]
  have cont (G : Space ≃ₜ Space) (bnd : ∀ x, ‖G x-x‖ ≤ M) :
      Continuous (fun z : Time × Space => move G z.1.val z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases zp : p.1.val = 0
    · let d (z : Time × Space) := z.1.val • (G (z.1.val⁻¹ • z.2) - z.1.val⁻¹ • z.2)
      have est (z : Time × Space) : ‖d z‖ ≤ z.1.val*M := by
        rw [show ‖d z‖ = z.1.val * ‖G (z.1.val⁻¹ • z.2) - z.1.val⁻¹ • z.2‖ by
          simp [d,norm_smul,Real.norm_of_nonneg z.1.property.1]]
        exact mul_le_mul_of_nonneg_left (bnd _) z.1.property.1
      have ht : Tendsto (fun z : Time × Space => z.1.val*M) (𝓝 p) (𝓝 0) := by
        simpa only [Function.comp_apply,Pi.mul_apply,zp,zero_mul] using! ((continuous_subtype_val.comp continuous_fst).mul (continuous_const (y := M))).tendsto p
      have lim : Tendsto d (𝓝 p) (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) est ht)
      unfold ContinuousAt
      simpa only [move,zp,zero_smul,add_zero,d] using! (continuous_snd.tendsto p).add lim
    · dsimp [move]
      fun_prop (disch := assumption)
  have fwd := cont F bound
  have inv := cont F.symm (fun x => by simpa [norm_sub_rev] using! bound (F.symm x))
  let H (t : Time) : Space ≃ₜ Space := {
    toFun := move F t, invFun := move F.symm t, left_inv := undo F t, right_inv := undo F.symm t
    continuous_toFun := by
      have ht : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
      have hc := fwd.comp ht
      exact hc
    continuous_invFun := by
      have ht : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
      have hc := inv.comp ht
      exact hc }
  exact ⟨H,fwd,inv,fun x => by simp [H,move],Homeomorph.ext (fun x => by simp [H,move]),fun _ _ => rfl⟩

private theorem motion_of_bounded_displacement (F : Space ≃ₜ Space) {M : ℝ}
    (bound : ∀ x, ‖F x-x‖ ≤ M) :
    ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧ H 1=F := by
  obtain ⟨H,cf,ci,h0,h1,_⟩ := dilation_motion F bound
  exact ⟨H,cf,ci,h0,h1⟩

noncomputable def MapsClosureChord (F : Space ≃ₜ Space) (K : AnalyticKnot) (a b a' b' : ℝ) : Prop :=
  ∀ u ∈ Icc (0:ℝ) 1, F (edge (K.curve a) (K.curve b) u)=edge (K.curve a') (K.curve b') u

theorem nearby_private_loop_motion_protecting_marks {K : AnalyticKnot} (np : ¬LiesInPlane K) {a l r b : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (sc : simpleClosure K a l) (tc : simpleClosure K r b) (apart : Disjoint (closedArc K a l) (closedArc K r b))
    {M : Set Space} (closedM : IsClosed M)
    (firstClear : Disjoint (edge (K.curve a) (K.curve l) '' Icc 0 1) M)
    (lastClear : Disjoint (edge (K.curve r) (K.curve b) '' Icc 0 1) M) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 → simpleClosure K p.2.1 p.2.2 →
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' closedArc K a l = closedArc K p.1.1 p.1.2 ∧ H 1 '' closedArc K r b = closedArc K p.2.1 p.2.2
        ∧ MapsClosureChord (H 1) K a l p.1.1 p.1.2 ∧ MapsClosureChord (H 1) K r b p.2.1 p.2.2 ∧
        ∀ x ∈ M, H 1 x=x := by
  let A := closedArc K a l
  let B := closedArc K r b
  have ac := compact_closed_arc K a l
  have bc := compact_closed_arc K r b
  obtain ⟨ρ,pos,inBall⟩ := (ac.union bc).isBounded.subset_ball_lt 0 (0 : Space)
  obtain ⟨U,V,ou,ov,su,sv,dis⟩ := normal_separation ac.isClosed bc.isClosed apart
  let P := U ∩ ball 0 ρ
  let Q := V ∩ ball 0 ρ
  have ap : A ⊆ P := fun _ hx => ⟨su hx,inBall (Or.inl hx)⟩
  have bq : B ⊆ Q := fun _ hx => ⟨sv hx,inBall (Or.inr hx)⟩
  have pq : Disjoint P Q := dis.mono inter_subset_left inter_subset_left
  have part (m n : ℝ) : edge (K.curve m) (K.curve n) '' Icc 0 1 ⊆ closedArc K m n := by
    rintro _ ⟨u,hu,rfl⟩
    exact Or.inr ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩
  have first := closed_arc_persistence_protecting_marks K np al (by linarith) sc
    ((ou.inter isOpen_ball).isClosed_compl.union closedM)
    (Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr (fun _ hx out => out (ap (part _ _ hx))),firstClear⟩)
  have second := closed_arc_persistence_protecting_marks K np rb (by linarith) tc
    ((ov.inter isOpen_ball).isClosed_compl.union closedM)
    (Set.disjoint_union_right.mpr ⟨Set.disjoint_left.mpr (fun _ hx out => out (bq (part _ _ hx))),lastClear⟩)
  filter_upwards [(continuous_fst.continuousAt (x:=((a,l),(r,b)))) first,
    (continuous_snd.continuousAt (x:=((a,l),(r,b)))) second] with p left right
  intro ls rs
  obtain ⟨F,fixFUnion,imF,chordF⟩ := left ls
  obtain ⟨G,fixGUnion,imG,chordG⟩ := right rs
  have fixF (x) (out : x∉P) := fixFUnion x (.inl out)
  have fixG (x) (out : x∉Q) := fixGUnion x (.inl out)
  let J := F.trans G
  have fixed (x : Space) (outside : x ∉ ball 0 ρ) : J x=x := by
    change G (F x)=x
    rw [fixF x (fun h => outside h.2),fixG x (fun h => outside h.2)]
  have inside {x} (hx : x ∈ ball 0 ρ) : J x ∈ ball 0 ρ := by
    by_contra out
    have eq : J x=x := J.injective (fixed (J x) out)
    exact out (eq.symm ▸ hx)
  have bnd (x : Space) : ‖J x-x‖ ≤ 2*ρ := by
    by_cases hx : x ∈ ball 0 ρ
    · have h₁ : ‖J x‖<ρ := mem_ball_zero_iff.mp (inside hx)
      have h₂ := mem_ball_zero_iff.mp hx
      linarith [norm_sub_le (J x) x]
    · simp [fixed x hx,pos.le]
  obtain ⟨H,cf,ci,z,fin⟩ := motion_of_bounded_displacement J bnd
  have keep {x} (hx : x∈A) : F x ∈ P := by
    by_contra out
    have eq : F x=x := F.injective (fixF (F x) out)
    exact out (eq.symm ▸ ap hx)
  refine ⟨H,cf,ci,z,?_,?_,?_,?_,?_⟩
  · rw [fin]
    change (G ∘ F) '' A = _
    rw [show (G ∘ F) '' A=F '' A from image_congr (fun x hx => fixG _ (Set.disjoint_left.mp pq (keep hx))),imF]
  · rw [fin]
    change (G ∘ F) '' B = _
    rw [show (G ∘ F) '' B = G '' B from image_congr (fun x hx =>
      congrArg G (fixF x (Set.disjoint_left.mp pq.symm (bq hx)))),imG]

  · intro u hu
    rw [fin]
    change G (F _) = _
    have mem : edge (K.curve a) (K.curve l) u ∈ A := Or.inr
      ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩
    rw [fixG _ (Set.disjoint_left.mp pq (keep mem)),chordF u hu]
  · intro u hu
    rw [fin]
    change G (F _) = _
    have mem : edge (K.curve r) (K.curve b) u ∈ B := Or.inr
      ⟨1-u,⟨by linarith [hu.2],by linarith [hu.1]⟩,EndpointBall.revEdge _ _ _⟩
    rw [fixF _ (Set.disjoint_left.mp pq.symm (bq mem)),chordG u hu]

  · intro x hx
    rw [fin]; change G (F x)=x
    rw [fixFUnion x (.inr hx),fixGUnion x (.inr hx)]

theorem nearby_labelled_private_loop_motion_marked {K : AnalyticKnot} (np : ¬LiesInPlane K) {a l r b : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (sc : simpleClosure K a l) (tc : simpleClosure K r b) (apart : Disjoint (closedArc K a l) (closedArc K r b)) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 → simpleClosure K p.2.1 p.2.2 →
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' closedArc K a l = closedArc K p.1.1 p.1.2 ∧ H 1 '' closedArc K r b = closedArc K p.2.1 p.2.2
        ∧ MapsClosureChord (H 1) K a l p.1.1 p.1.2 ∧ MapsClosureChord (H 1) K r b p.2.1 p.2.2 := by
  filter_upwards [nearby_private_loop_motion_protecting_marks np al lr rb short sc tc apart
    isClosed_empty (disjoint_empty _) (disjoint_empty _)] with p near
  intro ls rs
  obtain ⟨H,cf,ci,z,left,right,ch₁,ch₂,_⟩ := near ls rs
  exact ⟨H,cf,ci,z,left,right,ch₁,ch₂⟩

theorem nearby_labelled_private_loop_motion {K : AnalyticKnot} (np : ¬LiesInPlane K) {a l r b : ℝ}
    (al : a<l) (lr : l<r) (rb : r<b) (short : b<a+1)
    (sc : simpleClosure K a l) (tc : simpleClosure K r b) (apart : Disjoint (closedArc K a l) (closedArc K r b)) :
    ∀ᶠ p : Marks in 𝓝 ((a,l),(r,b)), simpleClosure K p.1.1 p.1.2 → simpleClosure K p.2.1 p.2.2 →
      ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
        Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
        H 1 '' closedArc K a l = closedArc K p.1.1 p.1.2 ∧ H 1 '' closedArc K r b = closedArc K p.2.1 p.2.2 := by
  filter_upwards [nearby_labelled_private_loop_motion_marked np al lr rb short sc tc apart] with p h
  intro ls rs
  obtain ⟨H,cf,ci,z,e,l,_,_⟩ := h ls rs
  exact ⟨H,cf,ci,z,e,l⟩

theorem single_transverse_good_cut_motion (K : AnalyticKnot) (knotted : ¬IsUnknot (range K.curve))
    (noHex : ¬ HasTrefoilHexagon K) {a t i : ℝ} (span : t < a+1) (site : i ∈ physicalSites K a t)
    (single : ∀ j ∈ physicalSites K a t, j = i) (exposed : Exposed K a)
    (active : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve i])
    (moving : LinearIndependent ℝ ![K.curve t-K.curve a,deriv K.curve t]) :
    ∃ ε > 0, ∀ (E : Event K), LocalizedLoss K a t i ε E →
      let l := (E.D.cut i).1
      let r := (E.D.cut i).2
      ∃ᶠ p : Marks in 𝓝 ((E.a,l),(r,E.b)), ∃ G : GoodCut K, PrivateCut K p.1.1 p.1.2 p.2.1 p.2.2 G ∧
        ∃ H : Time → Space ≃ₜ Space, Continuous (fun z : Time × Space => H z.1 z.2) ∧
          Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧ (∀ x, H 0 x=x) ∧
          H 1 '' closedArc K E.a l = closedArc K p.1.1 p.1.2 ∧ H 1 '' closedArc K r E.b = closedArc K p.2.1 p.2.2 := by
  obtain ⟨ε,ep,restore⟩ := single_transverse_corner_loops_split K noHex span site single exposed active moving
  refine ⟨ε,ep,?_⟩
  intro E loc
  obtain ⟨sc,tc,apart,_,v,hv,w,hw,hit,_⟩ := restore E loc
  obtain ⟨al,li,ir,rL⟩ := E.D.order i loc.active.1
  obtain ⟨_,Lp,pb,bq,qR,Ra⟩ := E.times
  have lr := li.trans ir
  have rb := rL.trans (Lp.trans pb)
  have short := (bq.trans qR).trans Ra
  have np := nonplanar_of_knotted K knotted
  have choices := private_cuts_accumulate np al lr rb short hv hw hit (E.D.transverse i loc.active.1 E.b loc.active.2)
  exact (choices.and_eventually (nearby_labelled_private_loop_motion np al lr rb short sc tc apart)).mono
    (fun _ ⟨⟨G,cut⟩,motion⟩ => ⟨G,cut,motion cut.firstSimple cut.secondSimple⟩)

end Trefoil.OneHole.Extraction
