import TrexagonCompat
import Trefoil.PrivateSurgeryGraph
import Trefoil.PrivateExteriorVariation

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle GraphMetric
open scoped Topology NNReal
open private band_solid from Trefoil.PhysicalSwitchSurgery
open private local_apart from Trefoil.PrivateSurgeryGraph
open private elbow_ends from NondevelopableComparisonTangle
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

private noncomputable def hat (b : Bool) (s : Time) : ℝ :=
  if b then max (2*(s:ℝ)-1) 0 else max (1-2*(s:ℝ)) 0

private theorem hat_size (b : Bool) (s : Time) : |hat b s|≤1 := by
  have h := s.property
  cases b <;> simp only [hat,Bool.false_eq_true,if_false,if_true] <;>
    rw [abs_of_nonneg (le_max_right ..)] <;> apply max_le <;> linarith [h.1,h.2]

private theorem hat_lip (b : Bool) : LipschitzWith 2 (hat b) := by
  have f : LipschitzWith 2 (fun s : Time => 2*(s:ℝ)-1) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq,Subtype.dist_eq,NNReal.coe_ofNat]
    rw [show 2*(s:ℝ)-1-(2*(t:ℝ)-1)=2*((s:ℝ)-t) by ring,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  have g : LipschitzWith 2 (fun s : Time => 1-2*(s:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    simp only [Real.dist_eq,Subtype.dist_eq,NNReal.coe_ofNat]
    rw [show 1-2*(s:ℝ)-(1-2*(t:ℝ))=(-2)*((s:ℝ)-t) by ring,abs_mul]
    norm_num
  cases b
  · exact g.max_const 0
  · exact f.max_const 0

private noncomputable def weight (i : Fin P.index.m) (k : P.InsideEdge) (b : Bool) (s : Time) : ℝ :=
  if k.1=i then (if k.2=b then (s:ℝ) else 0) else (if k.2 then hat b s else 0)

private theorem weight_bounds (i : Fin P.index.m) (k : P.InsideEdge) (b : Bool) :
    (∀ s : Time, |P.weight i k b s|≤1) ∧ LipschitzWith 2 (P.weight i k b) := by
  have zero : LipschitzWith 2 (fun _ : Time => (0:ℝ)) := LipschitzWith.const' 0
  have coord : LipschitzWith 2 (fun s : Time => (s:ℝ)) := LipschitzWith.of_dist_le_mul
    (fun s t => by change dist (s:ℝ) t≤(2:ℝ)*dist (s:ℝ) t; linarith [dist_nonneg (x:=(s:ℝ)) (y:=(t:ℝ))])
  unfold weight
  by_cases active : k.1=i
  · by_cases same : k.2=b
    · simpa only [weight,if_pos active,if_pos same] using!
        And.intro (fun s : Time => by simpa only [abs_of_nonneg s.property.1] using! s.property.2 : ∀ s : Time, |(s:ℝ)|≤1) coord
    · simpa only [weight,if_pos active,if_neg same] using!
        And.intro (fun _ : Time => by norm_num : ∀ _ : Time, |(0:ℝ)|≤1) zero
  · cases h : k.2
    · simpa only [weight,if_neg active,h,Bool.false_eq_true,if_false] using!
        And.intro (fun _ : Time => by norm_num : ∀ _ : Time, |(0:ℝ)|≤1) zero
    · simpa only [weight,if_neg active,h,if_true] using! And.intro (hat_size b) (hat_lip b)

noncomputable def faceShift (i j : Fin P.index.m) (b : Bool) (z : Marks) : Space :=
  P.privateFacePoint i j (P.endBit i j b) (endTime b) z-D[j].model.box ((endTime b).val,0)

noncomputable def shiftedArc (i : Fin P.index.m) (z : Marks) (k : P.InsideEdge) (s : Time) : Space :=
  P.localSurgeryArc i k s +
    (P.weight i k false s • P.faceShift i k.1 false z +
     P.weight i k true s • P.faceShift i k.1 true z)

noncomputable def cutGraph (i : Fin P.index.m) (z : Marks) :=
  Sum.elim (P.cutExterior i z) (P.shiftedArc i z)

private theorem shiftedArc_variation (i : Fin P.index.m) {ε : ℝ≥0} (ep : 0<ε) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ k : P.InsideEdge,
      (∀ s, ‖P.shiftedArc i z k s-P.localSurgeryArc i k s‖≤(ε:ℝ)) ∧
      (∀ s t : Time, dist (P.shiftedArc i z k s-P.localSurgeryArc i k s)
        (P.shiftedArc i z k t-P.localSurgeryArc i k t) ≤ (ε:ℝ)*|(s:ℝ)-t|) := by
  have near (j : Fin P.index.m) (b : Bool) :
      ∀ᶠ z in 𝓝 (P.wallMarks i), ‖P.faceShift i j b z‖<(ε:ℝ)/4 := by
    have c : Continuous (fun z => ‖P.faceShift i j b z‖) :=
      ((P.privateFacePoint_continuous i j (P.endBit i j b) (endTime b)).sub continuous_const).norm
    apply (c.tendsto (P.wallMarks i)).eventually_lt_const
    rw [faceShift,P.privateFacePoint_wall,sub_self,norm_zero]
    exact div_pos (show (0:ℝ)<ε from ep) (by norm_num)
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (near j))] with z hz
  intro k
  let w := P.weight i k
  let v (b : Bool) := P.faceShift i k.1 b z
  have val (s : Time) : P.shiftedArc i z k s-P.localSurgeryArc i k s =
      w false s • v false + w true s • v true := add_sub_cancel_left ..
  have sz (b) (s : Time) : ‖w b s • v b‖≤(ε:ℝ)/4 := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right ((P.weight_bounds i k b).1 s) (norm_nonneg _)).trans
      (by simpa [v] using! (hz k.1 b).le)
  constructor
  · intro s
    rw [val]
    have h : (ε:ℝ)/4+(ε:ℝ)/4≤(ε:ℝ) := by
      rw [show (ε:ℝ)/4+(ε:ℝ)/4=(ε:ℝ)/2 by ring]
      exact half_le_self ε.property
    exact (norm_add_le _ _).trans ((add_le_add (sz false s) (sz true s)).trans h)
  · intro s t
    rw [val,val,dist_eq_norm,show w false s • v false + w true s • v true -
      (w false t • v false + w true t • v true) =
        (w false s-w false t) • v false + (w true s-w true t) • v true by module]
    have part (b) : ‖(w b s-w b t) • v b‖≤(2*|(s:ℝ)-t|)*((ε:ℝ)/4) := by
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul _ (hz k.1 b).le (norm_nonneg _) (by positivity)
      exact (P.weight_bounds i k b).2.dist_le_mul s t
    exact (norm_add_le _ _).trans ((add_le_add (part false) (part true)).trans_eq (by ring))

private theorem band_corner (i j : Fin P.index.m) (b r : Bool) :
    P.boxes.switchBand (P.index.returned j) (P.color i) (endTime b,endTime r) =
      D[j].model.box ((endTime b).val,if r then 0 else D[j].model.first (endTime b)) := by
  cases b <;> cases r <;> norm_num [SimultaneousBoxes.switchBand,endTime,elbow]

private theorem at_corner (i : Fin P.index.m) (z : Marks) (k : P.InsideEdge) (s : Time) (b r : Bool)
    (eq : P.localParam i k s=(endTime b,endTime r)) :
    P.shiftedArc i z k s = if r then P.privateFacePoint i k.1 (P.endBit i k.1 b) (endTime b) z
      else D[k.1].model.box ((endTime b).val,D[k.1].model.first (endTime b)) := by
  have base : P.localSurgeryArc i k s =
      D[k.1].model.box ((endTime b).val,if r then 0 else D[k.1].model.first (endTime b)) := by
    unfold localSurgeryArc; rw [eq,P.band_corner]
  have w (c : Bool) : P.weight i k c s = (if r=true ∧ c=b then 1 else 0) := by
    rcases k with ⟨j,h⟩
    by_cases same : j=i
    · change (if j=i then _ else _)=(endTime b,endTime r) at eq
      rw [if_pos same] at eq
      have side : h=b := by
        have e := congrArg Prod.fst eq
        cases h <;> cases b <;> simp_all [endTime]
      subst h
      have val : s=endTime r := congrArg Prod.snd eq
      subst s
      cases b <;> cases r <;> cases c <;> simp [weight,same,endTime]
    · change (if j=i then _ else _)=(endTime b,endTime r) at eq
      rw [if_neg same] at eq
      have side : h=r := by
        have e := congrArg Prod.snd eq
        cases h <;> cases r <;> simp_all [endTime]
      subst h
      have val : s=endTime b := congrArg Prod.fst eq
      subst s
      cases b <;> cases r <;> cases c <;> norm_num [weight,same,endTime,hat]
  unfold shiftedArc
  rw [base,w,w]
  cases r <;> cases b <;> simp [faceShift]

private theorem mixed (i : Fin P.index.m) (ab : a<t) (z : Marks)
    (k : P.OutsideEdge) (h : P.InsideEdge) (s u : Time)
    (eq : P.boxes.baseExterior P.index k s=P.localSurgeryArc i h u) :
    P.cutExterior i z k s=P.shiftedArc i z h u := by
  have box : P.boxes.baseExterior P.index k s∈F.solidBox D[h.1] :=
    eq ▸ (band_solid P.boxes _ _ _)
  obtain ⟨b,vertex⟩ := P.cutExterior_boundary i ab z k s h.1 box
  have transfer (r : Bool) (base : P.boxes.baseExterior P.index k s=
      D[h.1].model.box ((endTime b).val,if r then 0 else D[h.1].model.first (endTime b))) :
      P.shiftedArc i z h u = if r then P.privateFacePoint i h.1 (P.endBit i h.1 b) (endTime b) z
        else D[h.1].model.box ((endTime b).val,D[h.1].model.first (endTime b)) := by
    apply P.at_corner
    apply (P.boxes.switchBand_embedding (P.index.returned h.1) (P.color i)).injective
    exact (eq.symm.trans base).trans (P.band_corner i h.1 b r).symm
  have face : (if b then (1:Time) else 0)=endTime b := by cases b <;> rfl
  dsimp only at vertex
  rw [face] at vertex
  rcases vertex with ⟨base,dest⟩|⟨base,dest⟩
  · exact dest.trans (transfer false base).symm
  · exact dest.trans (transfer true base).symm

private theorem cutGraph_coincidences (i : Fin P.index.m) (ab : a<t) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∀ k l (s u : Time),
      P.surgeryGraph i k s=P.surgeryGraph i l u → P.cutGraph i z k s=P.cutGraph i z l u := by
  filter_upwards [P.cutExterior_coincidences i ab] with z outside
  intro k l s u eq
  cases k with
  | inl k =>
    cases l with
    | inl l => exact outside k l s u eq
    | inr l => exact P.mixed i ab z k l s u eq
  | inr k =>
    cases l with
    | inl l => exact (P.mixed i ab z l k u s eq.symm).symm
    | inr l =>
      change P.localSurgeryArc i k s=P.localSurgeryArc i l u at eq
      have same : k=l := by
        by_contra diff
        exact disjoint_left.mp (local_apart P i diff) (mem_range_self s) (eq.symm ▸ mem_range_self u)
      subst l
      have pp := (P.boxes.switchBand_embedding (P.index.returned k.1) (P.color i)).injective eq
      change P.localParam i k s=P.localParam i k u at pp
      have time : s=u := by
        unfold localParam at pp
        split at pp
        · exact congrArg Prod.snd pp
        · exact congrArg Prod.fst pp
      rw [time]

theorem capped_surgery_transport (i : Fin P.index.m) (ab : a<t) {η : ℝ} (pos : 0<η) :
    ∀ᶠ z in 𝓝 (P.wallMarks i), ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun p : Time×Space => H p.1 p.2) ∧
      Continuous (fun p : Time×Space => (H p.1).symm p.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ τ x, dist (H τ x) x<η) ∧
      (∀ k s, H 1 (P.surgeryGraph i k s)=P.cutGraph i z k s) ∧
      H 1 '' (P.surgery i (fun _ => P.color i))=⋃ k, range (P.cutGraph i z k) := by
  let f := P.surgeryGraph i
  obtain ⟨ε,ep,δ,dp,extend⟩ := Handcuff.bounded_graph_displacement_motion
    (fun p : (P.OutsideEdge ⊕ P.InsideEdge) × Time => f p.1 p.2) pos
  obtain ⟨v,vp,bound⟩ := graph_displacement_bound _ (P.surgeryGraph_edgeMetric i ab) ep
  let c : ℝ≥0 := ⟨min δ v,(lt_min dp vp).le⟩
  have cp : 0<c := lt_min dp vp
  filter_upwards [P.cutExterior_variation i cp,P.shiftedArc_variation i cp,P.cutGraph_coincidences i ab]
    with z ex loc glue
  let g := P.cutGraph i z
  have sz (k) (s : Time) : ‖g k s-f k s‖≤(c:ℝ) := by
    cases k with | inl k => exact (ex k).1 s | inr k => exact (loc k).1 s
  have along (k) (s t : Time) : dist (g k s-f k s) (g k t-f k t)≤(c:ℝ)*|(s:ℝ)-t| := by
    cases k with | inl k => exact (ex k).2.dist_le_mul s t | inr k => exact (loc k).2 s t
  have allPairs := bound g (fun k s => (sz k s).trans (min_le_right ..)) (fun k s t =>
    (along k s t).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (abs_nonneg _))) glue
  obtain ⟨H,hc,hi,h0,small,mapH⟩ := extend (fun p => g p.1 p.2)
    (fun p q => allPairs p.1 q.1 p.2 q.2) (fun p => (sz p.1 p.2).trans (min_le_left ..))
  refine ⟨H,hc,hi,h0,small,fun k s => mapH (k,s),?_⟩
  rw [←P.surgeryGraph_trace i ab,image_iUnion]
  apply iUnion_congr
  intro k
  rw [←range_comp]
  exact congrArg range (funext (fun s => mapH (k,s)))

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
