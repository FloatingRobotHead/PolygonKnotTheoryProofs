import TrexagonCompat
import Trefoil.AttachedArcMetric
import Trefoil.PrivateExteriorEdges
import MarkedChordSlide

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric Topology OneHole OneHole.Extraction CylinderGluing Tangle GraphMetric
open scoped Topology NNReal
open private band_solid band_face_of_outside band_source band_return smoothing_formula face_independent
  from Trefoil.PhysicalSwitchSurgery
open private station_edge from Trefoil.PrivateChordSections
open private screen_edge from Trefoil.PrivateActiveCaps
open private dist_edge_eq from MarkedChordSlide
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

noncomputable def endTime : Bool → Time | false => 0 | true => 1

abbrev InsideEdge := Fin P.index.m × Bool

noncomputable def localParam (i : Fin P.index.m) (k : P.InsideEdge) (s : Time) : Time × Time :=
  if k.1=i then (endTime k.2,s) else (s,endTime k.2)

noncomputable def localSurgeryArc (i : Fin P.index.m) (k : P.InsideEdge) (s : Time) : Space :=
  P.boxes.switchBand (P.index.returned k.1) (P.color i) (P.localParam i k s)

noncomputable def surgeryGraph (i : Fin P.index.m) :=
  Sum.elim (P.boxes.baseExterior P.index) (P.localSurgeryArc i)

private theorem local_cont (i : Fin P.index.m) (k : P.InsideEdge) :
    Continuous (P.localSurgeryArc i k) := by
  apply (P.boxes.switchBand_embedding (P.index.returned k.1) (P.color i)).continuous.comp
  unfold localParam
  split <;> fun_prop

private theorem local_inside (i : Fin P.index.m) (k : P.InsideEdge) (s : Time) :
    P.localSurgeryArc i k s∈F.solidBox D[k.1] := band_solid P.boxes _ _ _

private theorem local_apart (i : Fin P.index.m) :
    Pairwise (fun k l : P.InsideEdge => Disjoint (range (P.localSurgeryArc i k)) (range (P.localSurgeryArc i l))) := by
  rintro ⟨j,b⟩ ⟨k,c⟩ diff
  apply disjoint_left.mpr
  rintro x ⟨s,rfl⟩ ⟨w,eq⟩
  by_cases same : j=k
  · subst k
    have par := (P.boxes.switchBand_embedding (P.index.returned j) (P.color i)).injective eq
    change P.localParam i (j,c) w=P.localParam i (j,b) s at par
    have sides : endTime c=endTime b := by
      unfold localParam at par
      by_cases active : j=i
      · simpa only [if_pos active,Prod.mk.injEq] using! (congrArg Prod.fst par)
      · simpa only [if_neg active,Prod.mk.injEq] using! (congrArg Prod.snd par)
    apply diff
    congr 1
    cases b <;> cases c <;> simp_all [endTime]
  · exact disjoint_left.mp (P.boxes.disjoint (fun h => same (P.index.returned.injective h)))
      (P.local_inside i (j,b) s) (eq ▸ P.local_inside i (k,c) w)

theorem local_cap_edge (i : Fin P.index.m) (b : Bool) (s : Time) :
    P.localSurgeryArc i (i,b) s=
      edge (P.localSurgeryArc i (i,b) 0) (P.localSurgeryArc i (i,b) 1) s := by
  let j := P.index.returned i
  let v := endTime b
  apply D[i].model.box.symm.injective
  rw [station_screen]
  apply Prod.ext
  · simp [localSurgeryArc,localParam,SimultaneousBoxes.switchBand]
  · simp only [localSurgeryArc,localParam,ite_true,eq_self,SimultaneousBoxes.switchBand,
      Homeomorph.symm_apply_apply,Set.Icc.coe_zero,Set.Icc.coe_one,zero_smul,one_smul,add_zero]
    module
where
  station_screen (X Y : Space) (u : ℝ) : D[i].model.box.symm (edge X Y u)=
      ((D[i].model.box.symm X).1+u*((D[i].model.box.symm Y).1-(D[i].model.box.symm X).1),
       (1-u) • (D[i].model.box.symm X).2+u • (D[i].model.box.symm Y).2) :=
    Prod.ext (station_edge D[i] X Y u) (screen_edge P i X Y u)

private theorem local_lower (i : Fin P.index.m) (k : P.InsideEdge) :
    ∃ L : ℝ≥0, ∀ s t : Time, |(s:ℝ)-t|≤(L:ℝ)*dist (P.localSurgeryArc i k s) (P.localSurgeryArc i k t) := by
  rcases k with ⟨j,b⟩
  by_cases active : j=i
  · subst j
    let X := P.localSurgeryArc i (i,b) 0
    let Y := P.localSurgeryArc i (i,b) 1
    have ne : Y≠X := by
      intro eq
      have par := (P.boxes.switchBand_embedding (P.index.returned i) (P.color i)).injective eq
      have h : (1:Time)=0 := by simpa [localParam] using! congrArg Prod.snd par
      exact one_ne_zero h
    have pos : 0<‖Y-X‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    refine ⟨⟨‖Y-X‖⁻¹,(inv_pos.mpr pos).le⟩,?_⟩
    intro s t
    rw [P.local_cap_edge i b s,P.local_cap_edge i b t,dist_edge_eq]
    change _≤‖Y-X‖⁻¹*(|(s:ℝ)-t| * ‖Y-X‖)
    rw [mul_left_comm,inv_mul_cancel₀ pos.ne',mul_one]
  · obtain ⟨L,lip⟩ : ∃ L : ℝ≥0, LipschitzWith L D[j].model.box.symm := by
      rw [D[j].chart,Homeomorph.symm_symm]
      exact ⟨_,F.toRulingFrame.comparisonChart_lipschitz _ _ _ _ _ _ _ _⟩
    refine ⟨L,fun s t => ?_⟩
    have d := (show ∀ (x y : ℝ × ℂ), dist x.1 y.1≤dist x y from fun x y => le_max_left ..)
      (D[j].model.box.symm (P.localSurgeryArc i (j,b) s)) (D[j].model.box.symm (P.localSurgeryArc i (j,b) t))
    have d := d.trans (lip.dist_le_mul _ _)
    simpa [localSurgeryArc,localParam,active,SimultaneousBoxes.switchBand,Real.dist_eq] using! d

theorem surgeryGraph_edgeMetric (i : Fin P.index.m) (ab : a<t) : EdgeMetric (P.surgeryGraph i) := by
  obtain ⟨M,lip⟩ := P.boxes.baseExterior_lipschitz P.index
  obtain ⟨C,cp,face⟩ := P.boxes.baseExterior_faceMetric P.index ab P.short P.lower P.upper.le
  choose L lower using P.local_lower i
  exact edgeMetric_attach_arcs _ _ (fun k : P.InsideEdge => F.solidBox D[k.1])
    (P.boxes.baseExterior_edgeMetric P.index ab) ⟨C,cp,fun k j => face k (P.index.returned j.1)⟩
    (P.local_inside i) M lip (P.local_cont i) L lower (P.local_apart i)

private theorem resolve_as_rails (i : Fin P.index.m) :
    P.resolve (fun _ => P.color i) =
      (⋃ k, range (P.boxes.baseExterior P.index k)) ∪
        (⋃ j : Fin P.index.m, ⋃ b : Bool,
          range (fun s : Time => P.boxes.switchBand (P.index.returned j) (P.color i) (s,endTime b))) := by
  change (_ ∪ ⋃ j : Site (K:=K) (a:=a) (d:=t), _) = _
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨j,h⟩ := mem_iUnion.mp hx
    apply mem_iUnion.mpr
    use P.index.returned.symm j
    rw [P.index.returned.apply_symm_apply]
    rcases h with ⟨s,rfl⟩|⟨s,rfl⟩
    · exact mem_iUnion.mpr ⟨false,s,band_source P.boxes j (P.color i) s⟩
    · exact mem_iUnion.mpr ⟨true,s,band_return P.boxes j (P.color i) s⟩
  · intro hx
    obtain ⟨j,b,s,eq⟩ := mem_iUnion₂.mp hx
    apply mem_iUnion.mpr
    use P.index.returned j
    cases b
    · exact Or.inl ⟨s,(band_source P.boxes _ _ s).symm.trans eq⟩
    · exact Or.inr ⟨s,(band_return P.boxes _ _ s).symm.trans eq⟩

set_option maxHeartbeats 500000 in

theorem surgeryGraph_trace (i : Fin P.index.m) (ab : a<t) :
    (⋃ k, range (P.surgeryGraph i k)) = P.surgery i (fun _ => P.color i) := by
  let j := P.index.returned i
  let E := P.boxes.baseExterior P.index
  let R := P.resolve (fun _ => P.color i)
  let band := P.boxes.switchBand j
  let O := openCylinder D[i].model.box 0 1
  have exterior (k) (s : Time) : E k s∉O := by
    have H := (P.boxes.movingExterior_outside P.index ab P.short P.lower P.upper).self_of_nhds k s j
    change P.boxes.baseExterior P.index k s∉openCylinder D[i].model.box 0 1
    rw [←P.boxes.movingEdge_base P.index k s]
    exact H
  have cut : P.surgery i (fun _ => P.color i) = (R \ O) ∪
      band false '' {p : Time × Time | p.1=0 ∨ p.1=1} :=
    smoothing_formula P.boxes P.index ab P.short P.lower P.upper (fun _ => P.color i) j
  have par (b : Bool) : endTime b=0 ∨ endTime b=1 := by cases b <;> simp [endTime]
  have cap (b : Bool) (s : Time) : P.localSurgeryArc i (i,b) s=band false (endTime b,s) := by
    simpa [localSurgeryArc,localParam,band,j] using!
      face_independent P.boxes j (P.color i) false (endTime b,s) (par b)
  rw [cut]
  ext x
  constructor
  · intro hx
    obtain ⟨k,s,rfl⟩ := mem_iUnion.mp hx
    cases k with
    | inl k =>
      refine Or.inl ⟨?_,exterior k s⟩
      change E k s∈P.resolve (fun _ => P.color i)
      rw [P.resolve_as_rails]
      exact Or.inl (mem_iUnion.mpr ⟨k,s,rfl⟩)
    | inr k =>
      rcases k with ⟨h,b⟩
      change P.localSurgeryArc i (h,b) s∈_
      by_cases eq : h=i
      · subst h
        exact Or.inr ⟨(endTime b,s),par b,(cap b s).symm⟩
      · apply Or.inl
        constructor
        · rw [show R=P.resolve (fun _ => P.color i) from rfl,P.resolve_as_rails]
          exact Or.inr (mem_iUnion₂.mpr ⟨h,b,s,by simp [localSurgeryArc,localParam,eq]⟩)
        · intro inside
          exact disjoint_left.mp (P.boxes.disjoint (fun e => eq (P.index.returned.injective e)))
            (P.local_inside i (h,b) s)
            ((image_mono (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall)) inside)
  · rintro (⟨member,out⟩|⟨⟨v,s⟩,hv,rfl⟩)
    · rw [show R=P.resolve (fun _ => P.color i) from rfl,P.resolve_as_rails] at member
      rcases member with ex|inside
      · obtain ⟨k,s,eq⟩ := mem_iUnion.mp ex
        exact mem_iUnion.mpr ⟨Sum.inl k,s,eq⟩
      · obtain ⟨h,b,s,rfl⟩ := mem_iUnion₂.mp inside
        by_cases eq : h=i
        · subst h
          have ends := band_face_of_outside P.boxes j (P.color i) (s,endTime b) out
          rcases ends with h0|h1
          · change s=0 at h0
            subst s
            exact mem_iUnion.mpr ⟨Sum.inr (i,false),endTime b,by simp [surgeryGraph,localSurgeryArc,localParam,endTime]⟩
          · change s=1 at h1
            subst s
            exact mem_iUnion.mpr ⟨Sum.inr (i,true),endTime b,by simp [surgeryGraph,localSurgeryArc,localParam,endTime]⟩
        · exact mem_iUnion.mpr ⟨Sum.inr (h,b),s,by simp [surgeryGraph,localSurgeryArc,localParam,eq]⟩
    · rcases hv with h0|h1
      · change v=0 at h0
        subst v
        exact mem_iUnion.mpr ⟨Sum.inr (i,false),s,cap false s⟩
      · change v=1 at h1
        subst v
        exact mem_iUnion.mpr ⟨Sum.inr (i,true),s,cap true s⟩

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
