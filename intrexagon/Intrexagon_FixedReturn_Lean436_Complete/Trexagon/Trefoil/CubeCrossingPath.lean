import TrexagonCompat
import Trefoil.CanonicalSwitchComparison
import Trefoil.RelativeCrossingClosure

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Metric Tangle
open private signed_small signed_model from Trefoil.CubeOrdinarySwitch
open private strand_in_disk from CrossingBands
noncomputable section
variable {K : AnalyticKnot} {a t L U : ℝ} {F : WallData K a t}
local notation "S" => Site (K:=K) (a:=a) (d:=t)
variable {O : Site (K:=K) (a:=a) (d:=t) → Set Space} {B : F.SimultaneousBoxes L U O} {E : F.OrderedSites}

noncomputable def OrdinaryCubeChart.passage {j : S} (M : B.OrdinaryCubeChart E j) (u : S → Bool) (h : ℝ) : Set Space :=
  railClosure M.box (cylinderExterior M.box (B.resolution E u)) h

theorem OrdinaryCubeChart.passage_at_corner {j : S} (M : B.OrdinaryCubeChart E j) (u v : S → Bool)
    (same : ∀ k, k≠j → u k=v k) : M.passage u (signedElbowHeight (v j))=B.resolution E v := by
  unfold OrdinaryCubeChart.passage; rw [M.same_exterior u v same]
  exact railClosure_of_cylinder_trace M.box _ (signed_small _) (M.trace v)

theorem OrdinaryCubeChart.regular_passage {j : S} (M : B.OrdinaryCubeChart E j) (u v : S → Bool)
    (same : ∀ k, k≠j → u k=v k) {h : ℝ} (small : |h|<1/4) (nz : h≠0) (hand : decide (0<h)=v j) :
    AmbientIsotopic (M.passage u h) (B.resolution E v) := by
  have model := crossing_strand_model small nz
  rw [hand] at model
  have inside := model.trans (signed_model (v j)).symm
  have iso := inside.ambient_graph_closure M.box (cylinderExterior M.box (B.resolution E u)) (fun _ h => h.2)
  rw [←railClosure_eq_graphClosure,←railClosure_eq_graphClosure] at iso
  exact M.passage_at_corner u v same ▸ iso

theorem OrdinaryCubeChart.rail_meeting {j : S} (M : B.OrdinaryCubeChart E j) (h : ℝ) (z w : Time) :
    M.box (z.val,0)=M.box (w.val,crossingStrand h w) ↔ z=w ∧ w.val=1/2 ∧ h=0 := by
  rw [M.box.injective.eq_iff]
  constructor
  · intro eq
    have iden : z=w := Subtype.ext (congrArg Prod.fst eq)
    have x := congrArg Complex.re (congrArg Prod.snd eq)
    have y := congrArg Complex.im (congrArg Prod.snd eq)
    change 0=(1-2*w.val)/2 at x
    change 0=h*(1-(1-2*w.val)^2) at y
    have vanish : 1-2*w.val=0 := by linarith
    exact ⟨iden,by linarith,by simpa [vanish] using! y.symm⟩
  · rintro ⟨rfl,mid,rfl⟩
    refine Prod.ext rfl ?_; apply Complex.ext <;> norm_num [crossingStrand,mid]

theorem OrdinaryCubeChart.passage_off_solid {j : S} (M : B.OrdinaryCubeChart E j) (u : S → Bool)
    {h : ℝ} (small : |h|<1/4) {x : Space} (off : x∉F.solidBox (B.data j)) :
    x∈M.passage u h ↔ x∈B.resolution E u := by
  have same (k : ℝ) (hk : |k|<1/4) :
      x∈M.passage u k ↔ x∈M.box '' cylinderExterior M.box (B.resolution E u) := by
    constructor
    · rintro (ext|rails)
      · exact ext
      · obtain ⟨b,z,rfl⟩ := mem_iUnion.mp rails
        apply False.elim; apply off
        cases b
        · simpa [boundaryRail,chordBand] using! M.contained z 0 (by simp)
        · simpa [boundaryRail,chordBand] using! M.contained z _ (strand_in_disk hk z).le
    · exact Or.inl
  rw [←M.passage_at_corner u u (fun _ _ => rfl),same h small,same _ (signed_small _)]

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Metric Tangle
open private strand_in_disk from CrossingBands
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

theorem passage_spectator_traces (ab : a<t) (i : Fin P.index.m)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i))
    (u : Fin P.index.m → Bool) (J : Set (Fin P.index.m)) (inactive : i∉J) {h : ℝ} (small : |h|<1/4) :
    let G := P.bandedDiagram ab
    let knot := M.passage (u ∘ P.index.returned.symm) h
    let traces := ⋃ j∈J, range (G.rails j (u j))
    let rooms := ⋃ j∈J, G.room j
    traces ⊆ knot ∧ knot ∩ rooms ⊆ traces ∧ Disjoint rooms (range (M.box ∘ chordBand h)) := by
  let G := P.bandedDiagram ab
  let bits := u ∘ P.index.returned.symm
  have away (j : Fin P.index.m) (inJ : j∈J) :
      Disjoint (G.solid j) (F.solidBox (P.boxes.data (P.index.returned i))) :=
    G.apart (by rintro rfl; exact inactive inJ)
  have railsIn (j : Fin P.index.m) (p : Bool × Time) : G.rails j (u j) p∈G.solid j := G.bandIn j _ _
  refine ⟨?_,?_,?_⟩
  · intro x tr; obtain ⟨j,jJ,p,rfl⟩ := mem_iUnion₂.mp tr
    apply (M.passage_off_solid bits small (fun inside => disjoint_left.mp (away j jJ) (railsIn j p) inside)).mpr
    change _∈P.resolve u; rw [←P.diagram_resolves ab]; exact .inr (mem_iUnion.mpr ⟨j,mem_range_self p⟩)
  · rintro x ⟨onKnot,inRooms⟩
    obtain ⟨j,jJ,inRoom⟩ := mem_iUnion₂.mp inRooms
    have corner := (M.passage_off_solid bits small (fun yes => disjoint_left.mp (away j jJ) (G.contained j inRoom) yes)).mp onKnot
    change x∈P.resolve u at corner
    rw [←P.diagram_resolves ab] at corner
    rcases corner with ext|rails
    · exact (disjoint_left.mp (G.exteriorOff j) ext inRoom).elim
    · obtain ⟨k,p,rfl⟩ := mem_iUnion.mp rails
      rcases eq_or_ne k j with rfl|ne
      · exact mem_iUnion₂.mpr ⟨k,jJ,mem_range_self p⟩
      · exact (disjoint_left.mp (G.apart ne) (railsIn k p) (G.contained j inRoom)).elim
  · apply disjoint_left.mpr
    rintro x room ⟨⟨z,w⟩,rfl⟩
    obtain ⟨j,jJ,inRoom⟩ := mem_iUnion₂.mp room
    apply disjoint_left.mp (away j jJ) (G.contained j inRoom)
    apply M.contained
    change ‖(w.val:ℂ)*crossingStrand h z‖≤1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg w.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) w.property.2).trans (strand_in_disk small z).le

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
