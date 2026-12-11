import TrexagonCompat
import Trefoil.CubeCrossingPath
import Trefoil.DiskCylinderChart
import PhysicalSpectatorSubsets
import SpectatorBallModels

namespace Trefoil.Nondevelopable.CylinderGluing
open Set Metric Tangle
noncomputable section

private theorem unit_cylinder (D : HeightSpace ≃ₜ Space) (center : Space) :
    ∃ H : Space ≃ₜ Space,
      (∀ x, H x∈ball center 1 ↔ x∈openCylinder D 0 1) ∧
      (∀ x, H x∈closedBall center 1 ↔ x∈closedCylinder D 0 1) ∧
      ∀ x : HeightSpace, x.1=0 ∨ x.1=1 → ‖x.2‖≤1 → H (D x)∈sphere center 1 := by
  obtain ⟨W,formula⟩ := disk_cylinder_chart (h:=1/2) (by norm_num) (b:=1) one_pos
  let shift := Homeomorph.subRight (((1/2:ℝ),0):HeightSpace)
  let H := ((D.symm.trans shift).trans W).trans (Homeomorph.addRight center)
  have norm (x : HeightSpace) : dist (H (D x)) center=max (|x.1-1/2|/(1/2)) ‖x.2‖ := by
    change dist (W (shift (D.symm (D x)))+center) center=_
    simp only [D.symm_apply_apply,dist_eq_norm,add_sub_cancel_right,formula]
    simp [shift]
  refine ⟨H,?_,?_,?_⟩
  · intro x
    obtain ⟨p,rfl⟩ := D.surjective x
    change dist (H (D p)) center<1 ↔ D p∈D '' _
    rw [norm,D.injective.mem_set_image,max_lt_iff,div_lt_iff₀ (by norm_num : (0:ℝ)<1/2),abs_lt]
    change _ ↔ (0<p.1 ∧ p.1<1) ∧ dist p.2 0<1
    rw [dist_zero_right]; constructor <;> rintro ⟨⟨l,r⟩,h⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
  · intro x
    obtain ⟨p,rfl⟩ := D.surjective x
    change dist (H (D p)) center≤1 ↔ D p∈D '' _
    rw [norm,D.injective.mem_set_image,max_le_iff,div_le_iff₀ (by norm_num : (0:ℝ)<1/2),abs_le]
    change _ ↔ (0≤p.1 ∧ p.1≤1) ∧ dist p.2 0≤1
    rw [dist_zero_right]; constructor <;> rintro ⟨⟨l,r⟩,h⟩ <;> exact ⟨⟨by linarith,by linarith⟩,h⟩
  · intro p face bound
    change dist (H (D p)) center=1
    rw [norm]
    have one : |(1/2:ℝ)|/(1/2)=1 := by norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    rcases face with h|h <;> rw [h] <;> norm_num [max_eq_left bound]

theorem round_physical_cylinder (D : HeightSpace ≃ₜ Space) (center : Space) {r : ℝ} (rp : 0<r) :
    ∃ H : Space ≃ₜ Space,
      (∀ x, H x∈ball center r ↔ x∈openCylinder D 0 1) ∧
      (∀ x, H x∈closedBall center r ↔ x∈closedCylinder D 0 1) ∧
      ∀ x : HeightSpace, x.1=0 ∨ x.1=1 → ‖x.2‖≤1 → H (D x)∈sphere center r := by
  obtain ⟨J,opened,closed,face⟩ := unit_cylinder D 0
  let scale : Space ≃ₜ Space := Homeomorph.smulOfNeZero r rp.ne'
  let H := (J.trans scale).trans (Homeomorph.addRight center)
  have distH (x : Space) : dist (H x) center = r*dist (J x) 0 := by
    change dist (r • J x+center) center=_
    simp [dist_eq_norm,norm_smul,abs_of_pos rp]
  refine ⟨H,?_,?_,?_⟩
  · intro x
    change dist (H x) center<r ↔ _
    rw [distH,←opened]
    change _ ↔ dist (J x) 0<1
    simpa using! (mul_lt_mul_iff_right₀ rp : r*dist (J x) 0<r*1 ↔ dist (J x) 0<1)
  · intro x
    change dist (H x) center≤r ↔ _
    rw [distH,←closed]
    change _ ↔ dist (J x) 0≤1
    simpa using! (mul_le_mul_iff_right₀ rp : r*dist (J x) 0≤r*1 ↔ dist (J x) 0≤1)
  · intro x ends norm
    change dist (H (D x)) center=r
    rw [distH,show dist (J (D x)) 0=1 from face x ends norm,mul_one]

end
end Trefoil.Nondevelopable.CylinderGluing

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Metric Topology Tangle CylinderGluing SpectatorEdit OneHole OneHole.Extraction
open scoped Topology
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)

structure RoundSite (ab : a<t) (j : Fin P.index.m) (u v : Fin P.index.m → Bool) (center : Space) (r : ℝ) where
  chart : Space ≃ₜ Space
  model : BallModel
  center_eq : model.center=center
  radius_eq : model.radius=r
  room : ∀ x, chart x∈ball center r ↔ x∈(P.bandedDiagram ab).room j
  solid : ∀ x, chart x∈closedBall center r ↔ x∈(P.bandedDiagram ab).solid j
  before : ∀ p, model.before p=chart ((P.bandedDiagram ab).rails j (u j) p)
  after : ∀ p, model.after p=chart ((P.bandedDiagram ab).rails j (v j) p)

theorem round_site (ab : a<t) (j : Fin P.index.m) (u v : Fin P.index.m → Bool) (center : Space) {r : ℝ} (rp : 0<r) :
    Nonempty (P.RoundSite ab j u v center r) := by
  let G := P.bandedDiagram ab
  let D := (P.boxes.data (P.index.returned j)).model.box
  obtain ⟨H,room,solid,face⟩ := round_physical_cylinder D center rp
  have boundary (b e : Bool) (s : Time) (ends : s=0 ∨ s=1) : H (G.rails j b (e,s))∈sphere center r := by
    let x := D.symm (G.rails j b (e,s))
    have hx : D x=G.rails j b (e,s) := D.apply_symm_apply _
    rw [←hx]
    apply face
    · have station : x.1=(s:ℝ) := by
        change (D.symm (D _)).1=(s:ℝ)
        rw [D.symm_apply_apply]
      exact ends.imp (fun h => station.trans (congrArg Subtype.val h)) (fun h => station.trans (congrArg Subtype.val h))
    · have mem : D x∈D '' (Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1) := hx.symm ▸ G.bandIn j b _
      exact mem_closedBall_zero_iff.mp ((D.injective.mem_set_image.mp mem).2)
  let B : BallModel := {
    center := center
    radius := r
    positive := rp
    before := H ∘ G.rails j (u j)
    after := H ∘ G.rails j (v j)
    beforeEmb := H.isEmbedding.comp (G.rails_embedded ..)
    afterEmb := H.isEmbedding.comp (G.rails_embedded ..)
    ends := fun e s ends => congrArg H (G.ends j _ _ _ ends)
    boundary := boundary (u j)
    interior := fun e s nz no => by
      have belongs (b : Bool) : G.rails j b (e,s)∈G.room j := by
        by_contra outside
        exact (G.offRoom j b _ outside).elim nz no
      exact ⟨(room _).mpr (belongs (u j)),(room _).mpr (belongs (v j))⟩ }
  exact ⟨⟨H,B,rfl,rfl,room,solid,fun _ => rfl,fun _ => rfl⟩⟩

theorem RoundSite.passage {ab : a<t} {j i : Fin P.index.m} {u v : Fin P.index.m → Bool} {center : Space} {r : ℝ}
    (R : P.RoundSite ab j u v center r) (inactive : j≠i)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i)) {h : ℝ} (small : |h|<1/4) :
    let T := R.chart '' M.passage (u ∘ P.index.returned.symm) h
    range R.model.before ⊆ T ∧ T ∩ ball center r ⊆ range R.model.before ∧
      Disjoint (ball center r) (R.chart '' range (M.box ∘ chordBand h)) := by
  obtain ⟨inc,exhaust,away⟩ := P.passage_spectator_traces ab i M u {j}
    (by simpa using! inactive.symm) small
  simp only [biUnion_singleton] at inc exhaust away
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    rw [R.before]; exact mem_image_of_mem _ (inc (mem_range_self p))
  · rintro _ ⟨⟨x,ht,rfl⟩,hr⟩
    obtain ⟨p,rfl⟩ := exhaust ⟨ht,(R.room x).mp hr⟩
    exact ⟨p,R.before p⟩
  · apply disjoint_left.mpr
    rintro _ hr ⟨x,onBand,rfl⟩
    exact disjoint_left.mp away ((R.room x).mp hr) onBand

theorem atSlice_of_round_local_agreement
    {ab : a<t} {u v : Fin P.index.m → Bool} {i : Fin P.index.m} (J : Finset (Fin P.index.m))
    (inactive : i∉J) (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i))
    {h : ℝ} (small : |h|<1/4) {centers : J → Space} {radii : J → ℝ}
    (R : ∀ j : J, P.RoundSite ab j.val u v (centers j) (radii j))
    (apart : Pairwise (fun j k : J => Disjoint
      (closedBall (R j).model.center (R j).model.radius) (closedBall (R k).model.center (R k).model.radius)))
    {E : Event K} (C : MarkedCrossingChart E.toCrossingWindow) (s : ℝ)
    (knots : ∀ j : J, ∀ x∈closedBall (centers j) (radii j),
      x∈E.D.family s ↔ x∈(R j).chart '' M.passage (u ∘ P.index.returned.symm) h)
    (bands : ∀ j : J, ∀ x∈ball (centers j) (radii j), x∈range (C.box s ∘ chordBand (C.height s)) →
      x∈(R j).chart '' range (M.box ∘ chordBand h)) :
    AtSlice C s (of_ball_models (fun j : J => (R j).model) apart) := by
  let Edi := of_ball_models (fun j : J => (R j).model) apart
  have facts (j : J) := (R j).passage P (i:=i) (fun eq => inactive (eq ▸ j.property)) M small
  have room (x : Space) : x∈Edi.rooms ↔ ∃ j : J, x∈ball (centers j) (radii j) := by
    change x∈⋃ j : J, ball (R j).model.center (R j).model.radius ↔ _
    simp only [mem_iUnion,(R _).center_eq,(R _).radius_eq]
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨⟨j,p⟩,rfl⟩
    let x := (R j).model.before p
    have within : x∈closedBall (R j).model.center (R j).model.radius := by
      rcases eq_or_ne p.2 0 with z|z
      · exact sphere_subset_closedBall ((R j).model.boundary _ _ (.inl z))
      rcases eq_or_ne p.2 1 with o|o
      · exact sphere_subset_closedBall ((R j).model.boundary _ _ (.inr o))
      · exact ball_subset_closedBall ((R j).model.interior _ _ z o).1
    have inside : x∈closedBall (centers j) (radii j) := by
      simpa only [(R j).center_eq,(R j).radius_eq] using! within
    exact (knots j x inside).mpr ((facts j).1 (mem_range_self p))
  · rintro x ⟨onKnot,inRooms⟩
    obtain ⟨j,ball⟩ := (room x).mp inRooms
    obtain ⟨p,eq⟩ := (facts j).2.1 ⟨(knots j x (ball_subset_closedBall ball)).mp onKnot,ball⟩
    exact ⟨(j,p),eq⟩
  · apply disjoint_left.mpr
    intro x inRooms onBand
    obtain ⟨j,ball⟩ := (room x).mp inRooms
    exact disjoint_left.mp (facts j).2.2 ball (bands j x ball onBand)

open private strand_in_disk from CrossingBands

theorem localized_round_spectator_edits {ab : a<t} {i : Fin P.index.m} {ε : ℝ}
    {E : Event K} (loc : LocalizedLoss K a t (P.site i) ε E)
    (C : MarkedCrossingChart E.toCrossingWindow)
    (M : P.boxes.OrdinaryCubeChart P.index (P.index.returned i)) :
    ∀ᶠ s in 𝓝 E.b, ∀ (J : Finset (Fin P.index.m)), i∉J →
      ∀ (u v : Fin P.index.m → Bool) (h : ℝ), |h|<1/4 →
      ∃ (r : J → ℝ) (R : ∀ j : J, P.RoundSite ab j.val u v (K.curve (P.site j.val)) (r j)),
        ∃ apart : Pairwise (fun j k : J => Disjoint
          (closedBall (R j).model.center (R j).model.radius) (closedBall (R k).model.center (R k).model.radius)),
        (∀ j : J, 0<r j ∧ closedBall (K.curve (P.site j.val)) (r j) ⊆ E.D.room (P.site j.val) ∧
          Disjoint (closedBall (K.curve (P.site j.val)) (r j)) (range (C.box s ∘ chordBand (C.height s)))) ∧
        ((∀ j : J, ∀ x∈closedBall (K.curve (P.site j.val)) (r j),
          x∈E.D.family s ↔ x∈(R j).chart '' M.passage (u ∘ P.index.returned.symm) h) →
          AtSlice C s (of_ball_models (fun j : J => (R j).model) apart)) := by
  have near : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 :=
    C.height.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.cylinder_in_room,near] with s cyl smallS
  intro J inactive u v h small
  have hits (j : J) : P.site j.val∈E.D.sites := (loc.sites _).mpr (P.index.returned j.val).property
  have inject : Function.Injective (fun j : J => P.site j.val) := by
    intro j k eq
    exact Subtype.ext (P.index.returned.injective (Subtype.ext eq))
  have bandRoom : range (C.box s ∘ chordBand (C.height s)) ⊆ E.D.room C.i := by
    rintro _ ⟨⟨z,y⟩,rfl⟩
    apply cyl z
    change ‖(y.val:ℂ)*crossingStrand (C.height s) z‖≤1
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg y.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) y.property.2).trans (strand_in_disk smallS z).le
  have off (j : J) : K.curve (P.site j.val)∉range (C.box s ∘ chordBand (C.height s)) := by
    have ord := E.D.order _ (hits j)
    have center := E.D.localArc _ (hits j)
      (show K.curve (P.site j.val)∈cutArc K (E.D.cut (P.site j.val)) from ⟨_,⟨ord.2.1.le,ord.2.2.1.le⟩,rfl⟩)
    have ne : P.site j.val≠C.i := by
      rw [C.active_site_eq loc]
      intro eq
      exact inactive ((P.index.returned.injective (Subtype.ext eq)) ▸ j.property)
    exact fun hit => disjoint_left.mp (E.D.apart (hits j) C.site ne) center (bandRoom hit)
  obtain ⟨r,rp,inside,away,separate⟩ := choose_physical_spectator_balls C s (Homeomorph.refl Space)
    (fun j : J => P.site j.val) hits inject off
  let R (j : J) := (P.round_site ab j.val u v (K.curve (P.site j.val)) (rp j)).some
  have pair : Pairwise (fun j k : J => Disjoint
      (closedBall (R j).model.center (R j).model.radius) (closedBall (R k).model.center (R k).model.radius)) := by
    intro j k ne
    simpa only [(R j).center_eq,(R j).radius_eq,(R k).center_eq,(R k).radius_eq] using! separate ne
  refine ⟨r,R,pair,fun j => ⟨rp j,inside j,away j⟩,?_⟩
  intro knots
  apply P.atSlice_of_round_local_agreement J inactive M small R pair C s knots
  intro j x inBall onBand
  exact (disjoint_left.mp (away j) (ball_subset_closedBall inBall) onBand).elim

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
