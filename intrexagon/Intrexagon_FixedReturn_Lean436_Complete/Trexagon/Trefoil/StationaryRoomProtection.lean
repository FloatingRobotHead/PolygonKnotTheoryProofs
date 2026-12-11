import TrexagonCompat
import Trefoil.StationaryCubeAtLoss
import PhysicalWallCoordinates
import RegularGeneralFinite

namespace Trefoil.OneHole.Extraction
open Set Filter Metric PhysicalWall Chunk9
open scoped Topology
open private normalized_site from PhysicalWallRooms
open private finite_physicalSites from PhysicalEventApproximation
open private finite_positive_lower from RegularGeneralFinite
noncomputable section
variable {K : AnalyticKnot} {a t i : ℝ}

private theorem sweep_subset {o : Space} {S T : Set Space} (h : S⊆T) :
    AlignedCut.sweep o S⊆AlignedCut.sweep o T := by
  rintro _ ⟨r,hr,x,hx,rfl⟩; exact ⟨r,hr,x,h hx,rfl⟩

structure StationaryRoomProtection {n : ℕ} (P : StationaryResolutionCube K a t n) where
  fraction : Fin n → ℝ
  proper : ∀ j, fraction j ∈ Ioo (0:ℝ) 1
  location : ∀ j, K.curve (P.diagram.site j)-K.curve t=fraction j • axis K a t
  distinct : Function.Injective fraction
  margin : ℝ
  positive : 0<margin
  clearance : ∀ j, ∃ ε>0,
    (∀ k, k≠j → ∀ y∈closure (P.diagram.room k), ∀ x : Space, dist x y≤margin →
      (fraction k<fraction j → x∈tube K a t (Ico 0 (fraction j)) ε) ∧
      (fraction j<fraction k → x∈tube K a t (Ioc (fraction j) 1) ε)) ∧
    ∀ᶠ z : Marks in 𝓝 ((a,P.diagram.site j),(P.diagram.site j,t)), Protected K a t (fraction j) ε z

theorem stationary_cube_with_room_protection (R : ContactRuling K a t) (fixed : FixedFocalHits R.tracking)
    (sel : Selected K a t i) (aligned : Aligned (source K a t) (axis K a t)) :
    ∃ n, ∃ P : StationaryResolutionCube K a t n, Nonempty (StationaryRoomProtection P) := by
  classical
  let S := {x // x∈physicalSites K a t}
  letI : Fintype S := (finite_physicalSites K a t).fintype
  have turn := sel.loss.in_source_turn
  choose x proper hit reparam inc using fun j : S => normalized_site j.property
  have all (j : S) : ∃ ε>0, ∀ᶠ z : Marks in 𝓝 ((a,j.val),(j.val,t)), Protected K a t (x j) ε z := by
    obtain ⟨ε,ep,safe⟩ := nearby_private_protection K sel.anchor turn sel.exposed aligned (reparam j) (proper j) (inc j)
    have span := sub_pos.mpr turn.1
    have loc : (1-(t-j.val)/(t-a))*t+((t-j.val)/(t-a))*a=j.val := by field_simp [span.ne'] <;> ring
    dsimp only at safe; rw [loc] at safe
    have swap : Continuous (fun z : Marks => (z.2,z.1)) := continuous_snd.prodMk continuous_fst
    exact ⟨ε,ep,(swap.continuousAt (x:=((a,j.val),(j.val,t)))).eventually safe⟩
  choose ε positive protects using all
  obtain ⟨d,dp,below⟩ := finite_positive_lower ε positive
  let m := d/3
  have mp : 0<m := by dsimp [m]; linarith
  obtain ⟨n,P,room⟩ := stationary_resolution_cube_in_rooms R fixed sel (fun j => ball (K.curve j) m)
    (fun j _ => ball_mem_nhds _ mp)
  let site (j : Fin n) : S := ⟨P.diagram.site j,P.diagram.covers ▸ mem_range_self j⟩
  have inj : Function.Injective (x ∘ site) := by
    intro j k eq
    change x (site j)=x (site k) at eq
    have same := (hit (site j)).trans ((congrArg (fun v : ℝ => v • axis K a t) eq).trans (hit (site k)).symm)
    have sourceEq := sub_left_inj.mp same
    rcases lt_trichotomy j k with lt|same|gt
    · exact (curve_distinct_short K (P.ordered lt)
        (by linarith [(site j).property.1.1,(site k).property.1.2,turn.2]) sourceEq.symm).elim
    · exact same
    · exact (curve_distinct_short K (P.ordered gt)
        (by linarith [(site k).property.1.1,(site j).property.1.2,turn.2]) sourceEq).elim
  refine ⟨n,P,⟨⟨fun j => x (site j),fun j => proper (site j),fun j => hit (site j),inj,m,mp,?_⟩⟩⟩
  intro j
  refine ⟨ε (site j),positive _,?_,protects _⟩
  intro k _ y hy v close
  have bounded : y∈closedBall (K.curve (site k)) m :=
    closure_minimal ((room k).trans ball_subset_closedBall) isClosed_closedBall hy
  change dist y (K.curve (site k))≤m at bounded
  have vd : dist v (K.curve (site k)) ≤ ε (site j) := by
    apply (dist_triangle _ y _).trans
    have h := below (site j)
    dsimp [m] at close bounded
    linarith
  have inTube (I : Set ℝ) (member : x (site k)∈I) : v∈tube K a t I (ε (site j)) := by
    apply mem_tube.mpr
    apply mem_cthickening_of_dist_le _ (K.curve (site k)-K.curve t) _ _
    · exact ⟨⟨_,member,hit _⟩,_,Ioo_subset_Icc_self (site k).property.1,rfl⟩
    · simpa [dist_sub_right] using! vd
  exact ⟨fun lt => inTube _ ⟨(proper _).1.le,lt⟩,fun lt => inTube _ ⟨lt,(proper _).2.le⟩⟩

namespace StationaryRoomProtection
variable {n : ℕ} {P : StationaryResolutionCube K a t n} (G : StationaryRoomProtection P)

theorem swept_rooms (j : Fin n) :
    ∀ᶠ z : Marks in 𝓝 ((a,P.diagram.site j),(P.diagram.site j,t)),
      ∀ (H : Space ≃ₜ Space) (A : Set (Fin n)),
      (∀ k∈A, k≠j → ∀ y∈closure (P.diagram.room k), dist (H.symm y) y≤G.margin) →
      let left := ⋃ k∈A, ⋃ (_ : G.fraction k<G.fraction j), H.symm '' closure (P.diagram.room k)
      let right := ⋃ k∈A, ⋃ (_ : G.fraction j<G.fraction k), H.symm '' closure (P.diagram.room k)
      Disjoint (AlignedCut.sweep (K.curve z.2.2) left) (closedArc K z.1.1 z.1.2 ∪ right) ∧
      Disjoint (AlignedCut.sweep (K.curve z.2.2) (closedArc K z.2.1 z.2.2)) right := by
  obtain ⟨ε,_,rooms,near⟩ := G.clearance j
  filter_upwards [near] with z safe
  intro H A small
  let region (pred : Fin n → Prop) := ⋃ k∈A, ⋃ (_ : pred k), H.symm '' closure (P.diagram.room k)
  have low : region (fun k => G.fraction k<G.fraction j)⊆tube K a t (Ico 0 (G.fraction j)) ε := by
    intro y hy; obtain ⟨k,ak,m⟩ := mem_iUnion₂.mp hy
    obtain ⟨lt,v,hv,rfl⟩ := mem_iUnion.mp m
    have ne : k≠j := fun eq => lt.ne (congrArg G.fraction eq)
    exact (rooms k ne _ hv _ (small k ak ne _ hv)).1 lt
  have high : region (fun k => G.fraction j<G.fraction k)⊆tube K a t (Ioc (G.fraction j) 1) ε := by
    intro y hy; obtain ⟨k,ak,m⟩ := mem_iUnion₂.mp hy
    obtain ⟨lt,v,hv,rfl⟩ := mem_iUnion.mp m
    have ne : k≠j := fun eq => lt.ne (congrArg G.fraction eq.symm)
    exact (rooms k ne _ hv _ (small k ak ne _ hv)).2 lt
  have both := actual_protection safe
  exact ⟨both.1.mono (sweep_subset low) (union_subset_union_right _ high),both.2.mono_right high⟩
end StationaryRoomProtection
end
end Trefoil.OneHole.Extraction
