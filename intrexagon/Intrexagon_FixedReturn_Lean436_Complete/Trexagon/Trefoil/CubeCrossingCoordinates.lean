import TrexagonCompat
import Trefoil.ElbowBandCoordinates
import Trefoil.DiskCompression
import Trefoil.ClassifiedSpectatorTransfer
import Trefoil.ReflectedCrossingBand

namespace Trefoil.Nondevelopable.WallData.SimultaneousBoxes
open Set Metric Filter CylinderGluing Tangle
open scoped Topology
open private sourceRail returnRail band_source band_return screen_small local_in_own_box from Trefoil.PhysicalSwitchSurgery
open private elbow_ends from NondevelopableComparisonTangle
noncomputable section
variable {K : AnalyticKnot} {a d L U : ℝ} {F : WallData K a d}
local notation "S" => Site (K := K) (a := a) (d := d)
variable {O : Site (K:=K) (a:=a) (d:=d) → Set Space} (B : F.SimultaneousBoxes L U O) (E : F.OrderedSites)

private theorem closed_box_rails (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U)
    (u : S → Bool) (j : S) {x : Space} (inside : x∈F.solidBox (B.data j)) :
    x∈B.resolution E u ↔ x∈range (strand (B.data j).model.box 0 1 (sourceRail B j)) ∪
      range (strand (B.data j).model.box 0 1 (returnRail (u j))) := by
  constructor
  · rintro (exterior|localTrace)
    · obtain ⟨k,v,rfl⟩ := mem_iUnion.mp exterior
      obtain ⟨C,_,bound⟩ := B.baseExterior_faceMetric E ab short lower upper.le
      have ends : v=0 ∨ v=1 := by
        rcases bound k j v ⟨_,inside⟩ with ⟨e,ok,_,dist⟩|far
        · simp only [dist_self,mul_zero,abs_nonpos_iff,sub_eq_zero] at dist
          exact (Subtype.ext dist : v=e) ▸ ok
        · simp only [dist_self,mul_zero] at far; linarith
      obtain ⟨z,face,src|ret⟩ := (B.baseExterior_boundary_labels E ab short lower upper.le).self_of_nhds k v ends j inside
      · left; refine ⟨z,?_⟩; rw [src.1]
        rcases face with rfl|rfl <;> simp [strand,slabPoint,sourceRail,(elbow_ends ..).1,(elbow_ends ..).2]
      · right; refine ⟨z,?_⟩; rw [ret.1]
        rcases face with rfl|rfl <;> simp [strand,slabPoint,returnRail,(elbow_ends ..).1,(elbow_ends ..).2]
    · obtain ⟨k,hk⟩ := mem_iUnion.mp localTrace
      rcases eq_or_ne k j with rfl|ne
      · exact hk
      · exact (disjoint_left.mp (B.disjoint ne) (local_in_own_box B k (u k) hk) inside).elim
  · exact fun h => .inr (mem_iUnion.mpr ⟨j,h⟩)

structure OrdinaryCubeChart (j : S) where
  box : (ℝ × ℂ) ≃ₜ Space
  material : ∀ (b : Bool) p, box (chordBand (signedElbowHeight b) p)=B.switchBand j b p
  contained : ∀ z : Time, ∀ w : ℂ, ‖w‖≤1 → box (z.val,w)∈F.solidBox (B.data j)
  trace : ∀ (u : S → Bool) (z : Time) (w : ℂ), ‖w‖≤1 →
    (box (z.val,w)∈B.resolution E u ↔ w=0 ∨ w=crossingStrand (signedElbowHeight (u j)) z)

theorem ordinary_cube_chart_with_screen (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U) (j : S)
    (good : (ℂ ≃ₜ ℂ) → Prop)
    (supply : ∀ {R : ℝ}, 0 < R → R < 1 → ∀ bound : ℝ, ∃ H : ℂ ≃ₜ ℂ,
      (∀ w : ℂ, ‖w‖ ≤ R → H w = w) ∧ (∀ w : ℂ, ‖w‖ ≤ bound → ‖H w‖ < 1) ∧ good H) :
    ∃ (M : B.OrdinaryCubeChart E j) (H : ℂ ≃ₜ ℂ), good H ∧
      M.box = ((elbowBandBox ((B.data j).model.first 0) ((B.data j).model.first 1)
        (B.data j).model.first_left (B.data j).model.first_right).trans
        ((Homeomorph.refl ℝ).prodCongr H)).trans (B.data j).model.box := by
  let box := (B.data j).model.box
  let f := (B.data j).model.first
  let A := elbowBandBox (f 0) (f 1) (B.data j).model.first_left (B.data j).model.first_right
  let v (b : Bool) (p : Time × Time) := sourceRail B j p.1+p.2.val • (returnRail b p.1-sourceRail B j p.1)
  have radius (b : Bool) : ∃ r< (1:ℝ), ∀ p, ‖v b p‖≤r := by
    have cont : Continuous (fun p => ‖v b p‖) := by unfold v; fun_prop
    obtain ⟨p,_,maximal⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α:=Time × Time)) cont.continuousOn
    exact ⟨_,screen_small B j b p,fun q => maximal (mem_univ q)⟩
  obtain ⟨r,hr,rb⟩ := radius false
  obtain ⟨s,hs,sb⟩ := radius true
  let R := max (1/2) (max r s)
  have rp : 0<R := (by norm_num : 0<(1:ℝ)/2).trans_le (le_max_left ..)
  have r1 : R<1 := max_lt (by norm_num) (max_lt hr hs)
  have within (b : Bool) (p : Time × Time) : ‖v b p‖≤R := by
    cases b
    · exact (rb p).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (sb p).trans ((le_max_right ..).trans (le_max_right ..))
  let region := Icc (0:ℝ) 1 ×ˢ closedBall (0:ℂ) 1
  have compact : IsCompact region := isCompact_Icc.prod (isCompact_closedBall ..)
  obtain ⟨M,_,bounded⟩ := (compact.image (continuous_snd.comp A.continuous)).isBounded.subset_ball_lt 0 (0:ℂ)
  obtain ⟨compress,fixes,compresses,quality⟩ := supply rp r1 M
  let chart := (A.trans ((Homeomorph.refl ℝ).prodCongr compress)).trans box
  have material (b : Bool) (p : Time × Time) : chart (chordBand (signedElbowHeight b) p)=B.switchBand j b p := by
    have raw : A (chordBand (signedElbowHeight b) p)=(p.1.val,v b p) := by
      rcases p with ⟨z,u⟩
      exact elbowBandBox_material (f 0) (f 1) (B.data j).model.first_left (B.data j).model.first_right b z u
    change box ((A _).1,compress (A _).2)=_
    rw [raw,fixes _ (within b p)]; rfl
  have fits (z : Time) (w : ℂ) (hw : ‖w‖≤1) : chart (z.val,w)∈F.solidBox (B.data j) := by
    have bound : (A (z.val,w)).2∈ball (0:ℂ) M :=
      bounded ⟨(z.val,w),⟨z.property,mem_closedBall_zero_iff.mpr hw⟩,rfl⟩
    refine ⟨((A (z.val,w)).1,compress (A (z.val,w)).2),⟨z.property,?_⟩,rfl⟩
    exact mem_closedBall_zero_iff.mpr (compresses _ (mem_ball_zero_iff.mp bound).le).le
  refine ⟨⟨chart,material,fits,?_⟩,compress,quality,rfl⟩
  intro u z w hw
  rw [B.closed_box_rails E ab short lower upper u j (fits z w hw)]
  let k := signedElbowHeight (u j)
  have first (e : Time) : chart (e.val,0)=strand box 0 1 (sourceRail B j) e := by
    simpa [chordBand] using! (material (u j) (e,0)).trans (band_source B j _ e)
  have last (e : Time) : chart (e.val,crossingStrand k e)=strand box 0 1 (returnRail (u j)) e := by
    simpa [chordBand,k] using! (material (u j) (e,1)).trans (band_return B j _ e)
  constructor
  · rintro (⟨e,eq⟩|⟨e,eq⟩)
    · exact .inl (congrArg Prod.snd (chart.injective ((first e).trans eq))).symm
    · have same := chart.injective ((last e).trans eq)
      obtain rfl : e=z := Subtype.ext (congrArg Prod.fst same)
      exact .inr (congrArg Prod.snd same).symm
  · rintro (rfl|rfl)
    · exact .inl ⟨z,(first z).symm⟩
    · exact .inr ⟨z,(last z).symm⟩

theorem ordinary_cube_chart (ab : a<d) (short : U<L+1) (lower : L≤a) (upper : d<U) (j : S) :
    Nonempty (B.OrdinaryCubeChart E j) := by
  obtain ⟨M, _⟩ := B.ordinary_cube_chart_with_screen E ab short lower upper j (fun _ => True) (by
    intro R pos small bound
    obtain ⟨H, fixed, shrinks⟩ := compress_bounded_screen pos small bound
    exact ⟨H, fixed, shrinks, trivial⟩)
  exact ⟨M⟩

end
end Trefoil.Nondevelopable.WallData.SimultaneousBoxes
