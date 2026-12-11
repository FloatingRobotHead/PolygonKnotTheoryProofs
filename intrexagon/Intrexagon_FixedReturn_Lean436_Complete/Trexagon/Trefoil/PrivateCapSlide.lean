import TrexagonCompat
import Trefoil.PrivateCapDisks

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing Tangle Topology
open scoped Topology
open private station_edge from Trefoil.PrivateChordSections
open private screen_edge from Trefoil.PrivateActiveCaps
noncomputable section

private noncomputable def width (u : ℝ) := min (2*u) (2*(1-u))

private noncomputable def slide (τ u : Time) : capTriangle := by
  let x := (1-(τ:ℝ))*width u
  have pos : 0≤width u := le_min (by linarith [u.property.1]) (by linarith [u.property.2])
  have x0 : 0≤x := mul_nonneg (sub_nonneg.mpr τ.property.2) pos
  have bound : x≤width u := by
    simpa [x] using! mul_le_mul_of_nonneg_right (show 1-(τ:ℝ)≤1 by linarith [τ.property.1]) pos
  have left := bound.trans (min_le_left ..)
  have right := bound.trans (min_le_right ..)
  exact ⟨(x,(u:ℝ)-x/2),⟨x0,by linarith only [left,right]⟩,by linarith only [left],by linarith only [right]⟩

private theorem slide_continuous : Continuous (fun p : Time × Time => slide p.1 p.2) := by
  apply Continuous.subtype_mk
  dsimp only [slide,width]
  fun_prop

private theorem slide_embedded (τ : Time) : IsEmbedding (slide τ) := by
  have cont := slide_continuous.comp (continuous_const.prodMk continuous_id : Continuous (fun u : Time => (τ,u)))
  refine (cont.isClosedEmbedding ?_).isEmbedding
  intro u v eq
  have value := congrArg (fun p : capTriangle => p.val.2+p.val.1/2) eq
  exact Subtype.ext (by simpa [slide] using! value)

private noncomputable def half (v : Time) : Time := ⟨v.val/2,by constructor <;> linarith [v.property.1,v.property.2]⟩
private noncomputable def otherHalf (v : Time) : Time := ⟨1-v.val/2,by constructor <;> linarith [v.property.1,v.property.2]⟩

private theorem slide_start (s : Time) :
    slide 0 (half s)=triangleMark (s,0) ∧ slide 0 (otherHalf s)=triangleMark (s,1) := by
  have l : 2*(s.val/2) ≤ 2*(1-s.val/2) := by linarith [s.property.2]
  have r : 2*(1-(1-s.val/2)) ≤ 2*(1-s.val/2) := by linarith [s.property.2]
  have wh : width (half s)=s.val := by
    change min (2*(s.val/2)) (2*(1-s.val/2))=s.val
    rw [min_eq_left l]
    ring
  have wo : width (otherHalf s)=s.val := by
    change min (2*(1-s.val/2)) (2*(1-(1-s.val/2)))=s.val
    rw [min_eq_right r]
    ring
  constructor <;> apply Subtype.ext <;> apply Prod.ext <;>
    simp only [slide,triangleMark,wh,wo,Set.Icc.coe_zero,Set.Icc.coe_one] <;> (try dsimp only [half,otherHalf]) <;> ring

private theorem slide_end (u : Time) : slide 1 u=triangleMark (0,u) := by
  exact Subtype.ext (by simp [slide,triangleMark])

private theorem slide_fixed (τ : Time) : slide τ 0=triangleMark (0,0) ∧ slide τ 1=triangleMark (0,1) := by
  constructor <;> apply Subtype.ext <;> norm_num [slide,triangleMark,width]

namespace CapData
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} {P : F.ProtectedCube}
variable {i : Fin P.index.m} {z : Marks}
local notation "f[" b "]" => fiber (P:=P) (i:=i) (z:=z) b

theorem fiber_edge (b : Bool) (v u : Time) :
    f[b] v u = edge (f[b] v 0) (f[b] v 1) u := by
  let D := P.boxes.data (P.index.returned i)
  apply D.model.box.symm.injective
  apply Prod.ext
  · rw [station_edge D]
    simp [D,fiber]
  · rw [screen_edge P i]
    simp [D,fiber]

variable (C : P.CapData i z)

theorem paired_cap_slides (G : GoodCut K) (cut : PrivateCut K z.1.1 z.1.2 z.2.1 z.2.2 G) :
    ∃ move : Bool → Time → Time → Space,
      (∀ b, Continuous (fun p : Time × Time => move b p.1 p.2)) ∧
      (∀ b τ, IsEmbedding (move b τ)) ∧
      (∀ b (s : Time), ∃ u v : Time, u.val=s.val/2 ∧ v.val=1-s.val/2 ∧
        move b 0 u=f[b] (C.level b s) 0 ∧ move b 0 v=f[b] (C.level b s) 1) ∧
      (∀ b (u : Time), move b 1 u=edge (f[b] (C.level b 0) 0) (f[b] (C.level b 0) 1) u) ∧
      (∀ b τ, move b τ 0=f[b] (C.level b 0) 0 ∧ move b τ 1=f[b] (C.level b 0) 1) ∧
      Disjoint (range (fun p : Time × Time => move false p.1 p.2))
        (range (fun p : Time × Time => move true p.1 p.2)) := by
  obtain ⟨disk,emb,trace,apart⟩ := C.embedded_cap_disks G cut
  let move (b : Bool) (τ u : Time) := disk b (slide τ u)
  refine ⟨move,fun b => (emb b).continuous.comp slide_continuous,fun b τ => (emb b).comp (slide_embedded τ),?_,?_,?_,?_⟩
  · intro b s
    exact ⟨half s,otherHalf s,rfl,rfl,(congrArg (disk b) (slide_start s).1).trans (trace b s 0),
      (congrArg (disk b) (slide_start s).2).trans (trace b s 1)⟩
  · intro b u
    exact (congrArg (disk b) (slide_end u)).trans ((trace b 0 u).trans (fiber_edge b _ _))
  · intro b τ
    exact ⟨(congrArg (disk b) (slide_fixed τ).1).trans (trace b 0 0),
      (congrArg (disk b) (slide_fixed τ).2).trans (trace b 0 1)⟩
  · exact apart.mono (range_comp_subset_range (fun p : Time × Time => slide p.1 p.2) (disk false))
      (range_comp_subset_range (fun p : Time × Time => slide p.1 p.2) (disk true))

end CapData
end
end Trefoil.Nondevelopable.WallData.ProtectedCube
