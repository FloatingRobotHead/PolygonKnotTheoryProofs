import TrexagonCompat
import Trefoil.PrivateSourcePartition

namespace Trefoil.Nondevelopable.WallData.ProtectedCube
open Set Filter Metric OneHole OneHole.Extraction CylinderGluing GraphMetric IntervalPartition
open scoped Topology
open private affine_time_range from NondevelopableUniformTrace
open private tip_station from Trefoil.PrivateCapStrips
open private level_continuous from Trefoil.PrivateCapDisks
open private level_order from Trefoil.PrivateCapObservers
open private gap from Trefoil.PrivateExteriorEdges
noncomputable section
variable {K : AnalyticKnot} {a t : ℝ} {F : WallData K a t} (P : F.ProtectedCube)
local notation "D[" j "]" => P.boxes.data (P.index.returned j)

theorem coord_level_point (i j : Fin P.index.m) (b : Bool) (z : Marks) (v : Time) :
    P.chordAtCoord i b z (P.levelOnChord i j b z v)=
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v) := by
  simp only [chordAtCoord,levelOnChord,P.frac_coord]

theorem chord_image_range (i : Fin P.index.m) (b : Bool) (z : Marks) {l r : ℝ} (lt : l<r) :
    P.chordAtCoord i b z '' Icc l r=range (fun s : Time =>
      lineEdge (P.chordAtCoord i b z l) (P.chordAtCoord i b z r) s) := by
  rw [←affine_time_range lt,←range_comp]
  apply congrArg range
  funext s
  unfold chordAtCoord lineEdge edge coordFrac
  dsimp only [Function.comp_apply]
  module

private theorem coord_whole (i : Fin P.index.m) (b : Bool) (z : Marks) :
    P.chordAtCoord i b z '' sideInterval b 0 (F.x (P.site i)) 1 =
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 '' Icc 0 1 := by
  have pos := F.frac _ (P.index.returned i).property
  have arc := affine_time_range (l:=(0:ℝ)) (r:=1) zero_lt_one
  have abc : P.chordCoord i b '' Icc 0 1=sideInterval b 0 (F.x (P.site i)) 1 := by
    let m : C(Time,ℝ) := ⟨fun u => P.chordCoord i b u,by unfold chordCoord; fun_prop⟩
    have mono : StrictMono m := fun s t h => P.coord_strict i b (show s.val<t.val from h)
    have h := monotone_source_range m mono
    have range_m : range m=P.chordCoord i b '' Icc 0 1 := by
      ext x
      constructor
      · rintro ⟨u,rfl⟩; exact ⟨u.val,u.property,rfl⟩
      · rintro ⟨u,hu,rfl⟩; exact ⟨⟨u,hu⟩,rfl⟩
    rw [←range_m,h]
    cases b <;> simp [m,chordCoord,spanStart,spanWidth,sideInterval]
  rw [←abc,←image_comp]
  exact image_congr (fun x _ => by simp [Function.comp_def,chordAtCoord])

theorem level_map_continuous (i j : Fin P.index.m) (b : Bool) (z : Marks) :
    Continuous (P.levelOnChord i j b z) := by
  unfold levelOnChord chordCoord ChartedResolution.fractionAt
  fun_prop

theorem level_map_mono (i j : Fin P.index.m) (b : Bool) (z : Marks) (ord : P.ChordOrder i z) :
    StrictMono (P.levelOnChord i j b z) := by
  intro s t h
  apply P.coord_strict
  exact div_lt_div_of_pos_right (sub_lt_sub_right (show s.val<t.val from h) _) (ord.positive j b)

private theorem level_tip (i : Fin P.index.m) (z : Marks) (C : P.CapData i z)
    (ord : P.ChordOrder i z) (b : Bool) : P.levelOnChord i i b z (C.tip b)=F.x (P.site i) := by
  have tip := tip_station C b
  have nz := (ord.positive i b).ne'
  unfold levelOnChord chordCoord spanStart spanWidth ChartedResolution.fractionAt
  cases b
  · change _ - _≠0 at nz
    simp only [CapData.tip,Bool.false_eq_true,if_false,cutEnds] at *
    rw [tip,div_self (by simpa only [tip] using! nz)]; ring
  · simp only [CapData.tip,if_true,cutEnds] at *
    rw [tip,sub_self,zero_div]; ring

noncomputable def rawInactiveReturn (i j : Fin P.index.m) (z : Marks) (s : Time) : Space :=
  let e := spectatorEnds (F:=F) (P.index.returned i) (P.index.returned j) z
  edge e.1 e.2 (D[j].fractionAt e s)

private theorem hole_ends (i j : Fin P.index.m) (z : Marks) :
    cutEnds (K:=K) (holeSide i j) z=spectatorEnds (F:=F) (P.index.returned i) (P.index.returned j) z
    ∨ j=i := by
  rcases lt_trichotomy j i with lt|eq|gt
  · left; simp [holeSide,cutEnds,spectatorEnds,lt.asymm,P.index.return_order lt]
  · exact Or.inr eq
  · left; simp [holeSide,cutEnds,spectatorEnds,gt,(P.index.return_order gt).asymm]

theorem cutReturnGap_image (i : Fin P.index.m) (z : Marks) (ord : P.ChordOrder i z)
    (face : ∀ j b v, P.privateFacePoint i j b v z=
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v))
    (k : Fin (P.index.m+1)) :
    let b := gapSide i k
    P.chordAtCoord i b z '' Icc
      (gapStart 0 (fun j => P.levelOnChord i j b z 1) k) (gapEnd 1 (fun j => P.levelOnChord i j b z 0) k) =
      range (P.cutExterior i z (Sum.inr k)) := by
  let l (b : Bool) (j : Fin P.index.m) := P.levelOnChord i j b z 0
  let r (b : Bool) (j : Fin P.index.m) := P.levelOnChord i j b z 1
  let b := gapSide i k
  have bounds := gap_bounds (l b) (r b) zero_lt_one (ord.lower b) (ord.width b) (ord.upper b) (ord.ordered b) k
  change P.chordAtCoord i b z '' Icc _ _=_
  rw [P.chord_image_range i b z bounds.2.1]
  have first : P.chordAtCoord i b z (gapStart 0 (r b) k)=P.cutReturnStart i z k := by
    unfold gapStart cutReturnStart
    split <;> rename_i h
    · rw [show ∀ j, r b j=P.levelOnChord i j b z 1 from fun _ => rfl,P.coord_level_point,face]
      rfl
    · have zero : k.val=0 := by omega
      have bb : b=false := by simp [b,gapSide,zero]
      simp [bb,chordAtCoord,coordFrac,spanStart,cutEnds,edge]
  have last : P.chordAtCoord i b z (gapEnd 1 (l b) k)=P.cutReturnEnd i z k := by
    unfold gapEnd cutReturnEnd
    split <;> rename_i h
    · rw [show ∀ j, l b j=P.levelOnChord i j b z 0 from fun _ => rfl,P.coord_level_point,face]
      rfl
    · have last : k.val=P.index.m := by omega
      have bb : b=true := by simp [b,gapSide,last,i.isLt]
      have nz := sub_pos.mpr (F.frac _ (P.index.returned i).property).2
      simp [bb,chordAtCoord,coordFrac,spanStart,spanWidth,cutEnds,edge,div_self nz.ne']
  rw [first,last]; rfl

theorem return_partition (i : Fin P.index.m) (z : Marks) (C : P.CapData i z) (ord : P.ChordOrder i z)
    (face : ∀ j b v, P.privateFacePoint i j b v z=
      edge (cutEnds (K:=K) b z).1 (cutEnds (K:=K) b z).2 (D[j].fractionAt (cutEnds (K:=K) b z) v)) :
    rawReturn (K:=K) z =
      ((⋃ k : Fin (P.index.m+1), range (P.cutExterior i z (Sum.inr k))) ∪
       (⋃ (j : Fin P.index.m) (_ : j≠i), range (P.rawInactiveReturn i j z))) ∪
       (⋃ b, range (C.returnLeg b)) := by
  let l (b : Bool) (j : Fin P.index.m) := P.levelOnChord i j b z 0
  let r (b : Bool) (j : Fin P.index.m) := P.levelOnChord i j b z 1
  let f (b : Bool) := P.chordAtCoord i b z
  have all := two_side_images i 0 1 (fun _ => F.x (P.site i)) l r f zero_lt_one
    ord.lower ord.width ord.upper ord.ordered ord.split
  unfold rawReturn
  simp_rw [←P.coord_whole i]
  rw [all]
  apply congrArg₂ Set.union
  · apply congrArg₂ Set.union
    · exact iUnion_congr (P.cutReturnGap_image i z ord face)
    · apply iUnion_congr
      intro j
      apply iUnion_congr
      intro ne
      let b := holeSide i j
      let m : C(Time,ℝ) := ⟨P.levelOnChord i j b z,P.level_map_continuous i j b z⟩
      change P.chordAtCoord i b z '' Icc (m 0) (m 1)=_
      rw [←monotone_source_range m (P.level_map_mono i j b z ord),←range_comp]
      exact congrArg range (funext (fun s => (P.coord_level_point i j b z s).trans (by
        rw [(P.hole_ends i j z).resolve_right ne]; rfl)))
  · apply iUnion_congr
    intro b
    let m : C(Time,ℝ) := ⟨fun s => P.levelOnChord i i b z (C.level b s),
      (P.level_map_continuous i i b z).comp (level_continuous C b)⟩
    have mon := P.level_map_mono i i b z ord
    have order : if b then StrictAnti m else StrictMono m := by
      cases b
      · exact mon.comp (level_order C false)
      · exact mon.comp_strictAnti (level_order C true)
    have start : m 0=P.levelOnChord i i b z (endTime b) := congrArg (P.levelOnChord i i b z) (C.level_zero b)
    have finish : m 1=F.x (P.site i) := (congrArg (P.levelOnChord i i b z) (C.level_one b)).trans (P.level_tip i z C ord b)
    have span : range m=sideInterval b (l b i) (F.x (P.site i)) (r b i) := by
      rw [ordered_range m b order,start,finish]
      cases b <;> rfl
    change P.chordAtCoord i b z '' sideInterval b (l b i) _ (r b i)=_
    rw [←span,←range_comp]
    exact congrArg range (funext (fun s => P.coord_level_point i i b z (C.level b s)))

end
end Trefoil.Nondevelopable.WallData.ProtectedCube
