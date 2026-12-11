import TrexagonCompat
import GoodPlaneExtraction
import Trefoil.OrientedSmoothing

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

noncomputable def SingleDiskPiercing (path rim disk : Set Space) (X Y : Space) : Prop :=
  ∃ k∈Ioo (0:ℝ) 1, path ∩ disk={edge X Y k} ∧ Disjoint path rim ∧
    ∃ (N : Space →L[ℝ] ℝ) (c : ℝ), (N X-c)*(N Y-c)<0 ∧ ∀ z∈disk, N z=c

noncomputable def CurvedPiercingAt (v : Fin 6 → Space) : Prop :=
  SingleDiskPiercing (triangleRim (v 0) (v 1) (v 2))
    (triangleRim (v 5) (v 3) (v 4)) (triangleDisk (v 5) (v 3) (v 4)) (v 0) (v 1)

noncomputable def SidePiercingAt (v : Fin 6 → Space) (P : Space) : Prop :=
  SingleDiskPiercing (seg (v 0) (v 1) ∪ seg (v 1) (v 2) ∪ seg (v 2) (v 3) ∪ seg (v 0) (v 3))
    (triangleRim P (v 5) (v 4)) (triangleDisk P (v 5) (v 4)) (v 1) (v 2)

noncomputable def trimmedDisk (P B R : Space) (h : ℝ) : Set Space :=
  {z | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ h ≤ u+v ∧ u+v ≤ 1 ∧
        z = P+u • (B-P)+v • (R-P)}

private theorem trimmed_sub_triangle (P B R : Space) (h : ℝ) :
    trimmedDisk P B R h ⊆ triangleDisk P B R := by
  rintro _ ⟨u,v,hu,hv,_,total,rfl⟩
  by_cases tip : v=1
  · subst v
    have : u=0 := by linarith
    refine ⟨(0,1),?_⟩
    simp [edge,this]
  · have pos : 0<1-v := by
      have : v≤1 := by linarith
      exact sub_pos.mpr (lt_of_le_of_ne this tip)
    let s := u/(1-v)
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hu pos.le,(div_le_one pos).mpr (by linarith)⟩
    have eq : (1-v)*s=u := by dsimp [s]; field_simp
    refine ⟨(⟨s,hs⟩,⟨v,hv,by linarith⟩),?_⟩
    change edge (edge P B s) R v = _
    have f : (1-v)*(1-s)=1-u-v := by linarith only [eq,show (1-v)*(1-s)=1-v-(1-v)*s by ring]
    unfold edge
    rw [smul_add,smul_smul,smul_smul,eq,f]
    module

private theorem corner_in_trimmed (P B R : Space) {h : ℝ} (upper : h ≤ 1) :
    Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 ⊆ trimmedDisk P B R h := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(max |x| h-x)/2,(max |x| h+x)/2,?_,?_,?_,?_,rfl⟩
  · linarith [le_abs_self x,le_max_left |x| h]
  · linarith [neg_le_abs x,le_max_left |x| h]
  · linarith [le_max_right |x| h]
  · linarith [max_le (abs_le.mpr hx) upper]

private theorem base_in_trimmed (P B R : Space) {h : ℝ} (upper : h ≤ 1) :
    seg B R ⊆ trimmedDisk P B R h := by
  rintro _ ⟨t,rfl⟩
  refine ⟨1-(t:ℝ),t,sub_nonneg.mpr t.property.2,t.property.1,by linarith,by linarith,?_⟩
  change edge B R t = _
  unfold edge; module

theorem sector_separator (A L R B P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w) :
    ∃ H : Space →L[ℝ] ℝ, H (B-P)=1 ∧ H (R-P)=1 ∧ H (A-P)<0 ∧ H (L-P)<0 := by
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  let H := LinearMap.toContinuousLinearMap (basis.coord 1 + basis.coord 2)
  have bv : (basis : Fin 3 → Space) = ![n,B-P,R-P] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have vals (j : Fin 3) : H (basis j) = (if j=1 then 1 else 0) + (if j=2 then 1 else 0) := by
    simp [H,Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
  have bH : H (B-P)=1 := by simpa [bv] using! vals 1
  have rH : H (R-P)=1 := by simpa [bv] using! vals 2
  have aff (U V : Space) (s : ℝ) : H (edge U V s-P)=(1-s)*H (U-P)+s*H (V-P) := by
    rw [show edge U V s-P=(1-s) • (U-P)+s • (V-P) by unfold edge; module]; simp
  have neg {U V : Space} {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) (cross : P=edge U V s) (val : H (V-P)=1) :
      H (U-P)<0 := by
    have rel := aff U V s
    rw [←cross,sub_self,map_zero,val,mul_one] at rel
    by_contra! nn
    linarith [mul_nonneg (sub_nonneg.mpr hs.2.le) nn,hs.1]
  have aH := neg hw ret bH
  have lH := neg hv cut rH
  exact ⟨H,bH,rH,aH,lH⟩

theorem smoothed_side_disk_piercing (A X Y L R B P : Space) (n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (pierce : SingleDiskPiercing (seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L)
      (triangleRim P B R) (triangleDisk P B R) X Y) :
    ∀ᶠ h in 𝓝 (0:ℝ), 0<h →
      SingleDiskPiercing
        (seg A X ∪ seg X Y ∪ seg Y L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1)
        (seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1)
        (trimmedDisk P B R h) X Y := by
  obtain ⟨k,hk,single,apart,N,c,sign,flat⟩ := pierce
  let T := edge X Y k
  let chain := seg A X ∪ seg X Y ∪ seg Y L
  have onChain : T ∈ chain := Or.inl (Or.inr ⟨⟨k,hk.1.le,hk.2.le⟩,rfl⟩)
  have Tin : T ∈ triangleDisk P B R :=
    (show T ∈ (chain ∪ seg A L) ∩ triangleDisk P B R by rw [single]; rfl).2
  have off : T ∉ triangleRim P B R := Set.disjoint_left.mp apart (Or.inl onChain)
  have Pmem : P ∈ triangleRim P B R :=
    Or.inl (Or.inl ⟨0,by simp [edge]⟩)
  have ne : P ≠ T := fun eq => off (eq ▸ Pmem)
  obtain ⟨H,bH,rH,aH,lH⟩ := sector_separator A L R B P n ind hv hw cut ret
  have coord {z : Space} {h : ℝ} (hz : z ∈ trimmedDisk P B R h) : h ≤ H (z-P) := by
    obtain ⟨u,v,_,_,lo,_,rfl⟩ := hz
    rw [show P+u • (B-P)+v • (R-P)-P=u • (B-P)+v • (R-P) by abel,map_add,map_smul,map_smul,bH,rH]
    simpa using! lo
  obtain ⟨u,du⟩ := Tin
  let β := (1-(u.2:ℝ))*(u.1:ℝ)
  let γ := (u.2:ℝ)
  have hβ : 0≤β := mul_nonneg (sub_nonneg.mpr u.2.property.2) u.1.property.1
  have hγ : 0≤γ := u.2.property.1
  have total : β+γ≤1 := by
    dsimp [β,γ]; nlinarith [mul_nonneg (sub_nonneg.mpr u.2.property.2) (sub_nonneg.mpr u.1.property.2)]
  have rep : T=P+β • (B-P)+γ • (R-P) := by
    rw [←du]; change edge (edge P B u.1) R u.2 = _
    unfold edge; dsimp only [β,γ]; module
  have pos : 0<β+γ := by
    by_contra! bad
    have b0 : β=0 := by linarith
    have g0 : γ=0 := by linarith
    exact ne (by simpa [b0,g0] using! rep.symm)
  have miss0 : T ∉ Tangle.cornerArc P B R 0 '' Icc (-1:ℝ) 1 := by
    rw [Tangle.corner_initial]
    rintro (⟨s,hs,e⟩|⟨s,hs,e⟩)
    · exact off (Or.inl (Or.inl ⟨⟨s,hs⟩,e⟩))
    · exact off (Or.inl (Or.inr ⟨⟨s,hs⟩,e⟩))
  have outside := Tangle.corner_supported P B R (W:=({T} : Set Space)ᶜ) isOpen_compl_singleton ne
  filter_upwards [gt_mem_nhds pos,gt_mem_nhds (zero_lt_one : (0:ℝ)<1),outside] with h small upper exterior
  intro hpos
  have retained : T ∈ trimmedDisk P B R h := ⟨β,γ,hβ,hγ,small.le,total,rep⟩
  have avoids : T ∉ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1 := by
    intro m
    have atT : T∈(Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) \ ({T} : Set Space)ᶜ := ⟨m,by simp⟩
    rw [exterior] at atT
    exact miss0 atT.1
  let boundary := seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1
  have onDisk : boundary ⊆ trimmedDisk P B R h :=
    union_subset (base_in_trimmed P B R upper.le) (corner_in_trimmed P B R upper.le)
  have hit : (chain ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1) ∩ trimmedDisk P B R h = {T} := by
    ext z
    constructor
    · rintro ⟨hz,d⟩
      rcases hz with fixed|⟨x,hx,rfl⟩
      · have orig : z∈(chain ∪ seg A L) ∩ triangleDisk P B R := ⟨Or.inl fixed,trimmed_sub_triangle _ _ _ _ d⟩
        rwa [single] at orig
      · have obs := coord d
        have x1 : 0≤(max |x| h-x)/2 := by linarith [le_max_left |x| h,le_abs_self x]
        have x2 : 0≤(max |x| h+x)/2 := by linarith [le_max_left |x| h,neg_le_abs x]
        have eq : Tangle.cornerArc P A L h x-P =
            ((max |x| h-x)/2) • (A-P)+((max |x| h+x)/2) • (L-P) := by unfold Tangle.cornerArc; abel
        rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at obs
        exact False.elim (by linarith [mul_nonpos_of_nonneg_of_nonpos x1 aH.le,mul_nonpos_of_nonneg_of_nonpos x2 lH.le])
    · rintro rfl
      exact ⟨Or.inl onChain,retained⟩
  refine ⟨k,hk,hit,?_,N,c,sign,fun z hz => flat _ (trimmed_sub_triangle _ _ _ _ hz)⟩
  apply Set.disjoint_left.mpr
  intro z hz hb
  have only : z∈({T} : Set Space) := hit ▸ (show z ∈ _ ∩ trimmedDisk P B R h from ⟨hz,onDisk hb⟩)
  obtain rfl := only
  rcases hb with base|arc
  · exact off (Or.inr base)
  · exact avoids arc

theorem smoothed_curved_disk_piercing (A E L R F B P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gA : G A=G P) (gL : G L=G P)
    (gB : G B=G P) (gR : G R=G P) (gE : G E≠G P) (gF : G F≠G P)
    (pierce : SingleDiskPiercing (triangleRim A E L) (triangleRim B R F)
      (triangleDisk B R F) A E) (h : ℝ) (hp : 0<h) (hu : h≤1) :
    let arc (U V : Space) := Tangle.cornerArc P U V h '' Icc (-1:ℝ) 1
    let loop := seg A E ∪ seg E L ∪ arc A L
    let boundary := seg B F ∪ seg R F ∪ arc B R
    let tent := triangleDisk B R F
    let cap := trimmedDisk P B R h
    tent ∩ cap = seg B R ∧ Disjoint loop cap ∧
      SingleDiskPiercing loop boundary tent A E := by
  dsimp only
  obtain ⟨k,hk,single,apart,N,c,sign,flat⟩ := pierce
  obtain ⟨H,bH,rH,aH,lH⟩ := sector_separator A L R B P n ind hv hw cut ret
  let arc (U V : Space) := Tangle.cornerArc P U V h '' Icc (-1:ℝ) 1
  let cap := trimmedDisk P B R h
  let chain := seg A E ∪ seg E L
  have cap_at {z : Space} (hz : z∈cap) : G z=G P ∧ h≤H (z-P) := by
    obtain ⟨u,v,_,_,lo,_,rfl⟩ := hz
    constructor
    · simp [gB,gR]
    · rw [show P+u • (B-P)+v • (R-P)-P=u • (B-P)+v • (R-P) by abel]
      simpa [bH,rH] using! lo
  have gEdge (U V : Space) (s : ℝ) : G (edge U V s)=(1-s)*G U+s*G V := by simp [edge]
  have tent_base {z : Space} (inTent : z∈triangleDisk B R F) (same : G z=G P) : z∈seg B R := by
    obtain ⟨⟨s,t⟩,rfl⟩ := inTent
    change G (edge (edge B R s) F t)=G P at same
    rw [gEdge,gEdge,gB,gR] at same
    have zero : (t:ℝ)*(G F-G P)=0 := by linear_combination same
    have zt := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr gF)
    exact ⟨s,by change _=edge (edge B R s) F t; rw [zt]; simp [edge]⟩
  have glue : triangleDisk B R F ∩ cap = seg B R := by
    ext z
    constructor
    · rintro ⟨tent,clip⟩; exact tent_base tent (cap_at clip).1
    · intro base
      obtain ⟨s,rfl⟩ := base
      exact ⟨⟨(s,0),by simp [edge]⟩, base_in_trimmed P B R hu ⟨s,rfl⟩⟩
  have arc_at {z : Space} (hz : z∈arc A L) : G z=G P ∧ H (z-P)≤0 := by
    obtain ⟨u,v,upos,vpos,_,_,rfl⟩ := corner_in_trimmed P A L hu hz
    constructor
    · simp [gA,gL]
    · rw [show P+u • (A-P)+v • (L-P)-P=u • (A-P)+v • (L-P) by abel,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos upos aH.le) (mul_nonpos_of_nonneg_of_nonpos vpos lH.le)
  have chain_subset : chain ⊆ triangleRim A E L := by
    rintro z (az|ez); exacts [Or.inl (Or.inl az), Or.inr ez]
  have chainFlat {z : Space} (hz : z∈chain) (level : G z=G P) : z=A ∨ z=L := by
    rcases hz with ⟨s,rfl⟩|⟨s,rfl⟩
    · change G (edge A E s)=G P at level
      rw [gEdge,gA] at level
      have zero : (s:ℝ)*(G E-G P)=0 := by linear_combination level
      have zs := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr gE)
      left; change edge A E s = A; simp [edge,zs]
    · change G (edge E L s)=G P at level
      rw [gEdge,gL] at level
      have zero : (1-(s:ℝ))*(G E-G P)=0 := by linear_combination level
      have os := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr gE)
      right; change edge E L s = L; simp [edge, show (s:ℝ)=1 by linarith]
  have miss : Disjoint (chain ∪ arc A L) cap := by
    apply Set.disjoint_left.mpr
    rintro z (chainMem|corner) clip
    · rcases chainFlat chainMem (cap_at clip).1 with rfl|rfl
      · linarith [(cap_at clip).2]
      · linarith [(cap_at clip).2]
    · linarith [(arc_at corner).2,(cap_at clip).2]
  have inBase {z : Space} (hz : z∈seg B R) : z∈cap := base_in_trimmed P B R hu hz
  have meets : (chain ∪ arc A L) ∩ triangleDisk B R F = {edge A E k} := by
    ext z; constructor
    · rintro ⟨path,tent⟩
      rcases path with old|corner
      · have joint : z∈triangleRim A E L ∩ triangleDisk B R F := ⟨chain_subset old,tent⟩
        rwa [single] at joint
      · exact (Set.disjoint_left.mp miss (Or.inr corner) (inBase (tent_base tent (arc_at corner).1))).elim
    · rintro rfl
      have joint : edge A E k ∈ triangleRim A E L ∩ triangleDisk B R F := by rw [single]; rfl
      exact ⟨Or.inl (Or.inl ⟨⟨k,hk.1.le,hk.2.le⟩,rfl⟩),joint.2⟩
  refine ⟨glue,miss,k,hk,meets,?_,N,c,sign,flat⟩
  apply Set.disjoint_left.mpr
  rintro z path (tentEdges|corner)
  · have old : z∈triangleRim B R F := by
      rcases tentEdges with bz|rz; exacts [Or.inl (Or.inr bz), Or.inr rz]
    rcases path with fixed|moving
    · exact Set.disjoint_left.mp apart (chain_subset fixed) old
    · have inTent : z∈triangleDisk B R F := by
        rcases tentEdges with ⟨s,rfl⟩|⟨s,rfl⟩
        · exact ⟨(0,s),by simp [edge]⟩
        · exact ⟨(1,s),by simp [edge]⟩
      exact Set.disjoint_left.mp miss (Or.inr moving) (inBase (tent_base inTent (arc_at moving).1))
  · exact Set.disjoint_left.mp miss path (corner_in_trimmed P B R hu corner)

end Trefoil.OneHole.Extraction
