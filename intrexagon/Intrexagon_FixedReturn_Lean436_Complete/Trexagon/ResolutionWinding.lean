import TrexagonCompat
import WindingGeometry

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section

private theorem cut_flat {P B R : Space} (N : Space →L[ℝ] ℝ) {c : ℝ}
    (p : N P=c) (b : N B=c) (r : N R=c) {x : Space}
    (hx : x∈inCutPlane P B R '' (univ : Set (ℝ × ℝ))) : N x=c := by
  obtain ⟨u,_,rfl⟩ := hx; simp [inCutPlane,p,b,r]

private theorem disk_vertices (P B R : Space) :
    P∈triangleDisk P B R ∧ B∈triangleDisk P B R ∧ R∈triangleDisk P B R :=
  ⟨⟨(0,0),by simp [edge]⟩,⟨(1,0),by simp [edge]⟩,⟨(0,1),by simp [edge]⟩⟩

private theorem winding_in_trimmed_plane (P B R n X Y : Space) (q : Path Y X)
    (ind : LinearIndependent ℝ ![n,B-P,R-P]) {h : ℝ} (hh : h∈Icc (0:ℝ) 1)
    (off : X ∉ inCutPlane P B R '' (univ : Set (ℝ × ℝ)))
    (clear : Disjoint (range q) (trimmedDisk P B R h))
    (pierce : SingleDiskPiercing (seg X Y ∪ range q)
      (seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) (trimmedDisk P B R h) X Y) :
    UnitMeridianWinding (seg X Y ∪ range q) (seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) := by
  obtain ⟨F,M,height,plane,zero,ray⟩ := trimmed_meridian P B R n ind hh
  obtain ⟨k,hk,single,apart,_⟩ := pierce
  have both : edge X Y k∈(seg X Y ∪ range q) ∩ trimmedDisk P B R h := by rw [single]; rfl
  apply winding_on_piercing_segment q F M _ zero height (fun e => off ((plane _).mp e)) hk
  · change edge X Y k∈F ⁻¹' closedRay; rw [ray]; exact both.2
  · intro e
    exact Set.disjoint_left.mp apart both.1 (by rw [←zero]; exact e)
  · intro t m
    exact Set.disjoint_left.mp clear (mem_range_self t) (by rw [←ray]; exact m)

theorem side_resolution_winding (A X Y L R B P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P]) {v w : ℝ}
    (hv : v∈Ioo (0:ℝ) 1) (hw : w∈Ioo (0:ℝ) 1) (cut : P=edge L R v) (ret : P=edge A B w)
    (original : SingleDiskPiercing (seg A X ∪ seg X Y ∪ seg Y L ∪ seg A L)
       (triangleRim P B R) (triangleDisk P B R) X Y)
    {h : ℝ} (hh : h∈Ioc (0:ℝ) 1)
    (smoothed : SingleDiskPiercing
      (seg A X ∪ seg X Y ∪ seg Y L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1)
      (seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) (trimmedDisk P B R h) X Y) :
    UnitMeridianWinding (seg A X ∪ seg X Y ∪ seg Y L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1)
      (seg B R ∪ Tangle.cornerArc P B R h '' Icc (-1:ℝ) 1) := by
  obtain ⟨_,_,_,_,N,c,sgn,flat⟩ := original
  obtain ⟨pm,bm,rm⟩ := disk_vertices P B R
  have np := flat P pm
  have nb := flat B bm
  have nr := flat R rm
  have nx : N X≠c := by intro eq; simp [eq] at sgn
  have ny : N Y≠c := by intro eq; simp [eq] at sgn
  have zeroEnd (U V : Space) {s : ℝ} (lt : s<1) (eq : P=edge U V s) (nv : N V=c) : N U=c := by
    have e := congrArg N eq
    rw [np,show N (edge U V s)=(1-s)*N U+s*N V by simp [edge],nv] at e
    have z : (1-s)*(N U-c)=0 := by linear_combination -e
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr lt).ne')
  have na := zeroEnd A B hw.2 ret nb
  have nl := zeroEnd L R hv.2 cut nr
  obtain ⟨H,bH,rH,aH,lH⟩ := sector_separator A L R B P n ind hv hw cut ret
  have region {z : Space} (m : z∈trimmedDisk P B R h) : N z=c ∧ h≤H (z-P) := by
    obtain ⟨u,v,_,_,lower,_,rfl⟩ := m
    refine ⟨by simp [np,nb,nr],?_⟩
    rw [show P+u • (B-P)+v • (R-P)-P=u • (B-P)+v • (R-P) by abel]
    simpa [bH,rH] using! lower
  let q := ((segmentPath Y L).trans (cornerPath P A L hh.2).symm).trans (segmentPath A X)
  have ran : range q= (seg Y L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1) ∪ seg A X := by
    dsimp only [q]; rw [Path.trans_range,Path.trans_range,Path.symm_range,cornerPath_range]; rfl
  have loopEq : seg X Y ∪ range q=seg A X ∪ seg X Y ∪ seg Y L ∪ Tangle.cornerArc P A L h '' Icc (-1:ℝ) 1 := by
    rw [ran]; ext; simp only [mem_union]; tauto
  rw [←loopEq] at smoothed ⊢
  apply winding_in_trimmed_plane P B R n X Y q ind ⟨hh.1.le,hh.2⟩
    (fun m => nx (cut_flat N np nb nr m)) _ smoothed
  rw [ran]; apply Set.disjoint_left.mpr
  intro z path disk
  obtain ⟨plane,positive⟩ := region disk
  rcases path with (⟨s,rfl⟩|⟨s,_,rfl⟩)|⟨s,rfl⟩
  · change N (edge Y L s)=c at plane
    have e : (1-(s:ℝ))*(N Y-c)=0 := by
      simp [edge,nl] at plane; linear_combination plane
    have t := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ny))
    change h≤H (edge Y L s-P) at positive
    rw [←t] at positive; simp only [edge,sub_self,zero_smul,one_smul,zero_add,sub_zero,add_zero] at positive; linarith [hh.1]
  · have leftCoeff : 0≤(max |s| h-s)/2 := by linarith [le_max_left |s| h,le_abs_self s]
    have rightCoeff : 0≤(max |s| h+s)/2 := by linarith [le_max_left |s| h,neg_le_abs s]
    rw [show Tangle.cornerArc P A L h s-P=((max |s| h-s)/2) • (A-P)+((max |s| h+s)/2) • (L-P) by unfold Tangle.cornerArc; abel] at positive
    simp only [map_add,map_smul,smul_eq_mul] at positive
    linarith [mul_nonpos_of_nonneg_of_nonpos leftCoeff aH.le,mul_nonpos_of_nonneg_of_nonpos rightCoeff lH.le,hh.1]
  · change N (edge A X s)=c at plane
    simp [edge,na] at plane
    have zt : (s:ℝ)*(N X-c)=0 := by linear_combination plane
    have t := (mul_eq_zero.mp zt).resolve_right (sub_ne_zero.mpr nx)
    change h≤H (edge A X s-P) at positive
    rw [t] at positive; simp only [edge,sub_self,zero_smul,one_smul,zero_add,sub_zero,add_zero] at positive; linarith [hh.1]

end
end Trefoil.OneHole.Extraction
