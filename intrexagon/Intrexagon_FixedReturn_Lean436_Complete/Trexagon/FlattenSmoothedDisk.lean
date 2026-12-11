import TrexagonCompat
import SmoothedDiskPiercing

namespace Trefoil.OneHole.Extraction
open Set Filter
open scoped Topology

noncomputable def clippedSquare (P B R : Space) (h : ℝ) : Set Space :=
  {z | ∃ u ∈ Icc (0:ℝ) 1, ∃ v ∈ Icc (0:ℝ) 1,
    h≤u+v ∧ z=P+u • (B-P)+v • (R-P)}

private theorem flat_faces_eq (P B R : Space) {h : ℝ} (hu : h≤1) :
    triangleDisk B R (B+R-P) ∪ trimmedDisk P B R h = clippedSquare P B R h := by
  ext z
  constructor
  · rintro (⟨⟨s,t⟩,rfl⟩|⟨u,v,up,vp,lo,hi,rfl⟩)
    · let a := 1-(1-(t:ℝ))*(s:ℝ)
      let b := (t:ℝ)+(1-(t:ℝ))*(s:ℝ)
      have m₁ := mul_nonneg (sub_nonneg.mpr t.property.2) s.property.1
      have m₂ := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr s.property.2)
      refine ⟨a,⟨?_,?_⟩,b,⟨?_,?_⟩,?_,?_⟩
      · dsimp [a]; linarith [t.property.1]
      · dsimp [a]; linarith
      · dsimp [b]; linarith [t.property.1]
      · dsimp [b]; linarith
      · dsimp [a,b]; linarith [t.property.1]
      · change edge (edge B R s) (B+R-P) t = _
        dsimp only [a,b,edge]; module
    · exact ⟨u,⟨up,by linarith⟩,v,⟨vp,by linarith⟩,lo,rfl⟩
  · rintro ⟨u,ub,v,vb,lo,rfl⟩
    by_cases lower : u+v≤1
    · exact Or.inr ⟨u,v,ub.1,vb.1,lo,lower,rfl⟩
    left
    let t := u+v-1
    have t0 : 0≤t := by dsimp [t]; linarith
    have t1 : t≤1 := by dsimp [t]; linarith [ub.2,vb.2]
    by_cases endpt : t=1
    · have eu : u=1 := by dsimp [t] at endpt; linarith [ub.2,vb.2]
      have ev : v=1 := by dsimp [t] at endpt; linarith [ub.2,vb.2]
      refine ⟨(0,1),?_⟩
      simp [edge,eu,ev]; abel
    have pt : 0<1-t := sub_pos.mpr (lt_of_le_of_ne t1 endpt)
    let s := (1-u)/(1-t)
    have sb : s∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ub.2) pt.le,
      (div_le_one pt).mpr (by dsimp [t]; linarith [vb.2])⟩
    have p : (1-t)*s=1-u := by dsimp [s]; field_simp
    have q : (1-t)*(1-s)=1-v := by dsimp [t] at *; nlinarith only [p]
    refine ⟨(⟨s,sb⟩,⟨t,t0,t1⟩),?_⟩
    change edge (edge B R s) (B+R-P) t = _
    unfold edge; rw [smul_add,smul_smul,smul_smul,p,q]
    dsimp only [t]; module

theorem flatten_faces_with_formula (A L R B F P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gB : G B=G P) (gR : G R=G P) (off : G F≠G P)
    (h : ℝ) (hu : h≤1) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∈trimmedDisk P B R h → H t x=x) ∧
      H 1 '' (triangleDisk B R F ∪ trimmedDisk P B R h)=clippedSquare P B R h ∧
      (∀ s t : Time, H 1 (edge (edge B R s) F t)=edge (edge B R s) (B+R-P) t) ∧
      ∃ D : Space →L[ℝ] ℝ, D (R-B)=0 ∧ D (F-B)=1 ∧
        ∀ x, H 1 x=x+max 0 (D (x-B)) • (B+R-P-F) := by
  obtain ⟨H,bH,rH,_,_⟩ := sector_separator A L R B P n ind hv hw cut ret
  let k := (2-H (F-P))/(G F-G P)
  let N := H + k • G
  let depth (x : Space) := N (x-B)
  let V := B+R-P-F
  have adjust : k*(G F-G P)=2-H (F-P) := div_mul_cancel₀ _ (sub_ne_zero.mpr off)
  have hdiff (x : Space) : H (x-B)=H (x-P)-1 := by
    rw [show x-B=(x-P)-(B-P) by abel,map_sub,bH]
  have val (x : Space) : depth x = H (x-P)-1 + k*(G x-G P) := by
    change H (x-B) + k • G (x-B) = _
    rw [hdiff,G.map_sub,gB,smul_eq_mul]
  have dp : depth P = -1 := by simp [val]
  have db : depth B = 0 := by simp [depth]
  have dr : depth R = 0 := by simp [val,rH,gR]
  have df : depth F = 1 := by rw [val,adjust]; ring
  have dV : N V=0 := by
    change N ((B+R-P)-F)=0
    rw [show (B+R-P)-F=((R-B)-(P-B))-(F-B) by abel,map_sub,map_sub]
    change depth R-depth P-depth F=0
    rw [dr,dp,df]; norm_num
  let move (s : ℝ) (x : Space) := x+(s*max 0 (depth x)) • V
  have keep (s : ℝ) (x : Space) : depth (move s x)=depth x := by
    change N (x+_ • V-B)=_
    rw [show x+(s*max 0 (depth x)) • V-B=(x-B)+(s*max 0 (depth x)) • V by abel,map_add,map_smul,dV,smul_zero,add_zero]
  have undo (s : ℝ) (x : Space) : move (-s) (move s x)=x := by
    change move s x + ((-s)*max 0 (depth (move s x))) • V = _
    rw [keep]; unfold move; rw [neg_mul,neg_smul]; abel
  have cont : Continuous (fun z : ℝ × Space => move z.1 z.2) := by
    dsimp [move,depth]; fun_prop
  let iso (t : Time) : Space ≃ₜ Space := {
    toFun := move t
    invFun := move (-t)
    left_inv := undo t
    right_inv := fun x => by simpa using! undo (-(t:ℝ)) x
    continuous_toFun := by
      have ht : Continuous (fun x : Space => ((t:ℝ),x)) := continuous_const.prodMk continuous_id
      have hc := cont.comp ht
      exact hc
    continuous_invFun := by
      have ht : Continuous (fun x : Space => (-(t:ℝ),x)) := continuous_const.prodMk continuous_id
      have hc := cont.comp ht
      exact hc }
  have same (t : Time) (x : Space) (hx : x∈trimmedDisk P B R h) : iso t x=x := by
    obtain ⟨u,v,_,_,_,hi,rfl⟩ := hx
    let z := P+u • (B-P)+v • (R-P)
    have dz : depth z = u+v-1 := by
      rw [val,show z-P=u • (B-P)+v • (R-P) by dsimp [z]; abel]
      simp [z,bH,rH,gB,gR]
    change z + ((t:ℝ)*max 0 (depth z)) • V=z
    simp [dz, max_eq_left (show u+v-1≤0 by linarith)]
  have affine (x y : Space) (t : ℝ) : depth (edge x y t)=(1-t)*depth x+t*depth y := by
    change N (edge x y t-B)=_
    rw [show edge x y t-B=(1-t) • (x-B)+t • (y-B) by unfold edge; module]
    simp [depth]
  have triangle (s t : Time) : iso 1 (edge (edge B R s) F t)=edge (edge B R s) (B+R-P) t := by
    change _ + ((1:ℝ)*max 0 (depth (edge (edge B R s) F t))) • V=_
    rw [affine,affine,db,dr,df]
    simp only [mul_zero,add_zero,zero_add,mul_one,one_mul,max_eq_right t.property.1]
    dsimp [V,edge]; module
  have ht : Continuous (fun z : Time × Space => ((z.1:ℝ),z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have htinv : Continuous (fun z : Time × Space => (-(z.1:ℝ),z.2)) :=
    (continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd
  have forward := cont.comp ht
  have inverse := cont.comp htinv
  refine ⟨iso,forward,inverse,?_,same,?_,triangle,N,dr,df,?_⟩
  · intro x; change x+((0:ℝ)*_) • V=x; simp
  · rw [←flat_faces_eq P B R hu,image_union]
    apply congrArg₂ (fun (U V : Set Space) => U ∪ V)
    · ext x; constructor
      · rintro ⟨_,⟨⟨s,t⟩,rfl⟩,rfl⟩
        exact ⟨(s,t),(triangle s t).symm⟩
      · rintro ⟨⟨s,t⟩,rfl⟩
        exact ⟨_,⟨(s,t),rfl⟩,triangle s t⟩
    · simpa using! (image_congr (g:=id) (fun x hx => same 1 x hx))

  · intro x; change x+((1:ℝ)*max 0 (N (x-B))) • V=_; rw [one_mul]

theorem flatten_smoothed_disk_faces (A L R B F P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gB : G B=G P) (gR : G R=G P) (off : G F≠G P)
    (h : ℝ) (hu : h≤1) :
    ∃ H : Time → Space ≃ₜ Space,
      Continuous (fun z : Time × Space => H z.1 z.2) ∧
      Continuous (fun z : Time × Space => (H z.1).symm z.2) ∧
      (∀ x, H 0 x=x) ∧ (∀ t x, x∈trimmedDisk P B R h → H t x=x) ∧
      H 1 '' (triangleDisk B R F ∪ trimmedDisk P B R h)=clippedSquare P B R h ∧
      ∀ s t : Time, H 1 (edge (edge B R s) F t)=edge (edge B R s) (B+R-P) t := by
  obtain ⟨H,cf,ci,initial,fixed,disk,face,_⟩ :=
    flatten_faces_with_formula A L R B F P n ind hv hw cut ret G gB gR off h hu
  exact ⟨H,cf,ci,initial,fixed,disk,face⟩

theorem flatten_smoothed_disk (A L R B F P n : Space)
    (ind : LinearIndependent ℝ ![n,B-P,R-P])
    {v w : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hw : w ∈ Ioo (0:ℝ) 1)
    (cut : P=edge L R v) (ret : P=edge A B w)
    (G : Space →L[ℝ] ℝ) (gB : G B=G P) (gR : G R=G P) (off : G F≠G P)
    (h : ℝ) (hu : h≤1) :
    AmbientIsotopicFixing (trimmedDisk P B R h)
      (triangleDisk B R F ∪ trimmedDisk P B R h) (clippedSquare P B R h) := by
  obtain ⟨H,cf,ci,start,fixed,faces,_⟩ := flatten_smoothed_disk_faces A L R B F P n ind hv hw cut ret G gB gR off h hu
  exact ⟨H,cf,ci,start,fixed,faces⟩

end Trefoil.OneHole.Extraction
