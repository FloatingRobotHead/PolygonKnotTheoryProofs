import TrexagonCompat
import AsymmetricCapIsotopy

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private corner_projection from Trefoil.SmoothingIsotopy
open private cap_graph_in_triangle from AsymmetricCapIsotopy

theorem asymmetric_cap_isotopy_fixing_gap {X A B velocity : Space} {α β h : ℝ}
    (ha : α∈Ioo (0:ℝ) 1) (hb : β∈Ioo (0:ℝ) 1)
    (hp : 0<h) (small : h≤min α β)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X])
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (capTriangle X A B α β) R) :
    ∃ δ>0, AmbientIsotopicFixing (R ∪ closedBall X δ)
      (asymmetricCorner X A B α β '' Icc (-1:ℝ) 1)
      (cornerArc X A B h '' Icc (-1:ℝ) 1) := by
  let f := capProfile α β
  let g : C(ℝ,ℝ) := ⟨fun x => max |x| h,by fun_prop⟩
  let U := (1/2:ℝ) • ((B-X)-(A-X))
  let V := (1/2:ℝ) • ((A-X)+(B-X))
  obtain ⟨p,pa,pb⟩ := corner_projection X A B velocity ind
  have pu : p U=1 := by
    change p ((1/2:ℝ) • ((B-X)-(A-X)))=1
    rw [map_smul,map_sub,pb,pa]
    norm_num
  have pv : p V=0 := by
    change p ((1/2:ℝ) • ((A-X)+(B-X)))=0
    rw [map_smul,map_add,pa,pb]
    norm_num
  have hα := small.trans (min_le_left α β)
  have hβ := small.trans (min_le_right α β)
  have supported (x : ℝ) (out : x∉Icc (-α) β) : f x=g x := by
    simp only [mem_Icc,not_and_or,not_le] at out
    rcases out with left|right
    · have eq := capProfile_left ha.1 hb.1 left.le
      change capProfile α β x=max |x| h
      rw [eq,abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    · have eq := capProfile_right ha.1 hb.1 right.le
      change capProfile α β x=max |x| h
      rw [eq,abs_of_nonneg (by linarith),max_eq_left (by linarith)]
  have bounds (x : ℝ) (inside : x∈Icc (-α) β) :
      |x|≤g x ∧ g x≤f x ∧ f x≤1 := by
    have hi := capLine_bounded ha.1 hb.1 inside hα hβ ha.2.le hb.2.le
    change |x|≤max |x| h ∧ max |x| h≤capProfile α β x ∧ capProfile α β x≤1
    rw [capProfile_middle ha.1 hb.1 inside]
    exact ⟨le_max_left ..,max_le (capLine_above_abs ha.1 hb.1 inside) hi.1,hi.2⟩
  have bound (x : ℝ) : |g x-f x|≤1 := by
    by_cases inside : x∈Icc (-α) β
    · have h := bounds x inside
      apply abs_le.mpr
      constructor <;> linarith [abs_nonneg x]
    · rw [supported x inside,sub_self,abs_zero]
      norm_num
  have strip : profileStrip X U V f g (-α) β ⊆ capTriangle X A B α β := by
    rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    let q := (1-t)*f x+t*g x
    have fs : f x=capLine α β x := capProfile_middle ha.1 hb.1 hx
    obtain ⟨gl,gf,_⟩ := bounds x hx
    have fl : |x|≤f x := le_max_left ..
    have lo : |x|≤q := by
      dsimp [q]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr fl),
        mul_nonneg ht.1 (sub_nonneg.mpr gl)]
    have hi : q≤capLine α β x := by
      dsimp [q]
      rw [←fs]
      nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr gf)]
    have geom := cap_graph_in_triangle (X:=X) (A:=A) (B:=B) ha.1 hb.1 lo hi
    convert! geom using 1
    dsimp [profileArc,U,V,q]
    module
  let S := profileStrip X U V f g (-α) β
  have compact : IsCompact S := by
    apply (isCompact_Icc.prod isCompact_Icc).image
    dsimp [profileArc]
    fun_prop
  let basis := basisOfLinearIndependentOfCardEqFinrank ind
    (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3)=Module.finrank ℝ Space)
  have bv : (basis : Fin 3 → Space)=![velocity,A-X,B-X] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  let N : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (basis.coord 1+basis.coord 2)
  have na : N (A-X)=1 := by
    change (basis.coord 1) (![velocity,A-X,B-X] 1)+(basis.coord 2) (![velocity,A-X,B-X] 1)=1
    rw [←bv]
    simp
  have nb : N (B-X)=1 := by
    change (basis.coord 1) (![velocity,A-X,B-X] 2)+(basis.coord 2) (![velocity,A-X,B-X] 2)=1
    rw [←bv]
    simp
  have nu : N U=0 := by
    dsimp [U]; rw [map_smul,map_sub,na,nb]; norm_num
  have nv : N V=1 := by
    dsimp [V]; rw [map_smul,map_add,na,nb]; norm_num
  have noCenter : X∉S := by
    rintro ⟨⟨t,x⟩,⟨ht,hx⟩,equal⟩
    have upper := (bounds x hx).2.1
    have lower : h≤g x := le_max_right ..
    have positive : 0<(1-t)*f x+t*g x := by
      have fg : h≤f x := lower.trans upper
      have one := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr fg)
      have two := mul_nonneg ht.1 (sub_nonneg.mpr lower)
      nlinarith
    have level := congrArg N equal
    change N (X+x • U+((1-t)*f x+t*g x) • V)=N X at level
    simp only [map_add,map_smul,nu,nv,smul_eq_mul,mul_zero,mul_one,add_zero] at level
    linarith
  obtain ⟨d,dp,gap⟩ := Metric.mem_nhds_iff.mp (compact.isClosed.isOpen_compl.mem_nhds noCenter)
  have safeBall : Disjoint S (closedBall X (d/2)) := by
    apply Set.disjoint_left.mpr
    intro y inStrip inBall
    exact gap ((show dist y X≤d/2 from inBall).trans_lt (half_lt_self dp)) inStrip
  have iso := profile_interpolation_isotopy X U V p pu pv f g (-α) β 1
    zero_le_one bound supported (closed.union isClosed_closedBall)
    (disjoint_union_right.mpr ⟨clear.mono_left strip,safeBall⟩)
  have first : profileArc X U V f=asymmetricCorner X A B α β := by
    funext x
    dsimp [profileArc,U,V,f,asymmetricCorner]
    module
  have second : profileArc X U V g=cornerArc X A B h := by
    funext x
    dsimp [profileArc,U,V,g,cornerArc]
    module
  exact ⟨d/2,half_pos dp,by simpa only [first,second] using! iso⟩

end
end Trefoil.Tangle
