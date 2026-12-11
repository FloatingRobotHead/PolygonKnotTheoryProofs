import TrexagonCompat
import AsymmetricCorner

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section
open private corner_projection from Trefoil.SmoothingIsotopy

private theorem cap_graph_in_triangle {X A B : Space} {α β x q : ℝ}
    (ap : 0<α) (bp : 0<β) (lo : |x|≤q) (hi : q≤capLine α β x) :
    X+((q-x)/2) • (A-X)+((q+x)/2) • (B-X) ∈ capTriangle X A B α β := by
  refine ⟨(q-x)/2,(q+x)/2,?_,?_,?_,rfl⟩
  · linarith [le_abs_self x]
  · linarith [neg_le_abs x]
  · have eq : (q-x)/2/α+(q+x)/2/β =
        ((α+β)*q+(α-β)*x)/(2*α*β) := by field_simp [ap.ne',bp.ne'] <;> ring
    rw [eq]
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) ap) bp)).mpr
    have h := (le_div_iff₀ (add_pos ap bp)).mp hi
    nlinarith

theorem asymmetric_cap_isotopy {X A B velocity : Space} {α β h : ℝ}
    (ha : α∈Ioo (0:ℝ) 1) (hb : β∈Ioo (0:ℝ) 1)
    (hp : 0<h) (small : h≤min α β)
    (ind : LinearIndependent ℝ ![velocity,A-X,B-X])
    {R : Set Space} (closed : IsClosed R)
    (clear : Disjoint (capTriangle X A B α β) R) :
    AmbientIsotopicFixing R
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
  have iso := profile_interpolation_isotopy X U V p pu pv f g (-α) β 1
    zero_le_one bound supported closed (clear.mono_left strip)
  have first : profileArc X U V f=asymmetricCorner X A B α β := by
    funext x
    dsimp [profileArc,U,V,f,asymmetricCorner]
    module
  have second : profileArc X U V g=cornerArc X A B h := by
    funext x
    dsimp [profileArc,U,V,g,cornerArc]
    module
  simpa only [first,second] using! iso

end
end Trefoil.Tangle
