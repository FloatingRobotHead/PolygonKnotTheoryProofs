import TrexagonCompat
import Trefoil.DisplacedContraction
import Trefoil.AsymmetricSmoothing
import MarkedChordSlide
import RestoreTransverseSite

namespace Trefoil.OneHole.Extraction
open Set Filter Metric Tangle
open scoped Topology NNReal
noncomputable section
open private localized_affine from Trefoil.DisplacedContraction
open private coordinate_pair from RestoreTransverseSite

noncomputable def ReturnPreserving (R chord : Set Space) (X : Space) (S T : Set Space) : Prop :=
  ∃ H : Space ≃ₜ Space, EqOn H id R ∧ H '' chord=chord ∧
    (∀ᶠ x in 𝓝 X, H x=x) ∧ H '' S=T

theorem ReturnPreserving.trans {R chord : Set Space} {X : Space} {S T U : Set Space}
    (one : ReturnPreserving R chord X S T) (two : ReturnPreserving R chord X T U) :
    ReturnPreserving R chord X S U := by
  obtain ⟨F,ff,fc,fx,f⟩ := one
  obtain ⟨G,gf,gc,gx,g⟩ := two
  refine ⟨F.trans G,fun x hx => (congrArg G (ff hx)).trans (gf hx),?_,?_,?_⟩
  · change (G ∘ F) '' chord=chord
    rw [image_comp,fc,gc]
  · filter_upwards [fx,gx] with x h j
    exact (congrArg G h).trans j
  · change (G ∘ F) '' S=U
    rw [image_comp,f,g]

theorem ReturnPreserving.symm {R chord : Set Space} {X : Space} {S T : Set Space}
    (move : ReturnPreserving R chord X S T) : ReturnPreserving R chord X T S := by
  obtain ⟨F,fix,axis,near,im⟩ := move
  refine ⟨F.symm,fun x hx => F.symm_apply_eq.mpr (fix hx).symm,?_,
    near.mono (fun x hx => F.symm_apply_eq.mpr hx.symm),?_⟩
  · conv_lhs => rw [←axis]
    exact F.toEquiv.symm_image_image _
  · rw [←im]; exact F.toEquiv.symm_image_image _

private theorem coordinate_displacement (X : Space) (L : Space →L[ℝ] ℝ)
    {S R : Set Space} (cs : IsCompact S) (cr : IsClosed R) (apart : Disjoint S R) :
    ∃ g : Space → ℝ, ∃ C, LipschitzWith C g ∧ (∀ x∈S, g x=L (x-X)) ∧
      (∀ x∈R, g x=0) ∧ ∀ x, L (x-X)=0 → g x=0 := by
  obtain ⟨d,M,lip,on,off⟩ := localized_affine X cs cr apart
  let k (x : Space) := L (x-X)
  have lk := L.lipschitz.comp (LipschitzWith.id.sub (LipschitzWith.const X))
  let g (x : Space) := min (max (L (d x)) (min 0 (k x))) (max 0 (k x))
  refine ⟨g,_,((L.lipschitz.comp lip).max (lk.const_min 0)).min (lk.const_max 0),?_,?_,?_⟩
  · intro x hx
    simp [g,k,on x hx]
  · intro x hx
    simp [g,off x hx]
  · intro x hx
    change min (max _ (min 0 (L (x-X)))) (max 0 (L (x-X)))=0
    rw [hx]; simp

private theorem image_axis_segment {X V : Space} (L : Space →L[ℝ] ℝ) (lv : L V=1)
    (F : Space ≃ₜ Space) (along : ∀ u : ℝ, ∃ v : ℝ, F (X+u • V)=X+v • V) (a b : ℝ) :
    F '' segment ℝ (X+a • V) (X+b • V)=segment ℝ (F (X+a • V)) (F (X+b • V)) := by
  let line (z : ℝ) := X+z • V
  let f (z : ℝ) := L (F (line z)-X)
  have cont : Continuous f := by unfold f line; fun_prop
  have coord (z : ℝ) : L (line z-X)=z := by simp [line,lv]
  have inject : Function.Injective line := fun a b eq => (coord a).symm.trans ((congrArg (fun y => L (y-X)) eq).trans (coord b))
  have act (u) : F (line u)=line (f u) := by
    obtain ⟨v,hv⟩ := along u
    have val : f u=v := (congrArg (fun y => L (y-X)) hv).trans (coord v)
    exact hv.trans (congrArg line val.symm)
  have inj : Function.Injective f := fun a b h => inject (F.injective ((act a).trans ((congrArg line h).trans (act b).symm)))
  have sub (a b : ℝ) : segment ℝ (line a) (line b)=line '' uIcc a b := by
    rw [←segment_eq_uIcc,segment_eq_image,segment_eq_image,image_image]
    apply image_congr
    intro u _
    unfold line; simp only [smul_eq_mul]; module
  have im : f '' uIcc a b=uIcc (f a) (f b) := by
    rcases cont.strictMono_of_inj inj with m|m
    · exact (Subset.antisymm (image_subset_iff.mpr (fun _ hx => m.monotone.mapsTo_uIcc hx))
        (intermediate_value_uIcc cont.continuousOn))
    · exact (Subset.antisymm (image_subset_iff.mpr (fun _ hx => m.antitone.mapsTo_uIcc hx))
        (intermediate_value_uIcc cont.continuousOn))
  change F '' segment ℝ (line a) (line b)=segment ℝ (F (line a)) (F (line b))
  rw [sub,act,act,sub,←im,image_image,image_image]
  exact image_congr (fun u _ => act u)

theorem slide_corner_foot {X A B : Space} (L : Space →L[ℝ] ℝ)
    (onA : L (A-X)=1) (offB : L (B-X)=0) (k : ℝ)
    {R : Set Space} (closed : IsClosed R) (fixedA : A∈R)
    (clear : ∀ h∈Ioo (0:ℝ) 1, Disjoint (segment ℝ (edge X A h) (edge X B k)) R)
    (chord : Set Space)
    (rail : (chord ⊆ {x | L (x-X)=0}) ∨
      ∃ a b : ℝ, chord=segment ℝ (X+a • (A-X)) (X+b • (A-X)) ∧
        X+a • (A-X)∈R ∧ X+b • (A-X)∈R)
    (away : ∀ h∈Ioo (0:ℝ) 1, X∉segment ℝ (edge X A h) (edge X B k))
    {i j : ℝ} (hi : i∈Ioo (0:ℝ) 1) (hj : j∈Ioo (0:ℝ) 1) :
    ReturnPreserving R chord X (cornerWithFeet X A B i k) (cornerWithFeet X A B j k) := by
  let V := A-X
  let line (h : ℝ) := X+h • V
  have lineEq (h : ℝ) : edge X A h=line h := by unfold line V edge; module
  have endA : A=line 1 := by simp [line,V]
  let Q := edge X B k
  have q0 : L (Q-X)=0 := by
    rw [show Q-X=k • (B-X) by unfold Q edge; module,map_smul,offB,smul_zero]
  let P (h j : ℝ) := ReturnPreserving R chord X (cornerWithFeet X A B h k) (cornerWithFeet X A B j k)
  apply isPreconnected_Ioo.induction₂ P _ (fun _ _ _ _ _ _ h j => h.trans j) (fun _ _ _ _ h => h.symm) hi hj
  intro h hh
  let S := segment ℝ (line h) Q
  have cs : IsCompact S := by
    unfold S; rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  have dis : Disjoint S R := by change Disjoint (segment ℝ (line h) Q) R; rw [←lineEq]; exact clear h hh
  have noX : X∉S := by change X∉segment ℝ (line h) Q; rw [←lineEq]; exact away h hh
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp (cs.isClosed.isOpen_compl.mem_nhds noX)
  let M := R ∪ closedBall X (δ/2)
  have safe : Disjoint S M := Set.disjoint_union_right.mpr ⟨dis,Set.disjoint_left.mpr
    (fun x hx hx' => ball ((mem_closedBall.mp hx').trans_lt (half_lt_self dp)) hx)⟩
  obtain ⟨g,C,lg,cap,fix,plane⟩ := coordinate_displacement X L cs (closed.union isClosed_closedBall) safe
  let w : ℝ →L[ℝ] Space := (1 : ℝ →L[ℝ] ℝ).smulRight V
  let D (x : Space) := g x • V
  have lip : LipschitzWith (‖w‖₊*C) D := w.lipschitz.comp lg
  let K := ‖w‖₊*C
  have small : ∀ᶠ y in 𝓝 h, |(y-h)/h| * (K:ℝ)<1 := by
    apply (show Continuous (fun y : ℝ => |(y-h)/h| * (K:ℝ)) by fun_prop).continuousAt.eventually_lt_const
    simp
  filter_upwards [small.filter_mono nhdsWithin_le_nhds] with y bound
  let b := (y-h)/h
  let m := ‖b‖₊*K
  have short : m<1 := NNReal.coe_lt_coe.mp (by change ‖b‖*(K:ℝ)<1; rw [Real.norm_eq_abs]; exact bound)
  have lB : LipschitzWith ‖b‖₊ (fun x : Space => b • x) :=
    LipschitzWith.of_dist_le_mul (fun x y => by simp [dist_eq_norm,←smul_sub,norm_smul])
  obtain ⟨J,_,_,action⟩ := small_displacement_motion short (lB.comp lip)
  let F := J 1
  have moves (x : Space) : F x=x+(b*g x) • V := by
    simpa [F,D,smul_smul] using! action 1 x
  have same (x : Space) (hx : x∈M ∨ L (x-X)=0) : F x=x := by
    rw [moves,hx.elim (fix x) (plane x)]; simp
  have keep : EqOn F id R := fun x hx => same x (.inl (.inl hx))
  have axis (u : ℝ) : ∃ v : ℝ, F (line u)=line v := by
    refine ⟨u+b*g (line u),?_⟩
    rw [moves]; unfold line; module
  have core : F '' chord=chord := by
    rcases rail with flat|⟨a,d,rfl,fa,fd⟩
    · exact EqOn.image_eq_self (fun x hx => same x (.inr (flat hx)))
    · rw [image_axis_segment L onA F axis,keep fa,keep fd]; rfl
  have hit (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : F (edge (line h) Q t)=edge (line y) Q t := by
    have mem : edge (line h) Q t∈S := (segment_eq_image ℝ _ _).ge ⟨t,ht,rfl⟩
    have height : L (edge (line h) Q t-X)=(1-t)*h := by
      rw [show edge (line h) Q t-X=((1-t)*h) • V+t • (Q-X) by unfold edge line; module]
      simp [V,onA,q0]
    rw [moves,cap _ mem,height,show b*((1-t)*h)=(1-t)*(y-h) by dsimp [b]; field_simp [hh.1.ne'] <;> ring]
    unfold edge line; module
  have foot : F (line h)=line y := by simpa [edge] using! hit 0 (left_mem_Icc.mpr zero_le_one)
  have capImage : F '' S=segment ℝ (line y) Q := by
    unfold S; rw [segment_eq_image,segment_eq_image,image_image]; apply image_congr; exact hit
  have arm : F '' segment ℝ A (line h)=segment ℝ A (line y) := by
    have im := image_axis_segment L onA F axis 1 h
    change F '' segment ℝ (line 1) (line h)=segment ℝ (F (line 1)) (F (line h)) at im
    rw [←endA,show F A=A from keep fixedA,foot] at im; exact im
  have other : EqOn F id (segment ℝ B Q) := by
    rintro x hx
    obtain ⟨t,_,rfl⟩ := (segment_eq_image ℝ B Q).le hx
    apply same _ (.inr ?_)
    rw [show (1-t) • B+t • Q-X=(1-t) • (B-X)+t • (Q-X) by module]
    simp [offB,q0]
  refine ⟨F,keep,core,?_,?_⟩
  · filter_upwards [ball_mem_nhds X (half_pos dp)] with x hx
    exact same x (.inl (.inr (ball_subset_closedBall hx)))
  · unfold cornerWithFeet
    rw [lineEq,lineEq,image_union,image_union,arm,other.image_eq_self,capImage]

end
end Trefoil.OneHole.Extraction
