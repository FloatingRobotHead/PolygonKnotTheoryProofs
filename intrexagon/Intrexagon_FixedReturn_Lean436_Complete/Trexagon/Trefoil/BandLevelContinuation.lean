import TrexagonCompat
import Trefoil.TangleWinding
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UrysohnsLemma

namespace Trefoil.Tangle
open Set Filter Metric
open scoped Topology
noncomputable section

private theorem angle_endpoint (θ : C(Time,ℝ)) (start : θ 0=0) (finish : θ 1≠0)
    (positive : ∀ x : Time, 0<x.val → x.val<1 → 0<Real.sin (θ x)) : 0<θ 1 := by
  by_contra! nonpos
  have neg := lt_of_le_of_ne nonpos finish
  let b := max (θ 1/2) (-Real.pi/2)
  have nb : b<0 := max_lt (by linarith) (by linarith [Real.pi_pos])
  have fb : θ 1<b := (show θ 1<θ 1/2 by linarith).trans_le (le_max_left ..)
  have low : -Real.pi<b := (show -Real.pi< -Real.pi/2 by linarith [Real.pi_pos]).trans_le (le_max_right ..)
  obtain ⟨x,hx⟩ := intermediate_value_univ (1:Time) 0 θ.continuous ⟨fb.le,start ▸ nb.le⟩
  have h0 : 0<x.val := lt_of_le_of_ne x.property.1 (fun eq => by
    rw [show x=0 from Subtype.ext eq.symm,start] at hx; exact nb.ne hx.symm)
  have h1 : x.val<1 := lt_of_le_of_ne x.property.2 (fun eq => by
    rw [show x=1 from Subtype.ext eq] at hx; exact fb.ne hx)
  have sinP := positive x h0 h1
  rw [hx] at sinP
  exact (not_lt_of_ge sinP.le) (Real.sin_neg_of_neg_of_neg_pi_lt nb low)

private theorem rectangle_zero (f g : C(Time × Time,ℝ))
    (left : ∀ y, f (0,y)<0) (right : ∀ y, 0<f (1,y))
    (bottom : ∀ x, g (x,0)<0) (top : ∀ x, 0<g (x,1)) :
    ∃ p, f p=0 ∧ g p=0 := by
  by_contra! no
  let h (p : Time × Time) := p.1.val*(1-p.1.val)*g p
  have ch : Continuous h := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul g.continuous
  let F : C(Time × Time,ℂ) := ⟨fun p => ⟨f p,h p⟩,
    Complex.equivRealProdCLM.symm.continuous.comp (f.continuous.prodMk ch)⟩
  have nz (p : Time × Time) : F p≠0 := by
    intro eq
    have re : f p=0 := congrArg Complex.re eq
    have im : h p=0 := congrArg Complex.im eq
    rcases eq_or_ne p.1 0 with b|b
    · exact (left p.2).ne (by simpa [←b] using! re)
    rcases eq_or_ne p.1 1 with b'|b'
    · exact (right p.2).ne' (by simpa [←b'] using! re)
    have hp : 0<p.1.val := lt_of_le_of_ne p.1.property.1 (fun e => b (Subtype.ext e.symm))
    have small : p.1.val<1 := lt_of_le_of_ne p.1.property.2 (fun e => b' (Subtype.ext e))
    exact no p re ((mul_eq_zero.mp im).resolve_left (mul_pos hp (sub_pos.mpr small)).ne')
  obtain ⟨L,expL,L0,_⟩ := lift_normal_motion F nz
  let θ (p : Time × Time) := (L p).im
  have leftF (y : Time) : F (0,y)=(f (0,y):ℂ) := by apply Complex.ext <;> simp [F,h]
  have im (x y : Time) : Real.exp (L (x,y)).re*Real.sin (θ (x,y))*f (0,y)=h (x,y) := by
    have eq := congrArg Complex.im (expL (x,y))
    rw [leftF] at eq
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.exp_im] using! eq
  have endNZ (y : Time) : θ (1,y)≠0 := by
    intro zero
    have eq := congrArg Complex.re (expL (1,y))
    rw [leftF] at eq
    change (L (1,y)).im=0 at zero
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_re,zero,Real.cos_zero,mul_one] at eq
    exact (not_lt_of_ge ((right y).trans_eq eq.symm).le) (mul_neg_of_pos_of_neg (Real.exp_pos _) (left y))
  let row (y : Time) : C(Time,ℝ) := ⟨fun x => θ (x,y),Complex.continuous_im.comp (L.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have row0 (y) : row y 0=0 := by change (L (0,y)).im=0; rw [L0]; rfl
  have lower : 0<row 0 1 := by
    apply angle_endpoint _ (row0 _) (endNZ _)
    intro x xp x1
    have e := im x 0
    have sign : h (x,0)<0 := mul_neg_of_pos_of_neg (mul_pos xp (sub_pos.mpr x1)) (bottom x)
    by_contra! wrong
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le wrong) (left 0).le)) (e.trans_lt sign)
  have upper : 0<(-row 1) 1 := by
    apply angle_endpoint _ (by simp [row0]) (neg_ne_zero.mpr (endNZ _))
    intro x xp x1
    have e := im x 1
    have sign : 0<h (x,1) := mul_pos (mul_pos xp (sub_pos.mpr x1)) (top x)
    have neg : Real.sin (θ (x,1))<0 := by
      by_contra! wrong
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le wrong) (left 1).le)) (sign.trans_eq e.symm)
    simpa [Real.sin_neg] using! (neg_pos.mpr neg)
  have changeY : Continuous (fun y : Time => θ (1,y)) := Complex.continuous_im.comp
    (L.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨y,zero⟩ := intermediate_value_univ (1:Time) 0 changeY (show (0:ℝ)∈Icc (θ (1,1)) (θ (1,0)) from
    ⟨(neg_pos.mp upper).le,lower.le⟩)
  exact endNZ y zero

private theorem partition_components {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A B : Set X} (ac : IsClosed A) (bc : IsClosed B)
    (apart : ∀ x∈A, ∀ y∈B, y∉connectedComponent x) :
    ∃ V : Set X, IsClopen V ∧ A⊆V ∧ B⊆Vᶜ := by
  classical
  let q := (ConnectedComponents.mk : X → ConnectedComponents X)
  have cq : Continuous q := ConnectedComponents.continuous_coe
  letI : CompactSpace (ConnectedComponents X) := ⟨by
    rw [←(ConnectedComponents.surjective_coe (α:=X)).range_eq]
    exact isCompact_range cq⟩
  have away : Disjoint (q '' A) (q '' B) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact apart x hx y hy (ConnectedComponents.coe_eq_coe'.mp eq)
  let P := q '' A
  let T := q '' B
  have compact : IsCompact P := ac.isCompact.image cq
  have closed : IsClosed T := (bc.isCompact.image cq).isClosed
  have neighborhoods (x : P) := compact_exists_isClopen_in_isOpen closed.isOpen_compl
    (away.subset_compl_right x.property)
  choose U cl mem dis using neighborhoods
  obtain ⟨F,cover⟩ := compact.elim_finite_subcover U (fun x => (cl x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  let W := ⋃ x∈F, U x
  have cw : IsClopen W := isClopen_biUnion_finset (fun x _ => cl x)
  exact ⟨q ⁻¹' W,cw.preimage cq,fun x hx => cover (mem_image_of_mem q hx),fun x hx h => by
    obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp (show q x∈W from h)
    exact dis j hj (mem_image_of_mem q hx)⟩

theorem connected_level_across_band (f : C(Time × Time,ℝ))
    (left : ∀ y, f (0,y)<0) (right : ∀ y, 0<f (1,y)) :
    ∃ S : Set (Time × Time), IsCompact S ∧ IsConnected S ∧ (∀ p∈S, f p=0) ∧
      (∃ x : Time, (x,0)∈S) ∧ ∃ x : Time, (x,1)∈S := by
  classical
  let Z := {p : Time × Time | f p=0}
  have closed : IsClosed Z := isClosed_eq f.continuous continuous_const
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp closed.isCompact
  let A : Set Z := {p | p.val.2=0}
  let B : Set Z := {p | p.val.2=1}
  have aclosed : IsClosed A := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have bclosed : IsClosed B := isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  by_contra no
  have apart (x : Z) (hx : x∈A) (y : Z) (hy : y∈B) (join : y∈connectedComponent x) : False := by
    apply no
    refine ⟨Subtype.val '' connectedComponent x,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_,?_⟩
    · rintro _ ⟨p,_,rfl⟩; exact p.property
    · exact ⟨x.val.1,x,mem_connectedComponent,Prod.ext rfl hx⟩
    · exact ⟨y.val.1,y,join,Prod.ext rfl hy⟩
  obtain ⟨V,cl,first,last⟩ := partition_components aclosed bclosed apart
  let low := (Subtype.val '' V : Set (Time × Time)) ∪ {p | p.2=0}
  let high := (Subtype.val '' Vᶜ : Set (Time × Time)) ∪ {p | p.2=1}
  have lc : IsClosed low := (cl.isClosed.isCompact.image continuous_subtype_val).isClosed.union
    (isClosed_eq continuous_snd continuous_const)
  have hc : IsClosed high := (cl.compl.isClosed.isCompact.image continuous_subtype_val).isClosed.union
    (isClosed_eq continuous_snd continuous_const)
  have disjoint : Disjoint low high := by
    apply Set.disjoint_left.mpr
    intro p lo hi
    rcases lo with ⟨x,hx,rfl⟩|lo
    · rcases hi with ⟨y,hy,eq⟩|hi
      · exact hy ((Subtype.ext eq : y=x) ▸ hx)
      · exact last hi hx
    · rcases hi with ⟨y,hy,rfl⟩|hi
      · exact hy (first lo)
      · exact zero_ne_one ((show p.2=0 from lo).symm.trans hi)
  obtain ⟨w,w0,w1,_⟩ := exists_continuous_zero_one_of_isClosed lc hc disjoint
  let g : C(Time × Time,ℝ) := ⟨fun p => 2*w p-1,(continuous_const.mul w.continuous).sub continuous_const⟩
  obtain ⟨p,z,eq⟩ := rectangle_zero f g left right
    (fun x => by change 2*w (x,0)-1<0; rw [w0 (show (x,0)∈low from .inr rfl)]; norm_num)
    (fun x => by change 0<2*w (x,1)-1; rw [w1 (show (x,1)∈high from .inr rfl)]; norm_num)
  change 2*w p-1=0 at eq
  by_cases h : (⟨p,z⟩ : Z)∈V
  · rw [w0 (show p∈low from .inl ⟨⟨p,z⟩,h,rfl⟩)] at eq; norm_num at eq
  · rw [w1 (show p∈high from .inl ⟨⟨p,z⟩,h,rfl⟩)] at eq; norm_num at eq

end
end Trefoil.Tangle
