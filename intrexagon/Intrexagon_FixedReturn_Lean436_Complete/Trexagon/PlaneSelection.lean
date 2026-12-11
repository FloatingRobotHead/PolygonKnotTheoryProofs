import TrexagonCompat
import Trefoil.GenericContacts
import GoodPlaneExtraction
import Mathlib.MeasureTheory.Function.Jacobian

namespace Trefoil.OneHole.Extraction
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology

theorem trisecant_pairs_null (K : AnalyticKnot) (np : ¬ LiesInPlane K) :
    ∃ S : Set (ℝ × ℝ), volume S=0 ∧
    ∀ a b u z, z∈Ioo (0:ℝ) 1 → K.curve u=edge (K.curve a) (K.curve b) z →
      K.curve u≠K.curve a → ¬endpointTangent K a u → (a,b)∈S := by
  classical
  obtain ⟨charts,count,covers⟩ := isOpen_iUnion_countable (fun c : IncidenceChart K => c.domain)
    (fun c => c.openDomain)
  let zeros (c : IncidenceChart K) := {p∈c.I ×ˢ c.J | c.residual p=0}
  have null (c : IncidenceChart K) : volume (zeros c)=0 := by
    let T := c.I ×ˢ c.J
    have M : MeasurableSet T := (c.openI.prod c.openJ).measurableSet
    have cont : Continuous (fun p : T => c.residual p.val) :=
      continuousOn_iff_continuous_restrict.mp c.analyticResidual.continuousOn
    have meas : MeasurableSet (zeros c) := by
      have eq : zeros c=Subtype.val '' {p : T | c.residual p.val=0} := by
        ext x; exact ⟨fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩,fun ⟨t,h,e⟩ => e ▸ ⟨t.property,h⟩⟩
      rw [eq]; exact (MeasurableEmbedding.subtype_coe M).measurableSet_image.mpr
        (isClosed_eq cont continuous_const).measurableSet
    rw [MeasureTheory.Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null meas
    filter_upwards [(c.countable_exceptional np).ae_notMem (volume : Measure ℝ)] with a ha
    change volume (Prod.mk a ⁻¹' zeros c)=0
    by_cases inI : a∈c.I
    · obtain ⟨b,hb,ne⟩ : ∃ b∈c.J, c.residual (a,b)≠0 := by
        by_contra! H; exact ha ⟨inI,H⟩
      have analytic : AnalyticOnNhd ℝ (fun t => c.residual (a,t)) c.J := fun t ht =>
        (c.analyticResidual (a,t) ⟨inI,ht⟩).comp (f:=fun t : ℝ => (a,t)) (analyticAt_const.prod analyticAt_id)
      apply ((countable_analytic_zeros analytic c.connJ ⟨b,hb,ne⟩).mono ?_).measure_zero
      intro t ht; exact ⟨ht.1.2,ht.2⟩
    · have empty : Prod.mk a ⁻¹' zeros c=∅ := eq_empty_iff_forall_notMem.mpr (fun _ h => inI h.1.1)
      simp [empty]
  refine ⟨⋃ c∈charts, zeros c,(measure_biUnion_null_iff count).mpr (fun c _ => null c),?_⟩
  intro a b u z hz hit diff reg
  obtain ⟨c,h⟩ := incidence_chart_of_distinct K diff hz hit reg
  have H : (a,!₂[b,u,z])∈⋃ c : IncidenceChart K, c.domain := mem_iUnion.mpr ⟨c,h⟩
  rw [←covers] at H
  obtain ⟨d,dm,din⟩ := mem_iUnion₂.mp H
  exact mem_iUnion₂.mpr ⟨d,dm,d.inBox _ din,sub_eq_zero.mpr (d.fits _ din hit)⟩

abbrev PlaneParams := (ℝ × ℝ) × ℝ

noncomputable def cutNormal (X Y Z : Space →L[ℝ] ℝ) (p : PlaneParams) : Space →L[ℝ] ℝ :=
  Z+p.1.1 • X+p.1.2 • Y

private theorem normal_value (X Y Z : Space →L[ℝ] ℝ) (p : PlaneParams) (v : Space) :
    cutNormal X Y Z p v=Z v+p.1.1*X v+p.1.2*Y v := rfl

private theorem pencils_null (X Y Z : Space →L[ℝ] ℝ)
    (separate : ∀ v, X v=0 → Y v=0 → Z v=0 → v=0)
    (A D : ℝ × ℝ → Space) (dA : Differentiable ℝ A) (dD : Differentiable ℝ D)
    (S : Set (ℝ × ℝ)) (null : volume S=0) :
    ∃ B : Set PlaneParams, volume B=0 ∧ ∀ s∈S, ∀ p : PlaneParams, D s≠0 →
      cutNormal X Y Z p (D s)=0 → cutNormal X Y Z p (A s)=p.2 → p∈B := by
  let param (swap : Bool) (u : PlaneParams) : PlaneParams :=
    let s := u.1
    let k := u.2
    let m := if swap then (-(Z (D s)+k*X (D s)))/(Y (D s))
             else (-(Z (D s)+k*Y (D s)))/(X (D s))
    let p := if swap then (k,m) else (m,k)
    (p,Z (A s)+p.1*X (A s)+p.2*Y (A s))
  let dom (swap : Bool) : Set PlaneParams :=
    {u | u.1∈S ∧ (if swap then Y (D u.1) else X (D u.1))≠0}
  have nz (sw : Bool) : volume (dom sw)=0 := by
    apply measure_mono_null (s := dom sw) (t:=(S ×ˢ (univ : Set ℝ))) (fun u hu => ⟨hu.1,trivial⟩)
    rw [Measure.volume_eq_prod,Measure.prod_prod,null,zero_mul]
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  haveI : (volume : Measure PlaneParams).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have imageNull (sw : Bool) : volume (param sw '' dom sw)=0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ _ (nz sw)
    intro u hu
    apply DifferentiableAt.differentiableWithinAt
    have obsD (N : Space →L[ℝ] ℝ) : DifferentiableAt ℝ (fun q : PlaneParams => N (D q.1)) u :=
      (N.differentiableAt.comp u ((dD u.1).comp u differentiableAt_fst))
    have obsA (N : Space →L[ℝ] ℝ) : DifferentiableAt ℝ (fun q : PlaneParams => N (A q.1)) u :=
      (N.differentiableAt.comp u ((dA u.1).comp u differentiableAt_fst))
    cases sw
    · have m := ((obsD Z).add (differentiableAt_snd.mul (obsD Y))).neg.mul ((hasDerivAt_inv (show X (D u.1)≠0 from hu.2)).differentiableAt.comp u (obsD X))
      simpa only [param,div_eq_mul_inv, Bool.false_eq_true,if_false] using! (m.prodMk differentiableAt_snd).prodMk (((obsA Z).add (m.mul (obsA X))).add (differentiableAt_snd.mul (obsA Y)))
    · have m := ((obsD Z).add (differentiableAt_snd.mul (obsD X))).neg.mul ((hasDerivAt_inv (show Y (D u.1)≠0 from hu.2)).differentiableAt.comp u (obsD Y))
      simpa only [param,div_eq_mul_inv,if_true] using! (differentiableAt_snd.prodMk m).prodMk (((obsA Z).add (differentiableAt_snd.mul (obsA X))).add (m.mul (obsA Y)))
  refine ⟨(param false '' dom false) ∪ (param true '' dom true),
    measure_union_null (imageNull false) (imageNull true),?_⟩
  intro s hs p ne dir level
  rw [normal_value] at dir level
  by_cases dx : X (D s)=0
  · have dy : Y (D s)≠0 := by intro y; exact ne (separate _ dx y (by simpa [dx,y] using! dir))
    have m : -(Z (D s)+p.1.1*X (D s))/Y (D s)=p.1.2 := (div_eq_iff dy).mpr (by linarith)
    exact Or.inr ⟨(s,p.1.1),⟨hs,dy⟩,by simp only [param,if_true,Bool.false_eq_true,if_false,m,level]⟩
  · have m : -(Z (D s)+p.1.2*Y (D s))/X (D s)=p.1.1 := (div_eq_iff dx).mpr (by linarith)
    exact Or.inl ⟨(s,p.1.2),⟨hs,dx⟩,by simp only [param,if_true,Bool.false_eq_true,if_false,m,level]⟩

private theorem middle_of_dependent {A B C : Space} (ba : B≠A) (ca : C≠A) (cb : C≠B)
    (dep : ¬LinearIndependent ℝ ![B-A,C-A]) :
    (∃ t∈Ioo (0:ℝ) 1, B=edge A C t) ∨ (∃ t∈Ioo (0:ℝ) 1, C=edge A B t) ∨
    (∃ t∈Ioo (0:ℝ) 1, A=edge B C t) := by
  obtain ⟨k,eq⟩ : ∃ k : ℝ, k • (C-A)=B-A := by
    by_contra! n
    exact dep (linearIndependent_fin2.mpr ⟨sub_ne_zero.mpr ca,n⟩)
  have form : B=A+k • (C-A) := by rw [eq]; abel
  have k0 : k≠0 := by rintro rfl; exact ba (by simpa using! form)
  have k1 : k≠1 := by rintro rfl; exact cb (by simpa using! form.symm)
  rcases lt_or_gt_of_ne k0 with neg|pos
  · let t := -k/(1-k)
    have den : 0<1-k := by linarith
    have ident : t*(1-k) = -k := div_mul_cancel₀ _ den.ne'
    refine Or.inr (.inr ⟨t,⟨div_pos (neg_pos.mpr neg) den,(div_lt_one den).mpr (by linarith)⟩,?_⟩)
    calc
      A = A+((1-t)*k+t) • (C-A) := by rw [show (1-t)*k+t=0 by linarith only [ident],zero_smul,add_zero]
      _ = edge B C t := by rw [form]; unfold edge; module
  · rcases lt_or_gt_of_ne k1 with small|large
    · exact Or.inl ⟨k,⟨pos,small⟩,by rw [form]; unfold edge; module⟩
    · refine Or.inr (.inl ⟨k⁻¹,⟨inv_pos.mpr pos,inv_lt_one_of_one_lt₀ large⟩,?_⟩)
      calc
        C = A+(k⁻¹*k) • (C-A) := by rw [inv_mul_cancel₀ k0,one_smul]; abel
        _ = edge A B k⁻¹ := by rw [form]; unfold edge; module

theorem almost_every_plane_good (K : AnalyticKnot) (np : ¬ LiesInPlane K)
    (X Y Z : Space →L[ℝ] ℝ) (separate : ∀ v, X v=0 → Y v=0 → Z v=0 → v=0) :
    ∀ᵐ p : PlaneParams, ∃ G : GoodCut K, G.normal=cutNormal X Y Z p ∧ G.level=p.2 := by
  have dK : Differentiable ℝ K.curve := fun t => (K.analytic t trivial).differentiableAt
  have dV : Differentiable ℝ (deriv K.curve) := fun t => (K.analytic t trivial).deriv.differentiableAt
  obtain ⟨S,nS,inc⟩ := trisecant_pairs_null K np
  obtain ⟨B,nB,cover⟩ := pencils_null X Y Z separate (fun s => K.curve s.1)
    (fun s => K.curve s.2-K.curve s.1) (by fun_prop) (by fun_prop) S nS
  let T : Set (ℝ × ℝ) := univ ×ˢ ({0} : Set ℝ)
  have nT : volume T=0 := by simp [T,Measure.volume_eq_prod,Measure.prod_prod]
  obtain ⟨L,nL,tang⟩ := pencils_null X Y Z separate (fun s => K.curve s.1)
    (fun s => deriv K.curve s.1) (by fun_prop) (by fun_prop) T nT
  have avoid (s : Set PlaneParams) (h : volume s=0) : ∀ᵐ p : PlaneParams, p∉s := by
    simpa only [ae_iff,Classical.not_not] using! h
  filter_upwards [avoid B nB,avoid L nL] with p noTri noTan
  let N := cutNormal X Y Z p
  have trans (u : ℝ) (h : N (K.curve u)=p.2) : N (deriv K.curve u)≠0 :=
    fun flat => noTan (tang (u,0) ⟨trivial,rfl⟩ p (K.regular u) flat h)
  have miss (a b u : ℝ) (ha : N (K.curve a)=p.2) (hb : N (K.curve b)=p.2)
      (hu : N (K.curve u)=p.2) (du : K.curve u≠K.curve a) (db : K.curve b≠K.curve a)
      (h : ∃ t∈Ioo (0:ℝ) 1, K.curve u=edge (K.curve a) (K.curve b) t) : False := by
    obtain ⟨z,hz,eq⟩ := h
    have reg : ¬endpointTangent K a u := by
      rintro ⟨k,hk⟩
      have c := congrArg N hk
      rw [map_sub,ha,hu,sub_self,map_smul] at c
      have zero := (mul_eq_zero.mp c.symm).resolve_right (trans u hu)
      exact du (sub_eq_zero.mp (by simpa [zero] using! hk))
    exact noTri (cover (a,b) (inc a b u z hz eq du reg) p (sub_ne_zero.mpr db)
      (by change N (_-_)=0; rw [map_sub,ha,hb,sub_self]) ha)
  refine ⟨⟨N,p.2,trans,?_⟩,rfl,rfl⟩
  intro a b c ha hb hc ba ca cb
  by_contra dep
  rcases middle_of_dependent ba ca cb dep with h|h|h
  · exact miss a c b ha hc hb ba ca h
  · exact miss a b c ha hb hc ca ba h
  · exact miss b c a hb hc ha ba.symm cb h

end Trefoil.OneHole.Extraction
