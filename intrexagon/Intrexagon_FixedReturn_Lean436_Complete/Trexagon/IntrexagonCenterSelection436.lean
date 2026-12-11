import IntrexagonCenterPlanes436
import Trefoil.AnchoredSecantSelection

/-!
# Secant cuts through an exposed anchor, avoiding exceptional return centers

The plane is chosen from the strengthened dense supply. Its intersections with
any two prescribed source intervals survive an open perturbation of the normal.
-/

namespace Trefoil.Intrexagon
open Set Metric Filter MeasureTheory OneHole.Extraction
open scoped Topology
noncomputable section
open private pencil_forms from Trefoil.GenericSecants
open private coordinate_pair from RestoreTransverseSite
open private open_dense_nonzero from Trefoil.AnchoredSecantSelection

theorem AvoidingPlaneAnchor.toGoodPlaneAnchor {K : AnalyticKnot} {bad : Set ℝ} {a : ℝ}
    (good : AvoidingPlaneAnchor K bad a) : GoodPlaneAnchor K a := by
  unfold AvoidingPlaneAnchor at good
  unfold GoodPlaneAnchor
  apply good.mono
  rintro N ⟨G,n,l⟩
  exact ⟨G.toGoodCut,n,l⟩

theorem avoiding_plane_anchor_choice (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {bad : Set ℝ} (nullBad : volume bad=0) :
    AnchorChoice K {a | a∈Icc (0:ℝ) 1 ∧ ¬AvoidingPlaneAnchor K bad a} := by
  apply anchor_choice_of_null
  simpa [ae_iff,and_assoc] using! almost_every_avoiding_plane_anchor K np nullBad

theorem AvoidingPlaneAnchor.choose_secant (K : AnalyticKnot) (np : ¬LiesInPlane K)
    {bad : Set ℝ} {a : ℝ} (good : AvoidingPlaneAnchor K bad a) {l₀ l₁ r₀ r₁ : ℝ}
    (left : l₀<l₁) (right : r₀<r₁) {B : Set ℝ} (finite : B.Finite)
    (aside : ∀ t∈B, K.curve t≠K.curve a) :
    ∃ l∈Ioo l₀ l₁, ∃ r∈Ioo r₀ r₁, ∃ G : AvoidingGoodCut K bad,
      G.normal (K.curve a)=G.level ∧ G.normal (K.curve l)=G.level ∧
      G.normal (K.curve r)=G.level ∧ ∀ t∈B, G.normal (K.curve t)≠G.level := by
  classical
  let v (t : ℝ) := K.curve t-K.curve a
  have free (N : Space →L[ℝ] ℝ) (nz : N≠0) {p q : ℝ} (pq : p<q) :
      ∃ u∈Ioo p q, N (v u)≠0 := by
    obtain ⟨u,h,miss⟩ := ((Ioo_infinite pq).diff (finite_plane_hits K np N nz (N (K.curve a)) p q)).nonempty
    exact ⟨u,h,fun eq => miss ⟨Ioo_subset_Icc_self h,sub_eq_zero.mp (by simpa [v,map_sub] using! eq)⟩⟩
  obtain ⟨l,hl,lx⟩ := free (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0) (by
    intro h; have z := congrArg (fun g : Space →L[ℝ] ℝ => g (EuclideanSpace.single 0 (1:ℝ))) h
    simpa [PiLp.single_apply] using! z) left
  have ln : v l≠0 := fun eq => lx (eq ▸ map_zero _)
  obtain ⟨P,Q,pl,ql,qn,indep⟩ := pencil_forms ln
  obtain ⟨r,hr,qr⟩ := free Q qn right
  let k := P (v r)/Q (v r)
  let N := P-k • Q
  have nl : N (v l)=0 := by change P _-k*Q _=0; rw [pl,ql]; ring
  have nr : N (v r)=0 := sub_eq_zero.mpr ((div_mul_cancel₀ (P (v r)) qr).symm)
  have pair : LinearIndependent ℝ ![v l,v r] := by
    apply linearIndependent_fin2.mpr
    change v r≠0 ∧ ∀ c : ℝ, c • v r≠v l
    refine ⟨fun z => qr (z ▸ map_zero _),?_⟩
    intro c eq
    have z := congrArg Q eq
    rw [map_smul,ql,smul_eq_mul] at z
    have zero := (mul_eq_zero.mp z).resolve_right qr
    exact ln (by simpa [zero] using! eq.symm)
  obtain ⟨L,R,ll,lr,rl,rr⟩ := coordinate_pair pair
  obtain ⟨x,hx,nx⟩ := free N (indep k) left
  obtain ⟨y,hy,ny⟩ := free N (indep k) right
  let M := (-N (v x)) • L+(-N (v y)) • R
  have ml : M (v l)= -N (v x) := by
    change (-N (v x))*L (v l)+(-N (v y))*R (v l)= -N (v x)
    rw [ll,rl]; ring
  have mr : M (v r)= -N (v y) := by
    change (-N (v x))*L (v r)+(-N (v y))*R (v r)= -N (v y)
    rw [lr,rr]; ring
  let tilt (s : ℝ) := N+s • M
  have signs (c u : ℝ) (zero : N (v c)=0) (opp : M (v c)= -N (v u)) (ne : N (v u)≠0) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), tilt s (v c)*tilt s (v u)<0 := by
    have cont : Continuous (fun s : ℝ => N (v u)*(N (v u)+s*M (v u))) := by fun_prop
    have init : 0<N (v u)*(N (v u)+0*M (v u)) := by simpa using! mul_self_pos.mpr ne
    have pos := (cont.continuousAt.eventually_const_lt init).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    filter_upwards [pos,self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with s hs sp
    change (N (v c)+s*M (v c))*(N (v u)+s*M (v u))<0
    rw [zero,opp,zero_add,mul_neg,neg_mul,mul_assoc]
    exact neg_neg_of_pos (mul_pos sp hs)
  obtain ⟨s,sl,sr⟩ := ((signs l x nl ml nx).and (signs r y nr mr ny)).exists
  let ok (d : Space →L[ℝ] ℝ) := d (v l)*d (v x)<0 ∧ d (v r)*d (v y)<0
  have opair (i j : ℝ) : IsOpen {H : Space →L[ℝ] ℝ | H (v i)*H (v j)<0} :=
    isOpen_lt ((continuous_id.clm_apply continuous_const).mul (continuous_id.clm_apply continuous_const)) continuous_const
  have op : IsOpen {d | ok d} := (opair l x).inter (opair r y)
  let U := ⋂ t∈B, {H : Space →L[ℝ] ℝ | H (v t)≠0}
  have openU : IsOpen U := finite.isOpen_biInter (fun t ht => (open_dense_nonzero _ (sub_ne_zero.mpr (aside t ht))).1)
  have denseU : Dense U := by
    rw [show U=⋂ t : B, {H : Space →L[ℝ] ℝ | H (v t)≠0} from (iInter_subtype (·∈B) (fun t : B => {H : Space →L[ℝ] ℝ | H (v t)≠0})).symm]
    letI := finite.to_subtype
    exact dense_iInter_of_isOpen (fun t => (open_dense_nonzero _ (sub_ne_zero.mpr (aside t t.property))).1)
      (fun t => (open_dense_nonzero _ (sub_ne_zero.mpr (aside t t.property))).2)
  obtain ⟨H,⟨⟨G,hn,hg⟩,avoid⟩,hs⟩ := (good.inter_of_isOpen_right denseU openU).exists_mem_open op ⟨tilt s,sl,sr⟩
  have root {p q i j : ℝ} (hi : i∈Ioo p q) (hj : j∈Ioo p q) (sides : H (v i)*H (v j)<0) :
      ∃ t∈Ioo p q, G.normal (K.curve t)=G.level := by
    have cont : Continuous (fun t => H (v t)) := H.continuous.comp ((K.analytic.contDiff (n:=1)).continuous.sub continuous_const)
    have found : (0:ℝ)∈(fun t => H (v t)) '' Ioo p q := by
      rcases mul_neg_iff.mp sides with h|h
      · exact isPreconnected_Ioo.intermediate_value hj hi cont.continuousOn ⟨h.2.le,h.1.le⟩
      · exact isPreconnected_Ioo.intermediate_value hi hj cont.continuousOn ⟨h.1.le,h.2.le⟩
    obtain ⟨t,ht,zero⟩ := found
    exact ⟨t,ht,by rw [hn,hg]; exact sub_eq_zero.mp (by simpa [v,map_sub] using! zero)⟩
  obtain ⟨i,hi,hitI⟩ := root hl hx hs.1
  obtain ⟨j,hj,hitJ⟩ := root hr hy hs.2
  refine ⟨i,hi,j,hj,G,by rw [hn,hg],hitI,hitJ,?_⟩
  intro t ht eq
  have non := mem_iInter₂.mp avoid t ht
  exact non (by change H (K.curve t-K.curve a)=0; rw [map_sub,←hn,eq,hg,hn,sub_self])


end
end Trefoil.Intrexagon
