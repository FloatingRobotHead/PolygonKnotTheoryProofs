import TrexagonCompat
import Trefoil.IsolatedBandSphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

namespace Trefoil
open Set Metric Filter
open scoped Topology
noncomputable section

private noncomputable def equator (t : ℝ) : Space := !₂[Real.cos t,Real.sin t,(0:ℝ)]

private theorem equator_distance (t m : ℝ) :
    ‖equator t-equator m‖^2 = 2-2*Real.cos (t-m) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fin.sum_univ_three, Real.cos_sub]
  simp [equator,Real.norm_eq_abs,sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq t,Real.sin_sq_add_cos_sq m]

private theorem equator_period (t : ℝ) (k : ℤ) :
    equator (t+k*(2*Real.pi))=equator t := by
  simp [equator,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

private theorem round_circle_through_pair (a b : ℝ) (ne : equator a≠equator b) :
    ∃ (o : Space) (r : ℝ), 0<r ∧ ∀ x∈roundCircle,
      ‖x-o‖=r ↔ x=equator a ∨ x=equator b := by
  let m := (a+b)/2
  let o := equator m
  let r := ‖equator a-o‖
  have cb : Real.cos (b-m)=Real.cos (a-m) := by
    rw [show b-m=-(a-m) by dsimp [m]; ring,Real.cos_neg]
  have same : ‖equator b-o‖=r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖equator b-equator m‖^2=‖equator a-equator m‖^2
    rw [equator_distance,equator_distance,cb]
  have rp : 0<r := by
    apply lt_of_le_of_ne (norm_nonneg _)
    intro h
    have zero : r=0 := h.symm
    exact ne ((sub_eq_zero.mp (norm_eq_zero.mp zero)).trans
      (sub_eq_zero.mp (norm_eq_zero.mp (same.trans zero))).symm)
  refine ⟨o,r,rp,?_⟩
  rintro _ ⟨t,rfl⟩
  change ‖equator t-o‖=r ↔ equator t=equator a ∨ equator t=equator b
  constructor
  · intro hit
    have sq := congrArg (fun v : ℝ => v^2) hit
    change ‖equator t-equator m‖^2=‖equator a-equator m‖^2 at sq
    rw [equator_distance,equator_distance] at sq
    obtain ⟨k,h|h⟩ := Real.cos_eq_cos_iff.mp (show Real.cos (a-m)=Real.cos (t-m) by linarith)
    · left
      rw [show t=a+k*(2*Real.pi) by linarith only [h]]; exact equator_period _ _
    · right
      rw [show t=b+k*(2*Real.pi) by dsimp [m] at h; linarith only [h]]; exact equator_period _ _
  · rintro (h|h)
    · exact h.symm ▸ rfl
    · exact h.symm ▸ same

theorem IsUnknot.sphere_through_pair {S : Set Space} (unknot : IsUnknot S)
    {p q : Space} (hp : p∈S) (hq : q∈S) (ne : p≠q) :
    ∃ (W : Space ≃ₜ Space) (r : ℝ), 0<r ∧ ∀ x∈S,
      W x∈sphere 0 r ↔ x=p ∨ x=q := by
  obtain ⟨H,_,_,_,onto⟩ := unknot
  let F := H 1
  have circle {x : Space} (hx : x∈S) : F x∈roundCircle := onto ▸ mem_image_of_mem F hx
  obtain ⟨a,ha⟩ := circle hp
  obtain ⟨b,hb⟩ := circle hq
  change equator a=F p at ha
  change equator b=F q at hb
  obtain ⟨o,r,rp,pair⟩ := round_circle_through_pair a b (fun eq => ne (F.injective (ha.symm.trans (eq.trans hb))))
  refine ⟨F.trans (Homeomorph.subRight o),r,rp,?_⟩
  intro x hx
  rw [mem_sphere_zero_iff_norm]
  change ‖F x-o‖=r ↔ _
  rw [pair (F x) (circle hx),ha,hb,F.injective.eq_iff,F.injective.eq_iff]

namespace Tangle
open private strand_in_disk from CrossingBands
open private nonzero_of_model from Trefoil.IsolatedBandSphere

theorem MarkedCrossingChart.unknot_sphere_at_rail_marks {K : AnalyticKnot} {E : OneHole.CrossingWindow K}
    (C : MarkedCrossingChart E) :
    ∀ᶠ s in 𝓝[≠] E.b, IsUnknot (E.D.family s) → ∀ a b : Time,
      a.val∈Ioo (0:ℝ) 1 → b.val∈Ioo (0:ℝ) 1 →
      ∃ (W : Space ≃ₜ Space) (r : ℝ), 0<r ∧
        (∀ e : Bool, ∀ z : Time, W (C.box s (boundaryRail (C.height s) e z))∈sphere 0 r ↔ z=if e then b else a) ∧
        (∀ p∈cylinderExterior (C.box s) (E.D.family s), W (C.box s p)∉sphere 0 r) ∧
        ∀ x∈bandSmoothing (C.box s ∘ chordBand (C.height s)) (E.D.family s),
          W x∈sphere 0 r → ∃ (e : Bool) (v : Time), v.val∈Ioo (0:ℝ) 1 ∧ x=C.endCap s (MarkedCrossingChart.face e) v := by
  have small : ∀ᶠ s in 𝓝 E.b, |C.height s|<1/4 := C.height.continuous.abs.continuousAt.eventually_lt_const
    (by change |C.height E.b|<1/4; rw [C.atEvent.1,abs_zero]; norm_num)
  filter_upwards [C.cylinder_trace.filter_mono nhdsWithin_le_nhds,
    small.filter_mono nhdsWithin_le_nhds,C.local_tangle] with s trace sk model
  intro unk a b ha hb
  let D := C.box s
  let k := C.height s
  let B := D ∘ chordBand k
  have inj : Function.Injective B := D.injective.comp (chordBand_isEmbedding (nonzero_of_model model)).injective
  have rail (e : Bool) (z : Time) : D (boundaryRail k e z)∈E.D.family s := by
    cases e
    · simpa [boundaryRail,chordBand] using! (trace z 0 (by simp)).mpr (.inl rfl)
    · simpa [boundaryRail,chordBand] using! (trace z _ (strand_in_disk sk z).le).mpr (.inr rfl)
  have ne : B (a,0)≠B (b,1) := fun h => zero_ne_one (congrArg Prod.snd (inj h))
  obtain ⟨W,r,rp,hits⟩ := unk.sphere_through_pair (rail false a) (rail true b) ne
  have ext (p) (hp : p∈cylinderExterior D (E.D.family s)) : W (D p)∉sphere 0 r := by
    intro hit
    have impossible (v : Time) (h : v.val∈Ioo (0:ℝ) 1) (u : Time) (eq : D p=B (v,u)) : False := by
      have pp : p=chordBand k (v,u) := D.injective eq
      have out := hp.2
      rw [pp] at out
      rcases out with lo|hi|far
      · exact (not_le_of_gt h.1) lo
      · exact (not_le_of_gt h.2) hi
      · change 1≤‖(u.val:ℂ)*crossingStrand k v‖ at far
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg u.property.1] at far
        exact (not_le_of_gt ((mul_le_of_le_one_left (norm_nonneg _) u.property.2).trans_lt (strand_in_disk sk v))) far
    exact ((hits _ hp.1).mp hit).elim (impossible a ha 0) (impossible b hb 1)
  refine ⟨W,r,rp,?_,ext,?_⟩
  · intro e z
    rw [hits _ (rail e z)]
    cases e <;> change (B (_,_) = B (a,0) ∨ B (_,_) = B (b,1)) ↔ _
    all_goals simp [inj.eq_iff]
  · intro x hx hit
    rcases hx with ⟨mem,away⟩|⟨⟨z,v⟩,face,rfl⟩
    · exact False.elim (((hits x mem).mp hit).elim (fun eq => away ⟨(a,0),eq.symm⟩)
        (fun eq => away ⟨(b,1),eq.symm⟩))
    · have face' : z=0 ∨ z=1 := face
      have off (e : Bool) (vz : v=if e then 1 else 0) : False := by
        have eq : B (z,v)=D (boundaryRail k e z) := by rw [vz]; rfl
        have mem : B (z,v)∈E.D.family s := eq.symm ▸ rail e z
        apply ext (chordBand k (z,v)) ⟨mem,?_⟩ hit
        rcases face' with h|h
        · exact .inl (le_of_eq (congrArg Subtype.val h))
        · exact .inr (.inl (le_of_eq (congrArg Subtype.val h.symm)))
      have interior : v.val∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne v.property.1 (fun h => off false (Subtype.ext h.symm)),
        lt_of_le_of_ne v.property.2 (fun h => off true (Subtype.ext h))⟩
      rcases face' with rfl|rfl
      · exact ⟨true,v,interior,rfl⟩
      · exact ⟨false,v,interior,rfl⟩

end Tangle
end
end Trefoil
