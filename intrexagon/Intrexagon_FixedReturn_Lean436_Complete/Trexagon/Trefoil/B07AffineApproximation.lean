import TrexagonCompat
import Trefoil.B07DehnTower
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section

structure AffineDiskPieces {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f : Disk → Y) where
  count : ℕ
  piece : Fin count → Set Plane
  convex : ∀ i, Convex ℝ (piece i)
  inside : ∀ i, piece i ⊆ Disk
  cover : ∀ z : Disk, ∃ i, z.val∈piece i
  formula : Fin count → Plane →ᵃ[ℝ] Y
  agrees : ∀ i (z : Disk), z.val∈piece i → f z=formula i z.val

private noncomputable def indexPieces {Y : Type*} [AddCommGroup Y] [Module ℝ Y] {f : Disk → Y}
    {ι : Type} [Fintype ι] (T : ι → Set Plane) (v : ∀ i, Convex ℝ (T i))
    (d : ∀ i, T i⊆Disk) (c : ∀ z : Disk, ∃ i, z.val∈T i) (a : ι → Plane →ᵃ[ℝ] Y)
    (h : ∀ i (z : Disk), z.val∈T i → f z=a i z.val) : AffineDiskPieces f where
  count := Fintype.card ι
  piece i := T ((Fintype.equivFin ι).symm i)
  convex _ := v _
  inside _ := d _
  cover z := by obtain ⟨i,hi⟩ := c z; exact ⟨Fintype.equivFin ι i,by simpa using! hi⟩
  formula i := a ((Fintype.equivFin ι).symm i)
  agrees i z := h _ z

noncomputable def AffineDiskPieces.ofAffine {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (a : Plane →ᵃ[ℝ] Y) :
    AffineDiskPieces (fun z : Disk => a z.val) :=
  indexPieces (ι:=Unit) (fun _ => Disk) (fun _ => convex_closedBall ..) (fun _ => Subset.rfl)
    (fun z => ⟨(),z.property⟩) (fun _ => a) (fun _ _ _ => rfl)

private theorem convex_le_affine (a b : Plane →ᵃ[ℝ] ℝ) :
    Convex ℝ {x | a x≤b x} := by
  intro x hx y hy s t hs ht sum
  change a (s • x+t • y)≤b (s • x+t • y)
  rw [Convex.combo_affine_apply sum,Convex.combo_affine_apply sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)

private noncomputable def maxPieces {f g : Disk → ℝ} (F : AffineDiskPieces f) (G : AffineDiskPieces g) :
    AffineDiskPieces (fun z => max (f z) (g z)) := by
  let s (i : Fin F.count × Fin G.count × Bool) := F.piece i.1 ∩ G.piece i.2.1 ∩
    (if i.2.2 then {x | G.formula i.2.1 x≤F.formula i.1 x} else {x | F.formula i.1 x≤G.formula i.2.1 x})
  refine indexPieces s (fun ⟨i,j,b⟩ => ?_) (fun i _ h => F.inside i.1 h.1.1) ?_
    (fun i => if i.2.2 then F.formula i.1 else G.formula i.2.1) ?_
  · cases b <;> exact ((F.convex i).inter (G.convex j)).inter (convex_le_affine ..)
  · intro z
    obtain ⟨i,hi⟩ := F.cover z; obtain ⟨j,hj⟩ := G.cover z
    rcases le_total (F.formula i z.val) (G.formula j z.val) with h|h
    · exact ⟨(i,j,false),⟨hi,hj⟩,h⟩
    · exact ⟨(i,j,true),⟨hi,hj⟩,h⟩
  · rintro ⟨i,j,b⟩ z h
    rw [F.agrees i z h.1.1,G.agrees j z h.1.2]
    cases b
    · exact max_eq_right h.2
    · exact max_eq_left h.2

private noncomputable def negPieces {f : Disk → ℝ} (p : AffineDiskPieces f) :
    AffineDiskPieces (fun z => -f z) where
  count := p.count
  piece := p.piece
  convex := p.convex
  inside := p.inside
  cover := p.cover
  formula i := -p.formula i
  agrees i z hz := congrArg Neg.neg (p.agrees i z hz)

private noncomputable def minPieces {f g : Disk → ℝ} (F : AffineDiskPieces f) (G : AffineDiskPieces g) :
    AffineDiskPieces (fun z => min (f z) (g z)) := by
  have eq : (fun z => -max (-(f z)) (-(g z)))=(fun z => min (f z) (g z)) := by
    funext z
    rcases le_total (f z) (g z) with h|h
    · rw [max_eq_left (neg_le_neg h),neg_neg,min_eq_left h]
    · rw [max_eq_right (neg_le_neg h),neg_neg,min_eq_right h]
  exact eq ▸ negPieces (maxPieces (negPieces F) (negPieces G))

private theorem affine_dense : Dense {f : C(Disk,ℝ) | Nonempty (AffineDiskPieces (f : Disk → ℝ))} := by
  let L := {f : C(Disk,ℝ) | Nonempty (AffineDiskPieces (f : Disk → ℝ))}
  change Dense L
  rw [dense_iff_closure_eq]
  apply ContinuousMap.sublattice_closure_eq_top
  · exact ⟨0,⟨AffineDiskPieces.ofAffine 0⟩⟩
  · rintro f ⟨F⟩ g ⟨G⟩
    exact ⟨minPieces F G⟩
  · rintro f ⟨F⟩ g ⟨G⟩
    exact ⟨maxPieces F G⟩
  · intro f x y
    let a : Plane →ᵃ[ℝ] ℝ := if x.val.1=y.val.1 then AffineMap.snd else AffineMap.fst
    by_cases eq : x=y
    · let b : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ (f x)
      exact ⟨ContinuousMap.const _ (f x),⟨AffineDiskPieces.ofAffine b⟩,rfl,eq ▸ rfl⟩
    · have ne : a x.val≠a y.val := by
        intro h
        by_cases same : x.val.1=y.val.1
        · rw [show a=AffineMap.snd from if_pos same] at h
          exact eq (Subtype.ext (Prod.ext same h))
        · rw [show a=AffineMap.fst from if_neg same] at h
          exact same h
      let m := (f y-f x)/(a y.val-a x.val)
      let b : Plane →ᵃ[ℝ] ℝ := (m • a)+AffineMap.const ℝ _ (f x-m*a x.val)
      let g : C(Disk,ℝ) := ⟨fun z => b z.val,b.continuous_of_finiteDimensional.comp continuous_subtype_val⟩
      have form (z : Disk) : g z=m*a z.val+(f x-m*a x.val) := rfl
      refine ⟨g,⟨AffineDiskPieces.ofAffine b⟩,by rw [form]; ring,?_⟩
      rw [form]
      have cancel : m*(a y.val-a x.val)=f y-f x := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
      linarith only [cancel]

private theorem scalar_approx (f : C(Disk,ℝ)) {ε : ℝ} (pos : 0<ε) :
    ∃ g : C(Disk,ℝ), Nonempty (AffineDiskPieces (g : Disk → ℝ)) ∧ ∀ z, dist (g z) (f z)<ε := by
  obtain ⟨g,mem,near⟩ := Metric.mem_closure_iff.mp (affine_dense f) ε pos
  exact ⟨g,mem,(ContinuousMap.dist_lt_iff pos).mp ((dist_comm g f).symm ▸ near)⟩

private noncomputable def vectorPieces (g : Fin 3 → C(Disk,ℝ))
    (p : ∀ i, AffineDiskPieces (g i : Disk → ℝ)) :
    AffineDiskPieces (fun z => (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm (fun i => g i z)) := by
  let T (k : ∀ i, Fin (p i).count) := ⋂ i, (p i).piece (k i)
  let E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv.toAffineEquiv.toAffineMap
  refine indexPieces T (fun k => convex_iInter (fun i => (p i).convex _))
    (fun k z hz => (p 0).inside _ ((mem_iInter.mp hz) 0)) ?_
    (fun k => E.comp (AffineMap.pi (fun i => (p i).formula (k i)))) ?_
  · intro z
    choose k hk using fun i => (p i).cover z
    exact ⟨k,mem_iInter.mpr hk⟩
  · intro k z hz
    ext i
    exact (p i).agrees _ z (mem_iInter.mp hz i)

private theorem space_dist_lt {p q : Space} {ε : ℝ} (pos : 0<ε)
    (near : ∀ i, dist (p i) (q i)<ε/3) : dist p q<ε := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq]
  apply (Real.sqrt_lt' pos).mpr
  rw [Fin.sum_univ_three]
  have small (i : Fin 3) : ‖(p-q) i‖^2 < (ε/3)^2 := by
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr (by simpa only [dist_eq_norm] using! near i)
  nlinarith [small 0,small 1,small 2,sq_pos_of_pos pos]

theorem approximate_disk_by_affine_pieces (f : Disk → Space) (cf : Continuous f) {ε : ℝ} (pos : 0<ε) :
    ∃ g : Disk → Space, Continuous g ∧ Nonempty (AffineDiskPieces g) ∧ ∀ z, dist (g z) (f z)<ε := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let fc (i : Fin 3) : C(Disk,ℝ) := ⟨fun z => f z i,(EuclideanSpace.proj i).continuous.comp cf⟩
  choose g pg near using fun i => scalar_approx (fc i) (show 0<ε/3 by linarith)
  let F (z : Disk) : Space := E.symm (fun i => g i z)
  refine ⟨F,E.symm.continuous.comp (continuous_pi (fun i => (g i).continuous)),⟨vectorPieces g (fun i => (pg i).some)⟩,fun z => ?_⟩
  exact space_dist_lt pos (fun i => near i z)

end
end TrexagonTransfer.BandAnnulus
