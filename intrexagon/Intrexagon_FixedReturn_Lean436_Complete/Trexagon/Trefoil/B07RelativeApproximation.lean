import TrexagonCompat
import Trefoil.B07AffineApproximation

namespace TrexagonTransfer.BandAnnulus
open Set Topology Metric Trefoil
noncomputable section
open private indexPieces maxPieces minPieces negPieces scalar_approx vectorPieces space_dist_lt
  from Trefoil.B07AffineApproximation

private noncomputable def mapPieces {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {f : Disk → Y} (p : AffineDiskPieces f) (A : Y →ᵃ[ℝ] Z) : AffineDiskPieces (A ∘ f) where
  count := p.count
  piece := p.piece
  convex := p.convex
  inside := p.inside
  cover := p.cover
  formula i := A.comp (p.formula i)
  agrees i z hz := congrArg A (p.agrees i z hz)

private noncomputable def mulPieces (k : ℝ) {f : Disk → ℝ} (p : AffineDiskPieces f) :
    AffineDiskPieces (fun z => k*f z) :=
  mapPieces p (k • AffineMap.id ℝ ℝ)

private noncomputable def addPieces {f g : Disk → ℝ} (p : AffineDiskPieces f) (q : AffineDiskPieces g) :
    AffineDiskPieces (fun z => f z+g z) := by
  refine indexPieces (fun i : Fin p.count × Fin q.count => p.piece i.1 ∩ q.piece i.2)
    (fun i => (p.convex _).inter (q.convex _)) (fun i _ h => p.inside i.1 h.1) ?_
    (fun i => p.formula i.1+q.formula i.2) ?_
  · intro z
    obtain ⟨i,hi⟩ := p.cover z
    obtain ⟨j,hj⟩ := q.cover z
    exact ⟨(i,j),hi,hj⟩
  · intro i z hz
    exact congrArg₂ (·+·) (p.agrees _ _ hz.1) (q.agrees _ _ hz.2)

private noncomputable def normPieces : AffineDiskPieces (fun z : Disk => ‖z.val‖) := by
  let x := AffineDiskPieces.ofAffine (AffineMap.fst : Plane →ᵃ[ℝ] ℝ)
  let y := AffineDiskPieces.ofAffine (AffineMap.snd : Plane →ᵃ[ℝ] ℝ)
  have h : (fun z : Disk => ‖z.val‖)=
      (fun z : Disk => max (max z.val.1 (-z.val.1)) (max z.val.2 (-z.val.2))) := by
    funext z; change max |z.val.1| |z.val.2|=_
    rw [abs_eq_max_neg,abs_eq_max_neg]
  exact h ▸ maxPieces (maxPieces x (negPieces x)) (maxPieces y (negPieces y))

structure AffineAnnulusPieces (Y : Type*) [AddCommGroup Y] [Module ℝ Y] (a : ℝ) where
  count : ℕ
  piece : Fin count → Set Plane
  convex : ∀ i, Convex ℝ (piece i)
  inside : ∀ i, piece i ⊆ Disk
  outer : ∀ i x, x∈piece i → a≤‖x‖
  cover : ∀ z : Disk, a≤‖z.val‖ → ∃ i, z.val∈piece i
  formula : Fin count → Plane →ᵃ[ℝ] Y

private noncomputable def assemblePieces {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    {a : ℝ} (patch : AffineAnnulusPieces Z a) {g u : Disk → Y} (pu : AffineDiskPieces u)
    (inside : ∀ z : Disk, ‖z.val‖≤a → g z=u z) (h : Fin patch.count → Disk → Y)
    (ph : ∀ i, AffineDiskPieces (h i)) (agree : ∀ i (z : Disk), z.val∈patch.piece i → g z=h i z) :
    AffineDiskPieces g := by
  let I := Fin pu.count ⊕ (Σ i : Fin patch.count, Fin (ph i).count)
  let T : I → Set Plane
    | .inl j => pu.piece j ∩ closedBall 0 a
    | .inr ⟨i,j⟩ => patch.piece i ∩ (ph i).piece j
  let A : I → Plane →ᵃ[ℝ] Y
    | .inl j => pu.formula j
    | .inr ⟨i,j⟩ => (ph i).formula j
  refine indexPieces T ?_ ?_ ?_ A ?_
  · rintro (j|⟨i,j⟩)
    · exact (pu.convex _).inter (convex_closedBall ..)
    · exact (patch.convex _).inter ((ph i).convex j)
  · rintro (j|⟨i,j⟩) x hx
    · exact pu.inside j hx.1
    · exact patch.inside i hx.1
  · intro z
    by_cases small : ‖z.val‖≤a
    · obtain ⟨j,hj⟩ := pu.cover z
      exact ⟨.inl j,hj,mem_closedBall_zero_iff.mpr small⟩
    · obtain ⟨i,hi⟩ := patch.cover z (le_of_not_ge small)
      obtain ⟨j,hj⟩ := (ph i).cover z
      exact ⟨.inr ⟨i,j⟩,hi,hj⟩
  · rintro (j|⟨i,j⟩) z hz
    · exact (inside z (mem_closedBall_zero_iff.mp hz.2)).trans (pu.agrees j z hz.1)
    · exact (agree i z hz.1).trans ((ph i).agrees j z hz.2)

private theorem scalar_relative {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (f : C(Disk,ℝ))
    {a b ε : ℝ} (patch : AffineAnnulusPieces Y a) (A : Fin patch.count → Plane →ᵃ[ℝ] ℝ)
    (fixed : ∀ i (z : Disk), z.val∈patch.piece i → f z=A i z.val) (ab : a<b) (pos : 0<ε) :
    ∃ g : C(Disk,ℝ), Nonempty (AffineDiskPieces (g : Disk → ℝ)) ∧
      (∀ z, dist (g z) (f z)<ε) ∧ ∀ z : Disk, b≤‖z.val‖ → g z=f z := by
  obtain ⟨u,⟨pu⟩,near⟩ := scalar_approx f pos
  let k := ε/(b-a)
  have kn : 0≤k := div_nonneg pos.le (sub_pos.mpr ab).le
  let s : C(Disk,ℝ) := ⟨fun z => k*(max 0 (b-‖z.val‖)),by fun_prop⟩
  have ps : AffineDiskPieces (s : Disk → ℝ) := mulPieces k (maxPieces (AffineDiskPieces.ofAffine 0)
    (addPieces (AffineDiskPieces.ofAffine (AffineMap.const ℝ _ b)) (negPieces normPieces)))
  let g : C(Disk,ℝ) := (f-s) ⊔ (u ⊓ (f+s))
  have inside (z : Disk) (hz : ‖z.val‖≤a) : g z=u z := by
    have width : ε≤s z := calc
      ε = k*(b-a) := (div_mul_cancel₀ _ (sub_ne_zero.mpr ab.ne')).symm
      _ ≤ s z := mul_le_mul_of_nonneg_left ((sub_le_sub_left hz b).trans (le_max_right _ _)) kn
    have close := near z
    rw [Real.dist_eq,abs_lt] at close
    change max (f z-s z) (min (u z) (f z+s z))=u z
    rw [min_eq_left (by linarith [close.2]),max_eq_right (by linarith [close.1])]
  let h i (z : Disk) := max (A i z.val-s z) (min (u z) (A i z.val+s z))
  have ph (i) : AffineDiskPieces (h i) :=
    maxPieces (addPieces (AffineDiskPieces.ofAffine (A i)) (negPieces ps))
      (minPieces pu (addPieces (AffineDiskPieces.ofAffine (A i)) ps))
  refine ⟨g,⟨assemblePieces patch pu inside h ph (fun i z hz => ?_)⟩,?_,?_⟩
  · change max (f z-s z) (min (u z) (f z+s z))=_
    rw [fixed i z hz]
  · intro z
    have nonneg : 0≤s z := mul_nonneg kn (le_max_left _ _)
    have close := near z
    rw [Real.dist_eq,abs_lt] at close ⊢
    change -ε < max (f z-s z) (min (u z) (f z+s z))-f z ∧
      max (f z-s z) (min (u z) (f z+s z))-f z<ε
    constructor
    · have lower : f z-ε < min (u z) (f z+s z) := lt_min (by linarith [close.1]) (by linarith)
      linarith [le_max_right (f z-s z) (min (u z) (f z+s z))]
    · have upper : max (f z-s z) (min (u z) (f z+s z))<f z+ε :=
        max_lt (by linarith) (lt_of_le_of_lt (min_le_left _ _) (by linarith [close.2]))
      linarith
  · intro z hz
    have zero : s z=0 := by
      change k*max 0 (b-‖z.val‖)=0
      rw [max_eq_left (sub_nonpos.mpr hz),mul_zero]
    change max (f z-s z) (min (u z) (f z+s z))=f z
    rw [zero,sub_zero,add_zero,max_eq_left (min_le_right _ _)]

theorem approximate_disk_fixing_annulus (f : Disk → Space) (cf : Continuous f)
    {a b ε : ℝ} (patch : AffineAnnulusPieces Space a)
    (fixed : ∀ i (z : Disk), z.val∈patch.piece i → f z=patch.formula i z.val) (ab : a<b) (pos : 0<ε) :
    ∃ g : Disk → Space, Continuous g ∧ Nonempty (AffineDiskPieces g) ∧
      (∀ z, dist (g z) (f z)<ε) ∧ ∀ z : Disk, b≤‖z.val‖ → g z=f z := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let fc (i : Fin 3) : C(Disk,ℝ) := ⟨fun z => f z i,(EuclideanSpace.proj i).continuous.comp cf⟩
  let A (i : Fin 3) (j : Fin patch.count) :=
    (EuclideanSpace.proj i).toLinearMap.toAffineMap.comp (patch.formula j)
  choose g pg near exactOn using fun i => scalar_relative (fc i) patch (A i)
    (fun j z hz => congrArg (fun y : Space => y i) (fixed j z hz)) ab (show 0<ε/3 by linarith)
  refine ⟨fun z => E.symm (fun i => g i z),E.symm.continuous.comp (continuous_pi (fun i => (g i).continuous)),
    ⟨vectorPieces g (fun i => (pg i).some)⟩,fun z => space_dist_lt pos (fun i => near i z),?_⟩
  intro z hz
  ext i
  exact exactOn i z hz

end
end TrexagonTransfer.BandAnnulus
