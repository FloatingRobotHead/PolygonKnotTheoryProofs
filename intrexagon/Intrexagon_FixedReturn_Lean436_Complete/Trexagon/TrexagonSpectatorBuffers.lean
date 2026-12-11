import TrexagonCompat
import PhysicalRemoteCornerClearance
import PhysicalWallProtection
import PhysicalWallCoordinates

namespace Trefoil.OneHole.Extraction.DirectAligned
open Set Filter Metric Tangle PhysicalWall
open scoped Topology
open private recenter_sweep from PhysicalWallCoordinates
open private edge_in_convex corner_in_convex from PhysicalRemoteCornerClearance

private theorem physical_axis_convex (T d : Space) (lo hi ε : ℝ) :
    Convex ℝ {x : Space | x-T ∈ cthickening ε (axisPart d lo hi)} := by
  have axis : Convex ℝ (axisPart d lo hi) := by
    intro x hx y hy α β ap bp ab
    obtain ⟨i,ii,rfl⟩ := hx
    obtain ⟨j,jj,rfl⟩ := hy
    refine ⟨α*i+β*j,(convex_Icc lo hi) ii jj ap bp ab,?_⟩
    change (α*i+β*j) • d = α • (i • d) + β • (j • d)
    rw [add_smul,mul_smul,mul_smul]
  intro x hx y hy α β ap bp ab
  change (α • x + β • y) - T ∈ cthickening ε (axisPart d lo hi)
  rw [show α • x+β • y-T=α • (x-T)+β • (y-T) by
    rw [smul_sub,smul_sub,show α • T= (1-β) • T by rw [show α=1-β by linarith]]
    module]
  exact axis.cthickening ε hx hy ap bp ab

theorem spectator_corner_clearances (K : AnalyticKnot) {a t u p : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (ex : Exposed K a)
    (ord : Aligned (source K a t) (axis K a t)) (hu : u∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hit : source K a t u=p • axis K a t) :
    let j := (1-u)*t+u*a
    ∃ ε>0, ∃ δ>0, ∀ l r b : ℝ,
      dist l j < δ → dist r j < δ → dist b t < δ →
      ∀ {v m n m' n' : ℝ}, v∈Icc (0:ℝ) 1 →
        m∈Ioo (0:ℝ) 1 → n∈Ioo (0:ℝ) 1 → m'∈Ioo (0:ℝ) 1 → n'∈Ioo (0:ℝ) 1 →
      ∀ ZE ZL : Set Space, ZE ⊆ tube K a t (Ioc p 1) ε → ZL ⊆ tube K a t (Ico 0 p) ε →
        let x := edge (K.curve l) (K.curve r) v
        let earlyCap := asymmetricCorner x (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1
        let lateCap := asymmetricCorner x (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1
        Disjoint (AlignedCut.sweep (K.curve b) lateCap) ZE ∧
        Disjoint (AlignedCut.sweep (K.curve b) ZL) earlyCap := by
  let j := (1-u)*t+u*a
  let T := K.curve t
  let d := axis K a t
  let S := leftLoop (source K a t) d u p
  let R := rightLoop (source K a t) d u p
  have mark : K.curve j-T=p • d := hit
  obtain ⟨ε,ep,wall⟩ := protected_spectators K ha ht ex ord (Ioo_subset_Icc_self hu)
    (Ioo_subset_Icc_self hp) hit
  have ck := (K.analytic.contDiff (n:=1)).continuous
  obtain ⟨γ,gp,nearJ⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x:=j)) ε ep
  obtain ⟨η,et,nearT⟩ := Metric.continuousAt_iff.mp (ck.continuousAt (x:=t)) ε ep
  let δ := min γ η
  refine ⟨ε,ep,δ,lt_min gp et,?_⟩
  intro l r b ld rd bd v m n m' n' hv hm hn hm' hn' ZE ZL inE inL
  dsimp only
  have dγ : δ≤γ := min_le_left ..
  have dη : δ≤η := min_le_right ..
  have small := nearT (bd.trans_le dη)
  have ⟨swLoop,swSites⟩ := wall (K.curve b-T) (by simpa [dist_eq_norm,T] using! small.le)
  let W (s t : ℝ) := {x : Space | x-T ∈ cthickening ε (axisPart d s t)}
  have convexW (s t : ℝ) : Convex ℝ (W s t) := physical_axis_convex T d s t ε
  have pIn {s t' z : ℝ} (hz : dist z j < δ) (between : p∈Icc s t') : K.curve z ∈ W s t' := by
    change K.curve z-T ∈ cthickening ε (axisPart d s t')
    apply mem_cthickening_of_dist_le _ (K.curve j-T) ε (axisPart d s t') ⟨p,between,mark.symm⟩
    simpa only [dist_sub_right] using! (nearJ (hz.trans_le dγ)).le
  have earlyP := pIn ld (left_mem_Icc.mpr hp.2.le)
  have earlyQ := pIn rd (left_mem_Icc.mpr hp.2.le)
  have lateP := pIn ld (right_mem_Icc.mpr hp.1.le)
  have lateQ := pIn rd (right_mem_Icc.mpr hp.1.le)
  have earlyA : K.curve a ∈ W p 1 := by
    change K.curve a-T ∈ cthickening ε (axisPart d p 1)
    apply self_subset_cthickening
    exact ⟨1,right_mem_Icc.mpr hp.2.le,one_smul ..⟩
  have lateB : K.curve b ∈ W 0 p := by
    change K.curve b-T ∈ cthickening ε (axisPart d 0 p)
    apply mem_cthickening_of_dist_le _ (0:Space) ε (axisPart d 0 p) ⟨0,left_mem_Icc.mpr hp.1.le,zero_smul ..⟩
    simpa [dist_eq_norm,T] using! small.le
  have earlyCorner := corner_in_convex (convexW p 1)
    (edge_in_convex (convexW p 1) earlyP earlyQ hv) earlyA earlyP hm hn
  have lateCorner := corner_in_convex (convexW 0 p)
    (edge_in_convex (convexW 0 p) lateP lateQ hv) lateB lateQ hm' hn'
  have allL := cthickening_subset_of_subset ε (show axisPart d 0 p ⊆ S from fun _ hx => .inr hx)
  have allE := cthickening_subset_of_subset ε (show axisPart d p 1 ⊆ R from fun _ hx => .inr hx)
  exact ⟨disjoint_left.mpr (fun _ hy hz => disjoint_left.mp swLoop
      (recenter_sweep T _ (fun _ h => allL (lateCorner h)) hy) (mem_tube.mp (inE hz))),
    disjoint_left.mpr (fun _ hy hz => disjoint_left.mp swSites
      (recenter_sweep T _ (fun _ h => mem_tube.mp (inL h)) hy) (allE (earlyCorner hz)))⟩

theorem spectator_buffer_clearances (K : AnalyticKnot) {a t u p : ℝ}
    (ha : a∈Ico (0:ℝ) 1) (ht : t∈Ioo a (a+1)) (ex : Exposed K a)
    (ord : Aligned (source K a t) (axis K a t)) (hu : u∈Ioo (0:ℝ) 1)
    (hp : p∈Ioo (0:ℝ) 1) (hit : source K a t u=p • axis K a t) :
    let j := (1-u)*t+u*a
    ∃ ε>0, ∃ δ>0, ∀ l r b : ℝ,
      dist l j < δ → dist r j < δ → dist b t < δ →
      ∀ {v m n m' n' : ℝ}, v∈Icc (0:ℝ) 1 →
        m∈Ioo (0:ℝ) 1 → n∈Ioo (0:ℝ) 1 → m'∈Ioo (0:ℝ) 1 → n'∈Ioo (0:ℝ) 1 →
      ∀ ZE ZL : Set Space, ZE ⊆ tube K a t (Ioc p 1) ε → ZL ⊆ tube K a t (Ico 0 p) ε →
        let x := edge (K.curve l) (K.curve r) v
        let earlyCap := asymmetricCorner x (K.curve a) (K.curve l) m n '' Icc (-1:ℝ) 1
        let lateCap := asymmetricCorner x (K.curve b) (K.curve r) m' n' '' Icc (-1:ℝ) 1
        Disjoint (AlignedCut.sweep (K.curve b) (closedArc K r b ∪ lateCap)) ZE ∧
        Disjoint (AlignedCut.sweep (K.curve b) ZL) ((closedArc K a l ∪ earlyCap) ∪ ZE) := by
  dsimp only
  let j := (1-u)*t+u*a
  obtain ⟨c,cp,d,dp,corners⟩ := spectator_corner_clearances K ha ht ex ord hu hp hit
  obtain ⟨h,hp',protect⟩ := nearby_private_protection K ha ht ex ord hu hp hit
  obtain ⟨q,qp,near⟩ := Metric.eventually_nhds_iff.mp protect
  refine ⟨min c h,lt_min cp hp',min d q,lt_min dp qp,?_⟩
  intro l r b ld rd bd v m n m' n' hv hm hn hm' hn' ZE ZL zE zL
  have thin {I : Set ℝ} {e z : ℝ} (le : e ≤ z) :
      tube K a t I e ⊆ tube K a t I z :=
    fun _ hx => mem_tube.mpr (cthickening_mono le _ (mem_tube.mp hx))
  obtain ⟨cornerE,cornerL⟩ := corners l r b (ld.trans_le (min_le_left ..))
    (rd.trans_le (min_le_left ..)) (bd.trans_le (min_le_left ..)) hv hm hn hm' hn' ZE ZL
    (zE.trans (thin (min_le_left ..))) (zL.trans (thin (min_le_left ..)))
  obtain ⟨front,back⟩ := near (y:=((r,b),(a,l))) (by
    simp only [Prod.dist_eq,dist_self]
    exact max_lt (max_lt (rd.trans_le (min_le_right ..)) (bd.trans_le (min_le_right ..)))
      (max_lt qp (ld.trans_le (min_le_right ..))))
  have srcE {z} (hz : z ∈ closedArc K a l) : z-K.curve t ∈ privateArc K t (a,l) :=
    ⟨z,hz,rfl⟩
  have srcL {z} (hz : z ∈ closedArc K r b) : z-K.curve t ∈ privateArc K t (r,b) :=
    ⟨z,hz,rfl⟩
  have eZE := zE.trans (thin (min_le_right c h))
  have eZL := zL.trans (thin (min_le_right c h))
  try dsimp only at cornerE cornerL ⊢
  constructor
  · apply disjoint_left.mpr
    rintro y ⟨s,hs,x,hx,rfl⟩ hz
    rcases hx with orig|cap
    · apply disjoint_left.mp back _ (mem_tube.mp (eZE hz))
      exact recenter_sweep (K.curve t) _ (fun _ => srcL) ⟨s,hs,x,orig,rfl⟩
    · exact disjoint_left.mp cornerE ⟨s,hs,x,cap,rfl⟩ hz
  · apply disjoint_left.mpr
    intro y hy hz
    have inSweep := recenter_sweep (K.curve t) _ (fun _ z => mem_tube.mp (eZL z)) hy
    rcases hz with (orig|cap)|sec
    · exact disjoint_left.mp front inSweep (.inl (srcE orig))
    · exact disjoint_left.mp cornerL hy cap
    · exact disjoint_left.mp front inSweep (.inr (mem_tube.mp (eZE sec)))

end Trefoil.OneHole.Extraction.DirectAligned
