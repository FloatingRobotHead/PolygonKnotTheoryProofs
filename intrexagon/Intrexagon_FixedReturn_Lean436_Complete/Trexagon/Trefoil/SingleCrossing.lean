import TrexagonCompat
import Trefoil.SpectatorCut

namespace Trefoil
open Set Filter Metric
open scoped Topology

theorem unique_cut_plane_time (K : AnalyticKnot) {a t u : ℝ}
    (transverse : transverseHit K a t u) :
    ∃ δ > 0, ∀ l ∈ ball u δ, ∀ r ∈ ball u δ, l < r →
      ∀ N : Space →L[ℝ] ℝ, N ≠ 0 → N (K.curve l) = N (K.curve r) →
      {s ∈ ball t δ | N (K.curve s) = N (K.curve a)}.Subsingleton := by
  let V (q : ℝ × ℝ × ℝ) : Fin 3 → Space :=
    ![deriv K.curve q.1, deriv K.curve q.2.1, K.curve q.2.2 - K.curve a]
  have independent : LinearIndependent ℝ (V (t,u,t)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro k eq i
    simp only [Fin.sum_univ_three] at eq
    obtain ⟨x,y,z⟩ := transverse _ _ _ eq
    fin_cases i <;> assumption
  have dc := (K.analytic.contDiff (n := 1)).continuous_deriv le_rfl
  have cv : Continuous K.curve := (K.analytic.contDiff (n := 1)).continuous
  have cont : Continuous V := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact dc.comp continuous_fst
    · exact dc.comp (continuous_fst.comp continuous_snd)
    · exact (cv.comp (continuous_snd.comp continuous_snd)).sub continuous_const
  obtain ⟨δ, hδ, stable⟩ := Metric.mem_nhds_iff.mp
    (cont.continuousAt.eventually (isOpen_setOf_linearIndependent.mem_nhds independent))
  refine ⟨δ,hδ,?_⟩
  intro l hl r hr lr N nonzero equal
  have D (s) : HasDerivAt (fun x => N (K.curve x)) (N (deriv K.curve s)) s :=
    N.hasFDerivAt.comp_hasDerivAt s (K.analytic s trivial).differentiableAt.hasDerivAt
  have rolle {p q : ℝ} (pq : p < q) (eq : N (K.curve p) = N (K.curve q)) :=
    exists_hasDerivAt_eq_zero pq (N.continuous.comp cv).continuousOn eq (fun s _ => D s)
  obtain ⟨c,hc,dC⟩ := rolle lr equal
  have between {v p q s : ℝ} (pnear : p ∈ ball v δ) (qnear : q ∈ ball v δ)
      (hs : s ∈ Ioo p q) : s ∈ ball v δ := by
    rw [Real.ball_eq_Ioo] at *
    exact ⟨pnear.1.trans hs.1, hs.2.trans qnear.2⟩
  have cnear := between hl hr hc
  have impossible {p q : ℝ} (hp : p ∈ ball t δ) (hq : q ∈ ball t δ) (pq : p < q)
      (ep : N (K.curve p) = N (K.curve a)) (eq : N (K.curve q) = N (K.curve a)) : False := by
    obtain ⟨d,hd,dD⟩ := rolle pq (ep.trans eq.symm)
    have ds := between hp hq hd
    have hV : LinearIndependent ℝ (V (d,c,p)) :=
      stable (show (d,c,p) ∈ ball (t,u,t) δ by
        simpa only [mem_ball, Prod.dist_eq, max_lt_iff] using! And.intro ds (And.intro cnear hp))
    let B := basisOfLinearIndependentOfCardEqFinrank hV
      (by simp [finrank_euclideanSpace_fin] : Fintype.card (Fin 3) = Module.finrank ℝ Space)
    have bV : (B : Fin 3 → Space) = V (d,c,p) := coe_basisOfLinearIndependentOfCardEqFinrank _ _
    apply nonzero
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro i
    change N ((B : Fin 3 → Space) i) = 0
    rw [bV]
    fin_cases i
    · exact dD
    · exact dC
    · change N (K.curve p - K.curve a) = 0
      simp [ep]
  intro p hp q hq
  rcases lt_trichotomy p q with h|h|h
  · exact (impossible hp.1 hq.1 h hp.2 hq.2).elim
  · exact h
  · exact (impossible hq.1 hp.1 h hq.2 hp.2).elim

def cutContact (K : AnalyticKnot) (a l r s : ℝ) : Prop :=
  (∃ x ∈ Ioo a s, x ∉ Ioo l r ∧ ∃ v ∈ Ioo (0:ℝ) 1,
    K.curve x = edge (K.curve a) (K.curve s) v) ∨
  ¬ Disjoint (edge (K.curve a) (K.curve s) '' Ioo 0 1)
    (edge (K.curve l) (K.curve r) '' Icc 0 1)

theorem unique_transverse_cut_loss (K : AnalyticKnot) {a u p t q z : ℝ}
    (ha : a ∈ Ico 0 1) (au : a < u) (ut : u < t) (pt : p < t) (tq : t < q)
    (qturn : q < a+1) (hz : z ∈ Ioo (0 : ℝ) 1)
    (hit : K.curve u = edge (K.curve a) (K.curve t) z)
    (single : ∀ x ∈ Ioo a t, ∀ v ∈ Ioo (0:ℝ) 1,
      K.curve x = edge (K.curve a) (K.curve t) v → x = u)
    (transverse : transverseHit K a t u)
    (left : ∀ s ∈ Ico p t, ¬contact K a s ∧ IsUnknot (shortcut K a s))
    (right : ∀ s ∈ Ioc t q, ¬contact K a s ∧ ¬IsUnknot (shortcut K a s)) :
    ∃ l r L R b w : ℝ, a < l ∧ l < u ∧ u < r ∧ r < L ∧
      p < L ∧ L < t ∧ t < R ∧ R < q ∧ b ∈ Ioo L R ∧ w ∈ Ioo 0 1 ∧
      edge (K.curve l) (K.curve r) (1/2) = edge (K.curve a) (K.curve b) w ∧
      LinearIndependent ℝ ![deriv K.curve b,K.curve r-K.curve l,K.curve b-K.curve a] ∧
      Disjoint (edge (K.curve l) (K.curve r) '' Ioo 0 1)
        (K.curve '' Icc a l ∪ K.curve '' Icc r R) ∧
      (∀ s ∈ Icc L R, cutContact K a l r s ↔ s = b) ∧
      IsUnknot (cutShortcut K a l r L) ∧ ¬IsUnknot (cutShortcut K a l r R) := by
  obtain ⟨δ,δpos,unique⟩ := unique_cut_plane_time K transverse
  obtain ⟨L,hL⟩ := nonempty_Ioo.mpr (max_lt (max_lt pt ut) (show t-δ<t by linarith))
  obtain ⟨R,hR⟩ := nonempty_Ioo.mpr (lt_min tq (show t<t+δ by linarith))
  have pL := (le_max_left p u).trans_lt ((le_max_left ..).trans_lt hL.1)
  have uL := (le_max_right p u).trans_lt ((le_max_left ..).trans_lt hL.1)
  have Rq := hR.2.trans_le (min_le_left ..)
  have window {s : ℝ} (hs : s ∈ Icc L R) : s ∈ ball t δ := by
    rw [Real.ball_eq_Ioo]
    exact ⟨((le_max_right ..).trans_lt hL.1).trans_le hs.1,
      hs.2.trans_lt (hR.2.trans_le (min_le_right ..))⟩
  have leftEnd := left L ⟨pL.le,hL.2⟩
  have rightEnd := right R ⟨hR.1,Rq.le⟩
  obtain ⟨l,r,b,w,al,lu,ur,rL,Lb,bR,hw,cross,indep,isoL,isoR,hl,hr,clear⟩ :=
    transverse_cut_bracket_near K δpos ha au uL hL.2 hR.1 (Rq.trans qturn)
      hz hit transverse leftEnd.1 rightEnd.1
  obtain ⟨N,nl,nr,der,_,_,miss⟩ := crossed_secant_wall K cross indep
  have Nnz : N ≠ 0 := by
    rintro rfl
    have d0 : HasDerivAt (fun _ : ℝ => (0:ℝ)) 1 b := by simpa using! der
    have eq := d0.unique (hasDerivAt_const b (0:ℝ))
    norm_num at eq
  have intersection : ¬Disjoint (edge (K.curve a) (K.curve b) '' Ioo 0 1)
      (edge (K.curve l) (K.curve r) '' Icc 0 1) := by
    intro H
    exact Set.disjoint_left.mp H ⟨w,hw,rfl⟩ ⟨_,by constructor <;> norm_num,cross⟩
  have nb : N (K.curve b) = N (K.curve a) := by
    by_contra ne
    exact intersection (miss b ne)
  refine ⟨l,r,L,R,b,w,al,lu,ur,rL,pL,hL.2,hR.1,Rq,⟨Lb,bR⟩,hw,cross,indep,clear,?_,
    isoL.symm.trans leftEnd.2,fun trivial => rightEnd.2 (isoR.trans trivial)⟩
  intro s hs
  constructor
  · rintro (⟨x,hx,out,v,hv,H⟩|meet)
    · have old : contact K a s := ⟨x,hx,v,hv,H⟩
      rcases lt_trichotomy s t with st|eq|ts
      · exact ((left s ⟨pL.le.trans hs.1,st⟩).1 old).elim
      · subst s
        exact (out (single x hx v hv H ▸ ⟨lu,ur⟩)).elim
      · exact ((right s ⟨ts,hs.2.trans Rq.le⟩).1 old).elim
    · have ns : N (K.curve s) = N (K.curve a) := by
        by_contra ne
        exact meet (miss s ne)
      exact unique l hl r hr (lu.trans ur) N Nnz (nl.trans nr.symm)
        ⟨window hs,ns⟩ ⟨window ⟨Lb.le,bR.le⟩,nb⟩
  · rintro rfl
    exact Or.inr intersection

end Trefoil
