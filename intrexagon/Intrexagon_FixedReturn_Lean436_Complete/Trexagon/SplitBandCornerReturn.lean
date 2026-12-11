import TrexagonCompat
import SplitBandCoreClearance
import Trefoil.SmoothingContacts

namespace Trefoil.OneHole.Extraction
open Set
noncomputable section

noncomputable def cornerReturn (X A B : Space) (h u : ℝ) : Space := X+h • (edge A B u-X)

theorem cornerReturn_full (X A B : Space) (u : ℝ) : cornerReturn X A B 1 u=edge A B u := by
  unfold cornerReturn; module

private theorem corner_endpoint (X A P : Space) {h : ℝ} (h0 : 0 ≤ h) :
    Tangle.cornerArc X A P h (-h) =X+h • (A-X) := by
  simp [Tangle.cornerArc,abs_of_nonneg h0]

private theorem only_contact {X A P V : Space} {h s c : ℝ} (hc : c≤h)
    (li : LinearIndependent ℝ ![V,A-X,P-X])
    (same : Tangle.cornerArc X A P h s = X+c • (A-X)) : c=h ∧ s= -h := by
  let p := (max |s| h-s)/2
  let q := (max |s| h+s)/2
  have rel : ∑ j, (![0,p-c,q] : Fin 3 → ℝ) j • (![V,A-X,P-X] : Fin 3 → Space) j=0 := by
    have eq : X+p • (A-X)+q • (P-X)=X+c • (A-X) := same
    calc _ = (X+p • (A-X)+q • (P-X))-(X+c • (A-X)) := by simp [Fin.sum_univ_three]; module
         _=0 := sub_eq_zero.mpr eq
  have z := Fintype.linearIndependent_iff.mp li ![0,p-c,q] rel
  have pc : p-c=0 := z 1
  have q0 : q=0 := z 2
  dsimp [p] at pc; dsimp [q] at q0
  constructor <;> linarith [le_max_right |s| h]

theorem cornerReturn_contacts (A B P Q X V : Space) {v w h u s : ℝ}
    (hw : w∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1)
    (xr : X=edge A B w) (xc : X=edge P Q v) (ind : LinearIndependent ℝ ![V,Q-P,B-A])
    (hp : 0<h) (hu : u∈Icc (0:ℝ) 1) :
    (Tangle.cornerArc X A P h s=cornerReturn X A B h u ↔ u=0 ∧ s= -h) ∧
    (Tangle.cornerArc X B Q h s=cornerReturn X A B h u ↔ u=1 ∧ s= -h) := by
  have li := Tangle.corner_directions_independent A B P Q X V hw hv xr xc ind
  have ax : A-X=(-w) • (B-A) := by rw [xr]; unfold edge; module
  have bx : B-X=(1-w) • (B-A) := by rw [xr]; unfold edge; module
  have ux : edge A B u-X=(u-w) • (B-A) := by rw [xr]; unfold edge; module
  let c := h*(1-u/w)
  let d := h*(1-(1-u)/(1-w))
  have aw : w≠0 := hw.1.ne'
  have bw : 0<1-w := sub_pos.mpr hw.2
  have cle : c≤h := by dsimp [c]; nlinarith [div_nonneg hu.1 hw.1.le]
  have dle : d≤h := by dsimp [d]; nlinarith [div_nonneg (sub_nonneg.mpr hu.2) bw.le]
  have viaA : cornerReturn X A B h u = X+c • (A-X) := by
    unfold cornerReturn; rw [ux,ax,smul_smul,smul_smul]; congr 2; dsimp [c]; field_simp <;> ring
  have viaB : cornerReturn X A B h u = X+d • (B-X) := by
    unfold cornerReturn; rw [ux,bx,smul_smul,smul_smul]; congr 2; dsimp [d]; field_simp [bw.ne'] <;> ring
  constructor
  · constructor
    · intro eq
      obtain ⟨ch,sh⟩ := only_contact cle li.1 (eq.trans viaA)
      have v : 1-u/w=1 := mul_left_cancel₀ hp.ne' (ch.trans (mul_one h).symm)
      have zero : u/w=0 := by linarith only [v]
      exact ⟨(div_eq_zero_iff.mp zero).resolve_right aw,sh⟩
    · rintro ⟨rfl,rfl⟩
      simpa [cornerReturn,edge] using! corner_endpoint X A P hp.le
  · constructor
    · intro eq
      obtain ⟨dh,sh⟩ := only_contact dle li.2 (eq.trans viaB)
      have v : 1-(1-u)/(1-w)=1 := mul_left_cancel₀ hp.ne' (dh.trans (mul_one h).symm)
      have zero : (1-u)/(1-w)=0 := by linarith only [v]
      have one := (div_eq_zero_iff.mp zero).resolve_right bw.ne'
      exact ⟨(sub_eq_zero.mp one).symm,sh⟩
    · rintro ⟨rfl,rfl⟩
      simpa [cornerReturn,edge] using! corner_endpoint X B Q hp.le

theorem PrivateCut.cornerReturn_clear {K : AnalyticKnot} {a l r b : ℝ} {G : GoodCut K}
    (cut : PrivateCut K a l r b G) {h w u : ℝ} (hh : h∈Ioo (0:ℝ) 1)
    (hw : w∈Ioo (0:ℝ) 1) (hu : u∈Icc (0:ℝ) 1) :
    cornerReturn (edge (K.curve a) (K.curve b) w) (K.curve a) (K.curve b) h u
      ∉ closedArc K a l ∪ closedArc K r b := by
  let t := (1-h)*w+h*u
  have low : 0<t := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh.2) hw.1) (mul_nonneg hh.1.le hu.1)
  have hi : t<1 := by
    have z := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh.2) (sub_pos.mpr hw.2))
      (mul_nonneg hh.1.le (sub_nonneg.mpr hu.2))
    dsimp [t]; linarith only [z]
  have same : cornerReturn (edge (K.curve a) (K.curve b) w) (K.curve a) (K.curve b) h u
      = edge (K.curve a) (K.curve b) t := by unfold cornerReturn edge t; module
  rw [same]
  rintro (hit|hit)
  · exact low.ne' ((cut.core_line_meets_ends t).1 hit)
  · exact hi.ne ((cut.core_line_meets_ends t).2 hit)

end
end Trefoil.OneHole.Extraction
