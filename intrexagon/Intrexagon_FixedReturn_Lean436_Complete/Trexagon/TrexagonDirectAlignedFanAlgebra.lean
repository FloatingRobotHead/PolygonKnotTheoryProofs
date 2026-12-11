import TrexagonCompat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Trefoil.OneHole.Extraction.DirectAligned

theorem return_slope_between {dP dQ dB nP nQ nB v w : ℝ}
    (dp : 0 < dP) (dq : 0 < dQ) (ord : nP/dP < nQ/dQ)
    (vp : 0<v) (vq : v<1) (wp : 0<w)
    (depth : (1-v)*dP + v*dQ = w*dB)
    (num : (1-v)*nP + v*nQ = w*nB) :
    0 < dB ∧ nP/dP < nB/dB ∧ nB/dB < nQ/dQ := by
  have pw : 0 < 1-v := sub_pos.mpr vq
  have pos : 0 < w*dB := depth ▸ add_pos (mul_pos pw dp) (mul_pos vp dq)
  have db : 0 < dB := (mul_pos_iff_of_pos_left wp).mp pos
  have cross : nP*dQ < nQ*dP := (div_lt_div_iff₀ dp dq).mp ord
  have lo : 0 < w*(nB*dP-nP*dB) := by
    calc
      0 < v*(nQ*dP-nP*dQ) := mul_pos vp (sub_pos.mpr cross)
      _ = ((1-v)*nP+v*nQ)*dP - nP*((1-v)*dP+v*dQ) := by ring
      _ = w*(nB*dP-nP*dB) := by rw [num,depth]; ring
  have hi : 0 < w*(nQ*dB-nB*dQ) := by
    calc
      0 < (1-v)*(nQ*dP-nP*dQ) := mul_pos pw (sub_pos.mpr cross)
      _ = nQ*((1-v)*dP+v*dQ)-((1-v)*nP+v*nQ)*dQ := by ring
      _ = w*(nQ*dB-nB*dQ) := by rw [num,depth]; ring
  exact ⟨db,(div_lt_div_iff₀ dp db).mpr (sub_pos.mp ((mul_pos_iff_of_pos_left wp).mp lo)),
    (div_lt_div_iff₀ db dq).mpr (sub_pos.mp ((mul_pos_iff_of_pos_left wp).mp hi))⟩

theorem fan_separator_signs {n d nP dP nQ dQ h : ℝ} (dp : 0<d)
    (lo : nP/dP < h) (hi : h < nQ/dQ) :
    (n/d ≤ nP/dP → n-h*d<0) ∧ (nQ/dQ ≤ n/d → 0<n-h*d) := by
  constructor
  · intro lower; exact sub_neg.mpr ((div_lt_iff₀ dp).mp (lower.trans_lt lo))
  · intro upper; exact sub_pos.mpr ((lt_div_iff₀ dp).mp (hi.trans_le upper))

end Trefoil.OneHole.Extraction.DirectAligned
