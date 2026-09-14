import RevPebbling.MarginTransfer

namespace RevPebbling.SeamBand

open Real

variable {q_h ζ : ℝ}

theorem branch_sum (hq : 0 < q_h) (ζ : ℝ) :
    (2 : ℝ) ^ (-1 + q_h * ζ) + (2 : ℝ) ^ (-(q_h * (1 / q_h - ζ)))
      = (2 : ℝ) ^ (q_h * ζ) := by
  have hne : q_h ≠ 0 := ne_of_gt hq
  have hid : -(q_h * (1 / q_h - ζ)) = -1 + q_h * ζ := by
    field_simp
    ring
  rw [hid]
  have hsum : (2 : ℝ) ^ (-1 + q_h * ζ) + (2 : ℝ) ^ (-1 + q_h * ζ)
      = 2 * (2 : ℝ) ^ (-1 + q_h * ζ) := by ring

  have key : (2 : ℝ) ^ (q_h * ζ) = 2 * (2 : ℝ) ^ (-1 + q_h * ζ) := by
    have h := Real.rpow_add (by norm_num : (0:ℝ) < 2) 1 (-1 + q_h * ζ)
    rw [Real.rpow_one] at h
    rw [show (1 : ℝ) + (-1 + q_h * ζ) = q_h * ζ by ring] at h
    exact h
  rw [hsum, key]

theorem band_margin_ge (hq : 0 < q_h) (ζ : ℝ) :
    q_h * ζ * Real.log 2
      ≤ ((2 : ℝ) ^ (-1 + q_h * ζ) + (2 : ℝ) ^ (-(q_h * (1 / q_h - ζ)))) - 1 := by
  rw [branch_sum hq ζ]
  exact RevPebbling.BalanceIdentity.two_rpow_sub_one_ge (q_h * ζ)

theorem head_long_enough {H lam : ℝ} (hq : 0 < q_h)
    (hH : lam + 1 / q_h ≤ H) {δ : ℝ} (hδ : δ ≤ 1 / q_h) :
    lam + δ ≤ H := by linarith

end RevPebbling.SeamBand
