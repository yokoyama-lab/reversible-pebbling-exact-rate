import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace RevPebbling.BalanceIdentity

open Real

variable {ρ x : ℝ}

theorem two_rpow_neg_balance (hρ : 0 < ρ) :
    (2 : ℝ) ^ (-(Real.log (1 + ρ) / Real.log 2)) = (1 + ρ)⁻¹ := by
  have h1ρ : (0 : ℝ) < 1 + ρ := by linarith
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show Real.log 2 * -(Real.log (1 + ρ) / Real.log 2)
        = -Real.log (1 + ρ) by field_simp]
  rw [Real.exp_neg, Real.exp_log h1ρ]

theorem t_eq_delta_sub_log (hρ : 0 < ρ) :
    -(Real.log (1 - (2 : ℝ) ^ (-(Real.log (1 + ρ) / Real.log 2))) / Real.log 2)
      = Real.log (1 + ρ) / Real.log 2 - Real.log ρ / Real.log 2 := by
  have h1ρ : (0 : ℝ) < 1 + ρ := by linarith
  rw [two_rpow_neg_balance hρ]
  have hstep : (1 : ℝ) - (1 + ρ)⁻¹ = ρ / (1 + ρ) := by
    field_simp
    ring
  rw [hstep, Real.log_div (ne_of_gt hρ) (ne_of_gt h1ρ)]
  ring

theorem delta_sub_t_add_lam (q lam : ℝ) (hq : 0 < q) :
    (Real.log (1 + (2 : ℝ) ^ (1 / q - lam)) / Real.log 2)
      - (-(Real.log (1 - (2 : ℝ) ^
            (-(Real.log (1 + (2 : ℝ) ^ (1 / q - lam)) / Real.log 2))) / Real.log 2))
      + lam = 1 / q := by
  have hρ : (0 : ℝ) < (2 : ℝ) ^ (1 / q - lam) := Real.rpow_pos_of_pos (by norm_num) _
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [t_eq_delta_sub_log hρ]
  have hlogρ : Real.log ((2 : ℝ) ^ (1 / q - lam)) = (1 / q - lam) * Real.log 2 := by
    rw [Real.log_rpow (by norm_num)]
  rw [hlogρ]
  field_simp
  ring

theorem two_rpow_sub_one_ge (x : ℝ) :
    x * Real.log 2 ≤ (2 : ℝ) ^ x - 1 := by
  have h := Real.add_one_le_exp (x * Real.log 2)
  have hid : Real.exp (x * Real.log 2) = (2 : ℝ) ^ x := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_comm]
  rw [hid] at h
  linarith

end RevPebbling.BalanceIdentity
