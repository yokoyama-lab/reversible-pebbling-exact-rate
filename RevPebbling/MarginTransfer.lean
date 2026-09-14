import RevPebbling.BalanceIdentity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace RevPebbling.MarginTransfer

open Real MeasureTheory intervalIntegral

theorem one_sub_le_two_rpow_neg (k : ℝ) :
    1 - k * Real.log 2 ≤ (2 : ℝ) ^ (-k) := by
  have h := RevPebbling.BalanceIdentity.two_rpow_sub_one_ge (-k)
  have : (-k) * Real.log 2 = -(k * Real.log 2) := by ring
  rw [this] at h
  linarith

theorem two_rpow_shift_ge {X K : ℝ} :
    (2 : ℝ) ^ X - (2 : ℝ) ^ X * Real.log 2 * |K| ≤ (2 : ℝ) ^ X * (2 : ℝ) ^ (-K) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ X := Real.rpow_pos_of_pos (by norm_num) _
  have hb : 1 - K * Real.log 2 ≤ (2 : ℝ) ^ (-K) := one_sub_le_two_rpow_neg K
  have habs : -(|K| * Real.log 2) ≤ -(K * Real.log 2) := by
    have h1 : K ≤ |K| := le_abs_self K
    have h2 : (0 : ℝ) ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
    nlinarith
  nlinarith [hpos, hb, habs]

theorem min_sub_max_le (a b α β : ℝ) :
    min a b - max α β ≤ min (a - α) (b - β) := by
  refine le_min ?_ ?_
  · have h1 : min a b ≤ a := min_le_left a b
    have h2 : α ≤ max α β := le_max_left α β
    linarith
  · have h1 : min a b ≤ b := min_le_right a b
    have h2 : β ≤ max α β := le_max_right α β
    linarith

theorem abs_integral_le_half_mul_sq {g : ℝ → ℝ} {M s : ℝ} (hs : 0 ≤ s)
    (hint : IntervalIntegrable g volume 0 s)
    (hg : ∀ σ ∈ Set.Icc (0 : ℝ) s, |g σ| ≤ M * σ) :
    |∫ σ in (0 : ℝ)..s, g σ| ≤ M * s ^ 2 / 2 := by
  have habs : IntervalIntegrable (fun σ => |g σ|) volume 0 s := hint.abs
  have hlin : IntervalIntegrable (fun σ => M * σ) volume 0 s :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 s
  have h1 : |∫ σ in (0 : ℝ)..s, g σ| ≤ ∫ σ in (0 : ℝ)..s, |g σ| :=
    intervalIntegral.abs_integral_le_integral_abs hs
  have h2 : (∫ σ in (0 : ℝ)..s, |g σ|) ≤ ∫ σ in (0 : ℝ)..s, M * σ :=
    intervalIntegral.integral_mono_on hs habs hlin hg
  have h3 : (∫ σ in (0 : ℝ)..s, M * σ) = M * s ^ 2 / 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  linarith

end RevPebbling.MarginTransfer
