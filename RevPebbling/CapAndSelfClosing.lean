import RevPebbling.FloorAbsorb
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace RevPebbling.CapAndSelfClosing

open Real

theorem cap_step (n : Nat) : 2 ^ (n + 1) - 1 = 1 + (2 ^ n - 1) + (2 ^ n - 1) := by
  have h : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
  omega

theorem cap_step_le (n : Nat) : 2 ^ (n + 1) - 1 ≤ 1 + (2 ^ n - 1) + (2 ^ n - 1) :=
  le_of_eq (cap_step n)

theorem self_closing {A B Θ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hΘ : Real.log (A / B) / Real.log 2 ≤ Θ) :
    A * (2 : ℝ) ^ (-Θ) ≤ B := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hAB : (0 : ℝ) < A / B := div_pos hA hB

  have h1 : (A / B) ≤ (2 : ℝ) ^ Θ := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hΘ
    have hid : (2 : ℝ) ^ (Real.log (A / B) / Real.log 2) = A / B := by
      rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [show Real.log 2 * (Real.log (A / B) / Real.log 2) = Real.log (A / B) by
        field_simp]
      exact Real.exp_log hAB
    rwa [hid] at h
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Θ := Real.rpow_pos_of_pos (by norm_num) _
  have hneg : (2 : ℝ) ^ (-Θ) = ((2 : ℝ) ^ Θ)⁻¹ := Real.rpow_neg (by norm_num) Θ
  rw [hneg]
  rw [div_le_iff₀ hB] at h1
  rw [mul_inv_le_iff₀ hpow]
  nlinarith [h1, hpow, hB]

theorem self_closing_cap {B Θ : ℝ} (hB : 0 < B)
    (hΘ : Real.log ((2 * B + 1) / B) / Real.log 2 ≤ Θ) :
    (2 * B + 1) * (2 : ℝ) ^ (-Θ) ≤ B :=
  self_closing (by linarith) hB hΘ

theorem self_closing_floor {A B Θ I : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hΘ : Real.log (A / B) / Real.log 2 ≤ Θ) :
    ⌊A * (2 : ℝ) ^ (-Θ) * (2 : ℝ) ^ (-I)⌋ ≤ 1 + ⌊B * (2 : ℝ) ^ (-I)⌋ := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-I) := Real.rpow_pos_of_pos (by norm_num) _
  have h := self_closing hA hB hΘ
  have hmul : A * (2 : ℝ) ^ (-Θ) * (2 : ℝ) ^ (-I) ≤ B * (2 : ℝ) ^ (-I) :=
    mul_le_mul_of_nonneg_right h (le_of_lt hpos)
  have hfl : ⌊A * (2 : ℝ) ^ (-Θ) * (2 : ℝ) ^ (-I)⌋ ≤ ⌊B * (2 : ℝ) ^ (-I)⌋ :=
    Int.floor_le_floor hmul
  omega

end RevPebbling.CapAndSelfClosing
