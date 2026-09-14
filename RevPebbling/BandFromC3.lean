import RevPebbling.SeamBand

namespace RevPebbling.BandFromC3

open Real

variable {q_h lam ζ : ℝ}

theorem second_branch_ge_half (hq : 0 < q_h)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam)) :
    1 / 2 ≤ (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ (-q_h) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (1 / q_h) := Real.rpow_pos_of_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ (-(1 / q_h)) = ((2 : ℝ) ^ (1 / q_h))⁻¹ :=
    Real.rpow_neg (by norm_num) _

  have hsplit : (2 : ℝ) ^ (1 / q_h - lam) = (2 : ℝ) ^ (1 / q_h) * (2 : ℝ) ^ (-lam) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  have hle : 1 + (2 : ℝ) ^ (1 / q_h - lam) ≤ (2 : ℝ) ^ (1 / q_h) := by

    rw [hinv] at hC3
    have hmul := mul_le_mul_of_nonneg_left hC3 (le_of_lt hpow)
    rw [mul_inv_cancel₀ (ne_of_gt hpow)] at hmul

    rw [hsplit]
    nlinarith [hmul, hpow]

  have hbase : (0 : ℝ) < 1 + (2 : ℝ) ^ (1 / q_h - lam) := by
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 / q_h - lam)
    linarith
  have hpow_le : (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ q_h ≤ 2 := by
    have h1 : (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ q_h
        ≤ ((2 : ℝ) ^ (1 / q_h)) ^ q_h :=
      Real.rpow_le_rpow (le_of_lt hbase) hle (le_of_lt hq)
    have h2 : ((2 : ℝ) ^ (1 / q_h)) ^ q_h = 2 := by
      rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ (ne_of_gt hq),
          Real.rpow_one]
    rwa [h2] at h1

  have hposq : (0 : ℝ) < (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ q_h :=
    Real.rpow_pos_of_pos hbase _
  have hneg : (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ (-q_h)
      = ((1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ q_h)⁻¹ :=
    Real.rpow_neg (le_of_lt hbase) _
  rw [hneg]
  rw [le_inv_comm₀ (by norm_num) hposq]
  linarith

theorem band_linear_lower (hq : 0 < q_h) (_hζ : 0 ≤ ζ)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam)) :
    q_h * Real.log 2 / 2 * ζ
      ≤ (2 : ℝ) ^ (q_h * ζ - 1) + (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ (-q_h) - 1 := by
  have hsecond : 1 / 2 ≤ (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ (-q_h) :=
    second_branch_ge_half hq hC3

  have hhalf : (2 : ℝ) ^ (q_h * ζ - 1) = (2 : ℝ) ^ (q_h * ζ) / 2 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have htan : q_h * ζ * Real.log 2 ≤ (2 : ℝ) ^ (q_h * ζ) - 1 :=
    RevPebbling.BalanceIdentity.two_rpow_sub_one_ge (q_h * ζ)
  rw [hhalf]
  linarith

end RevPebbling.BandFromC3
