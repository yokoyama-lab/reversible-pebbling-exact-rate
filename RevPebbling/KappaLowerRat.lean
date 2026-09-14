import RevPebbling.CriticalRootRat
import RevPebbling.KappaLtHalf

namespace RevPebbling.KappaLowerRat

open RevPebbling.CriticalRoot RevPebbling.CriticalRootRat Real

theorem two_rpow_neg_100_43_le :
    (2 : ℝ) ^ (-(100 : ℝ) / 43) ≤ 1995 / 10000 := by
  have hx : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hs : (0 : ℝ) ≤ 1995 / 10000 := by norm_num
  have hcert : ((1 : ℝ) / 2) ^ (100 : ℕ) ≤ ((1995 : ℝ) / 10000) ^ (43 : ℕ) := by
    norm_num
  have h := rpow_div_le hx hs (n := 43) (m := 100) (by norm_num) hcert
  have hid : ((1 : ℝ) / 2) ^ (((100 : ℕ) : ℝ) / ((43 : ℕ) : ℝ))
      = (2 : ℝ) ^ (-(100 : ℝ) / 43) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    norm_num
  rwa [hid] at h

theorem two_rpow_neg_two_thirds_le :
    (2 : ℝ) ^ (-(2 : ℝ) / 3) ≤ 63 / 100 := by
  have hx : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hs : (0 : ℝ) ≤ 63 / 100 := by norm_num
  have hcert : ((1 : ℝ) / 2) ^ (2 : ℕ) ≤ ((63 : ℝ) / 100) ^ (3 : ℕ) := by
    norm_num
  have h := rpow_div_le hx hs (n := 3) (m := 2) (by norm_num) hcert
  have hid : ((1 : ℝ) / 2) ^ (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))
      = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    norm_num
  rwa [hid] at h

theorem G_at_witness_le_one : G (3 / 2) (6307 / 5000) ≤ 1 := by
  have h1 : ((6307 : ℝ) / 5000) ^ (-(3 : ℝ) / 2) ≤ 705864 / 1000000 := by
    have hx : (0 : ℝ) ≤ 5000 / 6307 := by norm_num
    have hs : (0 : ℝ) ≤ 705864 / 1000000 := by norm_num
    have hcert : ((5000 : ℝ) / 6307) ^ (3 : ℕ) ≤ ((705864 : ℝ) / 1000000) ^ (2 : ℕ) := by
      norm_num
    have h := rpow_div_le hx hs (n := 2) (m := 3) (by norm_num) hcert
    have hid : ((5000 : ℝ) / 6307) ^ (((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
        = ((6307 : ℝ) / 5000) ^ (-(3 : ℝ) / 2) := by
      rw [show (5000 : ℝ) / 6307 = ((6307 : ℝ) / 5000)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    rwa [hid] at h
  have h2 : ((1 : ℝ) + 6307 / 5000) ^ (-(3 : ℝ) / 2) ≤ 294059 / 1000000 := by
    have he : (1 : ℝ) + 6307 / 5000 = 11307 / 5000 := by norm_num
    rw [he]
    have hx : (0 : ℝ) ≤ 5000 / 11307 := by norm_num
    have hs : (0 : ℝ) ≤ 294059 / 1000000 := by norm_num
    have hcert : ((5000 : ℝ) / 11307) ^ (3 : ℕ) ≤ ((294059 : ℝ) / 1000000) ^ (2 : ℕ) := by
      norm_num
    have h := rpow_div_le hx hs (n := 2) (m := 3) (by norm_num) hcert
    have hid : ((5000 : ℝ) / 11307) ^ (((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))
        = ((11307 : ℝ) / 5000) ^ (-(3 : ℝ) / 2) := by
      rw [show (5000 : ℝ) / 11307 = ((11307 : ℝ) / 5000)⁻¹ by norm_num,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
      norm_num
    rwa [hid] at h
  have hneg : -((3 : ℝ) / 2) = -(3 : ℝ) / 2 := by ring
  unfold G
  rw [hneg]
  linarith

theorem root_le_witness {ρ : ℝ} (hρ : 0 < ρ) (hg : G (3 / 2) ρ = 1) :
    ρ ≤ 6307 / 5000 :=
  root_le_of_G_le (by norm_num) hρ (by norm_num) hg G_at_witness_le_one

theorem C2_pow {ρ : ℝ} (hρ : 0 < ρ) (hg : G (3 / 2) ρ = 1) :
    ρ ^ (48 : ℕ) < 2 ^ (17 : ℕ) := by
  have hle : ρ ≤ 6307 / 5000 := root_le_witness hρ hg
  have hmono : ρ ^ (48 : ℕ) ≤ ((6307 : ℝ) / 5000) ^ (48 : ℕ) :=
    pow_le_pow_left₀ (le_of_lt hρ) hle 48
  have hnum : ((6307 : ℝ) / 5000) ^ (48 : ℕ) < 2 ^ (17 : ℕ) := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    norm_num
  linarith

theorem C3_sum_lt_one {ρ : ℝ} (hρ : 0 < ρ) (hg : G (3 / 2) ρ = 1) :
    (2 : ℝ) ^ (-(100 : ℝ) / 43) + ρ * (2 : ℝ) ^ (-(2 : ℝ) / 3) < 1 := by
  have hle : ρ ≤ 6307 / 5000 := root_le_witness hρ hg
  have hb1 : (2 : ℝ) ^ (-(100 : ℝ) / 43) ≤ 1995 / 10000 := two_rpow_neg_100_43_le
  have hb2 : (2 : ℝ) ^ (-(2 : ℝ) / 3) ≤ 63 / 100 := two_rpow_neg_two_thirds_le
  have hb2pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul : ρ * (2 : ℝ) ^ (-(2 : ℝ) / 3) ≤ (6307 / 5000) * (63 / 100) := by
    calc ρ * (2 : ℝ) ^ (-(2 : ℝ) / 3) ≤ (6307 / 5000) * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
          exact mul_le_mul_of_nonneg_right hle (le_of_lt hb2pos)
      _ ≤ (6307 / 5000) * (63 / 100) := by
          exact mul_le_mul_of_nonneg_left hb2 (by norm_num)
  have : (1995 : ℝ) / 10000 + (6307 / 5000) * (63 / 100) < 1 := by norm_num
  linarith

theorem C4 : (43 : ℝ) / 100 * (27 / 10) ≥ 1 := by norm_num

end RevPebbling.KappaLowerRat
