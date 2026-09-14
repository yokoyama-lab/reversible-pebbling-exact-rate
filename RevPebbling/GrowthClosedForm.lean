import RevPebbling.GrowthRate
import RevPebbling.RowMax

namespace RevPebbling.GrowthClosedForm

open RevPebbling.GrowthRate RevPebbling.RowMax

theorem one_le_sqrt_two : (1 : ℝ) ≤ Real.sqrt 2 := by
  have h : Real.sqrt 1 ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  rwa [Real.sqrt_one] at h

theorem sqrt_two_pow_two_mul (k : ℕ) : (Real.sqrt 2) ^ (2 * k) = (2 : ℝ) ^ k := by
  rw [pow_mul, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem two_pow_half_le_sqrt_two_pow (n : ℕ) :
    (2 : ℝ) ^ (n / 2) ≤ (Real.sqrt 2) ^ n := by
  have hle : 2 * (n / 2) ≤ n := by omega
  calc (2 : ℝ) ^ (n / 2) = (Real.sqrt 2) ^ (2 * (n / 2)) :=
        (sqrt_two_pow_two_mul (n / 2)).symm
    _ ≤ (Real.sqrt 2) ^ n := pow_le_pow_right₀ one_le_sqrt_two hle

theorem pos_fRow : Pos fRow := fun p _ => fRow_pos p

theorem growth_le_two_sqrt_two (hsub : Submult fRow) :
    growth hsub pos_fRow ≤ 2 * Real.sqrt 2 := by
  have hsqrt_pos : (0:ℝ) < Real.sqrt 2 := by
    have := one_le_sqrt_two; linarith
  refine growth_le_of_geometric hsub pos_fRow (B := 2 * Real.sqrt 2) (C := 2)
    (by positivity) (by norm_num) ?_
  intro k
  match k with
  | 0 =>
      have hs := one_le_sqrt_two
      have hf : ((fRow (0 + 1) : ℕ) : ℝ) = 1 := by norm_num [fRow]
      rw [hf, pow_one]
      nlinarith
  | j + 1 =>

      have hnat := fRow_envelope j
      have hcast : (fRow (j + 2) : ℝ)
          ≤ (2:ℝ) ^ (j + 3) * (2:ℝ) ^ ((j + 2) / 2) := by
        exact_mod_cast hnat

      have hhalf := two_pow_half_le_sqrt_two_pow (j + 2)
      have hmul : (2:ℝ) ^ (j + 3) * (2:ℝ) ^ ((j + 2) / 2)
          ≤ (2:ℝ) ^ (j + 3) * (Real.sqrt 2) ^ (j + 2) :=
        mul_le_mul_of_nonneg_left hhalf (by positivity)

      have heq : (2:ℝ) ^ (j + 3) * (Real.sqrt 2) ^ (j + 2)
          = 2 * (2 * Real.sqrt 2) ^ (j + 2) := by
        rw [mul_pow, pow_succ]
        ring
      calc (fRow (j + 1 + 1) : ℝ) = (fRow (j + 2) : ℝ) := by norm_num
        _ ≤ (2:ℝ) ^ (j + 3) * (2:ℝ) ^ ((j + 2) / 2) := hcast
        _ ≤ (2:ℝ) ^ (j + 3) * (Real.sqrt 2) ^ (j + 2) := hmul
        _ = 2 * (2 * Real.sqrt 2) ^ (j + 2) := heq
        _ = 2 * (2 * Real.sqrt 2) ^ (j + 1 + 1) := by norm_num

theorem growth_le_2_8285 (hsub : Submult fRow) :
    growth hsub pos_fRow ≤ 28285 / 10000 := by
  have h : Real.sqrt 2 ≤ 141425 / 100000 := by
    have h1 : (2:ℝ) ≤ (141425 / 100000 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt 2 ≤ Real.sqrt ((141425 / 100000 : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 141425 / 100000)] at h2
  have hg := growth_le_two_sqrt_two hsub
  linarith

end RevPebbling.GrowthClosedForm
