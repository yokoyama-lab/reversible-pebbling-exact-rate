import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.MinMax

namespace RevPebbling.FloorAbsorb

theorem floor_min (y z : ℝ) : ⌊min y z⌋ = min ⌊y⌋ ⌊z⌋ := by
  rcases le_total y z with h | h
  · rw [min_eq_left h, min_eq_left (Int.floor_le_floor h)]
  · rw [min_eq_right h, min_eq_right (Int.floor_le_floor h)]

theorem floor_absorb {x y₁ y_m μ : ℝ} (hμx : 1 ≤ μ * x)
    (hreal : x * (1 + μ) ≤ y₁ + y_m) :
    ⌊x⌋ ≤ 1 + ⌊y₁⌋ + ⌊y_m⌋ := by
  have h1 : (y₁ : ℝ) - 1 < (⌊y₁⌋ : ℝ) := Int.sub_one_lt_floor y₁
  have h2 : (y_m : ℝ) - 1 < (⌊y_m⌋ : ℝ) := Int.sub_one_lt_floor y_m
  have h3 : ((⌊x⌋ : ℤ) : ℝ) ≤ x := Int.floor_le x

  have hgt : (x : ℝ) < 1 + (⌊y₁⌋ : ℝ) + (⌊y_m⌋ : ℝ) := by nlinarith
  have : ((⌊x⌋ : ℤ) : ℝ) < ((1 + ⌊y₁⌋ + ⌊y_m⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast le_of_lt (by exact_mod_cast this)

theorem floor_absorb_min {x y₁ y₂ y₃ μ : ℝ} (hμx : 1 ≤ μ * x)
    (hreal : x * (1 + μ) ≤ y₁ + min y₂ y₃) :
    ⌊x⌋ ≤ 1 + ⌊y₁⌋ + min ⌊y₂⌋ ⌊y₃⌋ := by
  have h := floor_absorb (y_m := min y₂ y₃) hμx hreal
  rwa [floor_min] at h

theorem mu_mul_ge_one_of_ge {x μ : ℝ} (hμ : 0 < μ) (hx : 1 / μ ≤ x) :
    1 ≤ μ * x := by
  rw [div_le_iff₀ hμ] at hx
  linarith [hx]

end RevPebbling.FloorAbsorb
