import RevPebbling.CriticalRoot

namespace RevPebbling.KappaLtHalf

open RevPebbling.CriticalRoot Real

variable {q ρ : ℝ}

theorem root_gt_one (_hq : 0 < q) (hρ : 1 ≤ ρ) (hg : G q ρ = 1) : 1 < ρ := by
  rcases lt_or_eq_of_le hρ with h | h
  · exact h
  · exfalso
    have h1 : G q 1 = 1 + (2 : ℝ) ^ (-q) := by
      unfold G; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-q) := Real.rpow_pos_of_pos (by norm_num) _
    rw [← h, h1] at hg
    linarith

theorem one_add_two_rpow_lt (hq : 0 < q) (hρ : 1 ≤ ρ) (hg : G q ρ = 1) :
    1 + (2 : ℝ) ^ (-q) < ρ ^ q := by
  have h1 : (1 : ℝ) < ρ := root_gt_one hq hρ hg
  have hρ0 : (0 : ℝ) < ρ := lt_trans zero_lt_one h1
  have hqpos : (0 : ℝ) < ρ ^ q := Real.rpow_pos_of_pos hρ0 q

  have hlt : (1 : ℝ) + ρ < 2 * ρ := by linarith
  have h2ρ : (0 : ℝ) < 1 + ρ := by linarith
  have hanti : (2 * ρ) ^ (-q) < (1 + ρ) ^ (-q) :=
    Real.rpow_lt_rpow_of_neg h2ρ hlt (neg_neg_iff_pos.mpr hq)

  have hsplit : (2 * ρ) ^ (-q) = (2 : ℝ) ^ (-q) * ρ ^ (-q) :=
    Real.mul_rpow (by norm_num) (le_of_lt hρ0)
  have hinv : ρ ^ (-q) = (ρ ^ q)⁻¹ := Real.rpow_neg (le_of_lt hρ0) q

  have hroot : ρ ^ (-q) + (1 + ρ) ^ (-q) = 1 := hg
  rw [hsplit, hinv] at hanti
  rw [hinv] at hroot

  have hkey : (ρ ^ q)⁻¹ * (1 + (2 : ℝ) ^ (-q)) < 1 := by nlinarith [hanti, hroot]
  rw [inv_mul_eq_div, div_lt_one hqpos] at hkey
  exact hkey

theorem two_rpow_le_one_add (q : ℝ) :
    (2 : ℝ) ^ (1 - q / 2) ≤ 1 + (2 : ℝ) ^ (-q) := by
  set s : ℝ := (2 : ℝ) ^ (-q / 2) with hs
  have hsq : s ^ 2 = (2 : ℝ) ^ (-q) := by
    rw [hs, ← Real.rpow_natCast ((2 : ℝ) ^ (-q / 2)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsplit : (2 : ℝ) ^ (1 - q / 2) = 2 * s := by
    have h : (1 : ℝ) - q / 2 = 1 + (-q / 2) := by ring
    rw [h, Real.rpow_add (by norm_num), Real.rpow_one, hs]
  nlinarith [sq_nonneg (1 - s), hsq]

theorem V_lt_half (hq : 0 < q) (hρ : 1 ≤ ρ) (hg : G q ρ = 1) :
    1 / q - Real.log ρ / Real.log 2 < 1 / 2 := by
  have h1 : (1 : ℝ) < ρ := root_gt_one hq hρ hg
  have hρ0 : (0 : ℝ) < ρ := lt_trans zero_lt_one h1

  have hchain : (2 : ℝ) ^ (1 - q / 2) < ρ ^ q :=
    lt_of_le_of_lt (two_rpow_le_one_add q) (one_add_two_rpow_lt hq hρ hg)

  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (1 - q / 2) * Real.log 2 < q * Real.log ρ := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) hchain
    rwa [Real.log_rpow (by norm_num), Real.log_rpow hρ0] at this

  have hlogb : 1 / q - 1 / 2 < Real.log ρ / Real.log 2 := by
    rw [lt_div_iff₀ hlog2]

    have key : (1 / q - 1 / 2) * Real.log 2 = ((1 - q / 2) * Real.log 2) / q := by
      field_simp <;> ring
    rw [key, div_lt_iff₀ hq]
    linarith [hL]
  linarith
