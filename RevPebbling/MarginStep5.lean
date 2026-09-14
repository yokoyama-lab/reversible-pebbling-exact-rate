import RevPebbling.MarginAnchors

namespace RevPebbling.MarginStep5

open Real

variable {q V lam : ℝ}

theorem second_term_mono (hq : 0 < q) (hV : V ≤ lam) :
    (1 + (2 : ℝ) ^ (1 / q - V)) ^ (-q) ≤ (1 + (2 : ℝ) ^ (1 / q - lam)) ^ (-q) := by
  have hexp : (1 : ℝ) / q - lam ≤ 1 / q - V := by linarith
  have hmono : (2 : ℝ) ^ (1 / q - lam) ≤ (2 : ℝ) ^ (1 / q - V) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (1 / q - lam) := by
    have := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1 / q - lam)
    linarith
  have hle : (1 : ℝ) + (2 : ℝ) ^ (1 / q - lam) ≤ 1 + (2 : ℝ) ^ (1 / q - V) := by
    linarith
  exact Real.rpow_le_rpow_of_nonpos hpos hle (le_of_lt (neg_neg_iff_pos.mpr hq))

theorem first_term_tangent (q V lam : ℝ) :
    (2 : ℝ) ^ (q * V - 1) * (q * (lam - V) * Real.log 2)
      ≤ (2 : ℝ) ^ (q * lam - 1) - (2 : ℝ) ^ (q * V - 1) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (q * V - 1) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : (2 : ℝ) ^ (q * lam - 1)
      = (2 : ℝ) ^ (q * V - 1) * (2 : ℝ) ^ (q * (lam - V)) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  have htan : q * (lam - V) * Real.log 2 ≤ (2 : ℝ) ^ (q * (lam - V)) - 1 :=
    RevPebbling.BalanceIdentity.two_rpow_sub_one_ge (q * (lam - V))
  rw [hsplit]
  nlinarith [hpos, htan]

theorem step5_linear_lower (hq : 0 < q) (hV : V ≤ lam) :
    (2 : ℝ) ^ (q * V - 1) * (q * (lam - V) * Real.log 2)
      ≤ ((2 : ℝ) ^ (q * lam - 1) + (1 + (2 : ℝ) ^ (1 / q - lam)) ^ (-q))
        - ((2 : ℝ) ^ (q * V - 1) + (1 + (2 : ℝ) ^ (1 / q - V)) ^ (-q)) := by
  have h1 := first_term_tangent q V lam
  have h2 := second_term_mono hq hV
  linarith

theorem step5_of_F_eq_one (hq : 0 < q) (hV : V ≤ lam)
    (hone : (2 : ℝ) ^ (q * V - 1) + (1 + (2 : ℝ) ^ (1 / q - V)) ^ (-q) = 1) :
    (2 : ℝ) ^ (q * V - 1) * (q * (lam - V) * Real.log 2)
      ≤ ((2 : ℝ) ^ (q * lam - 1) + (1 + (2 : ℝ) ^ (1 / q - lam)) ^ (-q)) - 1 := by
  have h := step5_linear_lower hq hV
  rw [hone] at h
  exact h

end RevPebbling.MarginStep5
