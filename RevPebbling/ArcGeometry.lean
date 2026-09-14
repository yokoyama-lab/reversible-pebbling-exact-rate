import RevPebbling.BalanceIdentity
import RevPebbling.CriticalRootRat
import RevPebbling.MarginAnchors

namespace RevPebbling.ArcGeometry

open Real

variable {q lam : ℝ}

noncomputable def rhoLam (q lam : ℝ) : ℝ := (2 : ℝ) ^ (1 / q - lam)

noncomputable def deltaStar (q lam : ℝ) : ℝ :=
  Real.log (1 + rhoLam q lam) / Real.log 2

noncomputable def tStar (q lam : ℝ) : ℝ := deltaStar q lam - (1 / q - lam)

theorem rhoLam_pos : 0 < rhoLam q lam := Real.rpow_pos_of_pos (by norm_num) _

theorem one_add_rhoLam_pos : 0 < 1 + rhoLam q lam := by
  have := rhoLam_pos (q := q) (lam := lam)
  linarith

theorem two_rpow_delta : (2 : ℝ) ^ deltaStar q lam = 1 + rhoLam q lam :=
  RevPebbling.MarginAnchors.two_rpow_log_div_log one_add_rhoLam_pos

theorem two_rpow_neg_q_delta (q lam : ℝ) :
    (2 : ℝ) ^ (-(q * deltaStar q lam)) = (1 + rhoLam q lam) ^ (-q) := by
  have hpos : (0 : ℝ) < 1 + rhoLam q lam := one_add_rhoLam_pos
  calc (2 : ℝ) ^ (-(q * deltaStar q lam))
      = ((2 : ℝ) ^ deltaStar q lam) ^ (-q) := by
        rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
    _ = (1 + rhoLam q lam) ^ (-q) := by rw [two_rpow_delta]

theorem lam_sub_t (q lam : ℝ) : lam - tStar q lam = 1 / q - deltaStar q lam := by
  unfold tStar
  ring

theorem two_rpow_neg_delta_eq : (2 : ℝ) ^ (-(deltaStar q lam)) = (1 + rhoLam q lam)⁻¹ :=
  RevPebbling.BalanceIdentity.two_rpow_neg_balance rhoLam_pos

theorem two_rpow_neg_t_eq :
    (2 : ℝ) ^ (-(tStar q lam)) = rhoLam q lam / (1 + rhoLam q lam) := by
  have hpos : (0 : ℝ) < 1 + rhoLam q lam := one_add_rhoLam_pos
  have hsplit : -(tStar q lam) = -(deltaStar q lam) + (1 / q - lam) := by
    unfold tStar; ring
  rw [hsplit, Real.rpow_add (by norm_num : (0:ℝ) < 2), two_rpow_neg_delta_eq]
  unfold rhoLam
  field_simp

theorem two_rpow_neg_split :
    (2 : ℝ) ^ (-(deltaStar q lam)) + (2 : ℝ) ^ (-(tStar q lam)) = 1 := by
  have hpos : (0 : ℝ) < 1 + rhoLam q lam := one_add_rhoLam_pos
  rw [two_rpow_neg_delta_eq, two_rpow_neg_t_eq]
  field_simp

theorem tStar_pos : 0 < tStar q lam := by
  have hpos : (0 : ℝ) < 1 + rhoLam q lam := one_add_rhoLam_pos
  have hρ : (0 : ℝ) < rhoLam q lam := rhoLam_pos
  have hsum := two_rpow_neg_split (q := q) (lam := lam)
  have hδ : (2 : ℝ) ^ (-(deltaStar q lam)) = (1 + rhoLam q lam)⁻¹ := two_rpow_neg_delta_eq
  have hlt : (2 : ℝ) ^ (-(tStar q lam)) < 1 := by
    have hδpos : (0 : ℝ) < (2 : ℝ) ^ (-(deltaStar q lam)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    linarith
  by_contra hcon
  push_neg at hcon
  have : (1 : ℝ) ≤ (2 : ℝ) ^ (-(tStar q lam)) := by
    have h := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num)
      (show (0:ℝ) ≤ -(tStar q lam) by linarith)
    simpa using h
  linarith

theorem two_rpow_inv_q (hq : 0 < q) :
    (2 : ℝ) ^ (1 / q) = rhoLam q lam * (2 : ℝ) ^ lam := by
  unfold rhoLam
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1
  ring

theorem inv_q_le_two_delta (hq : 0 < q) (hlam : lam ≤ 2) :
    1 / q ≤ 2 * deltaStar q lam := by
  have hρ : 0 < rhoLam q lam := rhoLam_pos
  have hpos : (0 : ℝ) < 1 + rhoLam q lam := one_add_rhoLam_pos

  have h2lam : (2 : ℝ) ^ lam ≤ 4 := by
    calc (2 : ℝ) ^ lam ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam
      _ = 4 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
  have hamgm : 4 * rhoLam q lam ≤ (1 + rhoLam q lam) ^ 2 := by
    nlinarith [sq_nonneg (1 - rhoLam q lam)]
  have hle : (2 : ℝ) ^ (1 / q) ≤ (1 + rhoLam q lam) ^ 2 := by
    rw [two_rpow_inv_q hq]
    nlinarith

  have hsq : (1 + rhoLam q lam) ^ 2 = (2 : ℝ) ^ (2 * deltaStar q lam) := by
    rw [show 2 * deltaStar q lam = deltaStar q lam + deltaStar q lam by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), two_rpow_delta]
    ring
  rw [hsq] at hle
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hle

theorem deltaStar_nonneg : 0 ≤ deltaStar q lam := by
  have hρ : 0 < rhoLam q lam := rhoLam_pos
  have h1 : (1 : ℝ) ≤ 1 + rhoLam q lam := by linarith
  have hlog : 0 ≤ Real.log (1 + rhoLam q lam) := Real.log_nonneg h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold deltaStar
  positivity

theorem abs_lam_sub_t_le (hq : 0 < q) (hlam : lam ≤ 2) :
    |lam - tStar q lam| ≤ deltaStar q lam := by
  rw [lam_sub_t, abs_le]
  have hqpos : 0 < 1 / q := by positivity
  have hd := inv_q_le_two_delta hq hlam
  constructor
  · linarith
  · linarith

theorem rhoLam_lt_four (hq : 43 / 100 ≤ q) (hlam : 33 / 100 ≤ lam) :
    rhoLam q lam < 4 := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hinv : 1 / q ≤ 100 / 43 := by
    rw [div_le_div_iff₀ hqpos (by norm_num)]
    linarith
  have hexp : 1 / q - lam < 2 := by linarith
  calc rhoLam q lam < (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num

theorem delta_le_seven_thirds (hq : 43 / 100 ≤ q) (hlam : 33 / 100 ≤ lam) :
    deltaStar q lam ≤ 7 / 3 := by
  have hρ : rhoLam q lam < 4 := rhoLam_lt_four hq hlam
  have hpos : (0 : ℝ) < 1 + rhoLam q lam := one_add_rhoLam_pos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

  have h1 : Real.log (1 + rhoLam q lam) ≤ Real.log 5 :=
    Real.log_le_log hpos (by linarith)
  have h2 : 3 * Real.log 5 ≤ 7 * Real.log 2 := by
    have hnum : Real.log ((5 : ℝ) ^ (3 : ℕ)) ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hnum
    push_cast at hnum
    linarith
  unfold deltaStar
  rw [div_le_iff₀ hlog2]
  linarith

theorem delta_sq_le (hq : 43 / 100 ≤ q) (hlam : 33 / 100 ≤ lam) :
    deltaStar q lam ^ 2 ≤ 612 / 100 := by
  have h0 : 0 ≤ deltaStar q lam := deltaStar_nonneg
  have h1 : deltaStar q lam ≤ 7 / 3 := delta_le_seven_thirds hq hlam
  nlinarith

end RevPebbling.ArcGeometry
