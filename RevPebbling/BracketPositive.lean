import RevPebbling.CriticalRoot
import RevPebbling.MarginStep5
import RevPebbling.CriticalRootRat

namespace RevPebbling.BracketPositive

open Real RevPebbling.CriticalRoot

variable {q ρ lam : ℝ}

theorem half_lt_rpow (hq : 0 < q) (hρ : 1 ≤ ρ) (hg : G q ρ = 1) :
    1 / 2 < ρ ^ (-q) := by
  have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le zero_lt_one hρ
  have hlt : ρ < 1 + ρ := by linarith
  have hanti : (1 + ρ) ^ (-q) < ρ ^ (-q) :=
    Real.rpow_lt_rpow_of_neg hρ0 hlt (neg_neg_iff_pos.mpr hq)
  have hroot : ρ ^ (-q) + (1 + ρ) ^ (-q) = 1 := hg
  linarith

theorem rpow_succ_lt_half (hq : 0 < q) (hρ : 1 ≤ ρ) (hg : G q ρ = 1) :
    (1 + ρ) ^ (-q) < 1 / 2 := by
  have h := half_lt_rpow hq hρ hg
  have hroot : ρ ^ (-q) + (1 + ρ) ^ (-q) = 1 := hg
  linarith

theorem two_rpow_two_thirds_le : (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ 8 / 5 := by
  have hcert : ((2 : ℝ)) ^ (2 : ℕ) ≤ ((8 : ℝ) / 5) ^ (3 : ℕ) := by norm_num
  have h := RevPebbling.CriticalRootRat.rpow_div_le (x := (2 : ℝ)) (s := (8 : ℝ) / 5)
    (by norm_num) (by norm_num) (n := 3) (m := 2) (by norm_num) (by simpa using hcert)
  simpa using h

theorem two_rpow_factor_le (h : q * lam ≤ 5 / 3) :
    (2 : ℝ) ^ (q * lam - 1) ≤ 8 / 5 := by
  have hexp : q * lam - 1 ≤ (2 : ℝ) / 3 := by linarith
  calc (2 : ℝ) ^ (q * lam - 1) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    _ ≤ 8 / 5 := two_rpow_two_thirds_le

theorem bracket_pos {δ2 R : ℝ} (hq : 0 < q) (hqhi : q ≤ 16 / 5)
    (hlam0 : 0 ≤ lam) (hlam : lam ≤ 51 / 100)
    (hδ2 : δ2 ≤ 612 / 100) (hδ2' : 0 ≤ δ2)
    (hR : R ≤ 3 / 2) (hR0 : 0 ≤ R)
    (hρ : 1 ≤ ρ) (hg : G q ρ = 1) :
    (R / 20) * ((2 : ℝ) ^ (q * lam - 1) * lam ^ 2 + (1 + ρ) ^ (-q) * δ2)
      < ρ ^ (-q) := by
  have hhalf : 1 / 2 < ρ ^ (-q) := half_lt_rpow hq hρ hg
  have hother : (1 + ρ) ^ (-q) < 1 / 2 := rpow_succ_lt_half hq hρ hg
  have hother0 : (0 : ℝ) < (1 + ρ) ^ (-q) := by
    have hρ0 : (0 : ℝ) < ρ := lt_of_lt_of_le zero_lt_one hρ
    exact Real.rpow_pos_of_pos (by linarith) _

  have hql : q * lam ≤ 5 / 3 := by nlinarith
  have hfac : (2 : ℝ) ^ (q * lam - 1) ≤ 8 / 5 := two_rpow_factor_le hql
  have hfac0 : (0 : ℝ) < (2 : ℝ) ^ (q * lam - 1) := Real.rpow_pos_of_pos (by norm_num) _

  have h1 : (2 : ℝ) ^ (q * lam - 1) * lam ^ 2 ≤ 417 / 1000 := by nlinarith

  have h2 : (1 + ρ) ^ (-q) * δ2 ≤ 306 / 100 := by nlinarith

  have hsum : (R / 20) * ((2 : ℝ) ^ (q * lam - 1) * lam ^ 2 + (1 + ρ) ^ (-q) * δ2)
      ≤ (3 / 2 / 20) * (417 / 1000 + 306 / 100) := by
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (q * lam - 1) * lam ^ 2 + (1 + ρ) ^ (-q) * δ2 := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (q * lam - 1) * lam ^ 2 := by positivity
      nlinarith
    nlinarith
  have hnum : (3 / 2 / 20 : ℝ) * (417 / 1000 + 306 / 100) < 1 / 2 := by norm_num
  linarith

theorem lam_le_of_kappa_le_half {κ ε lam : ℝ}
    (hκ : κ ≤ 1 / 2) (hε : ε ≤ 1 / 100) (hlam : lam = κ + ε) :
    lam ≤ 51 / 100 := by
  rw [hlam]; linarith

theorem bracket_pos_of_kappa {δ2 R κ ε : ℝ} (hq : 0 < q) (hqhi : q ≤ 16 / 5)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 100)
    (hlam : lam = κ + ε)
    (hδ2 : δ2 ≤ 612 / 100) (hδ2' : 0 ≤ δ2)
    (hR : R ≤ 3 / 2) (hR0 : 0 ≤ R)
    (hρ : 1 ≤ ρ) (hg : G q ρ = 1) :
    (R / 20) * ((2 : ℝ) ^ (q * lam - 1) * lam ^ 2 + (1 + ρ) ^ (-q) * δ2)
      < ρ ^ (-q) :=
  bracket_pos hq hqhi (by rw [hlam]; linarith)
    (lam_le_of_kappa_le_half hκ hε hlam) hδ2 hδ2' hR hR0 hρ hg

end RevPebbling.BracketPositive
