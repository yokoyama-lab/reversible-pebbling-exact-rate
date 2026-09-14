import RevPebbling.Shape
import RevPebbling.RampProfile
import RevPebbling.BandFromC3
import RevPebbling.ArcGeometry
import Mathlib.Analysis.Complex.ExponentialBounds

namespace RevPebbling.Regions

open RevPebbling.Shape RevPebbling.RampProfile RevPebbling.ArcGeometry

variable {q_h q_hi H m X₀ lam : ℝ}

noncomputable def Xf (X₀ lam : ℝ) (S : ℕ) : ℝ := X₀ + lam * S

theorem Xf_succ (X₀ lam : ℝ) (S : ℕ) : Xf X₀ lam (S + 1) = Xf X₀ lam S + lam := by
  unfold Xf
  push_cast
  ring

noncomputable def PsiR (q_h q_hi H m X₀ lam : ℝ) : ℕ → ℕ → ℕ :=
  Psi (Iof q_h q_hi H m) (Xf X₀ lam)

theorem cap_step_ramp {S u w v : ℕ}
    (hv : Xf X₀ lam (S + 1) - Real.log v / Real.log 2 ≤ 0)
    (hvp : Xf X₀ lam S - Real.log v / Real.log 2 ≤ 0)
    (hu : Xf X₀ lam S - Real.log u / Real.log 2 ≤ 0)
    (hw : Xf X₀ lam (S + 1) - Real.log w / Real.log 2 ≤ 0) :
    PsiR q_h q_hi H m X₀ lam (S + 1) v
      ≤ 1 + PsiR q_h q_hi H m X₀ lam S v
        + min (PsiR q_h q_hi H m X₀ lam S u) (PsiR q_h q_hi H m X₀ lam (S + 1) w) :=
  cap_step_Psi (Iof_nonpos hv) (Iof_nonpos hvp) (Iof_nonpos hu) (Iof_nonpos hw)

theorem cap_step_head_ramp {S u w v : ℕ}
    (hS : 1 ≤ S) (hq : 0 < q_h) (hle : q_h ≤ q_hi) (hqH : 1 ≤ q_h * H)
    (hv : Xf X₀ lam (S + 1) - Real.log v / Real.log 2 ≤ 0)
    (hvp : Xf X₀ lam S - Real.log v / Real.log 2 ≤ 0)
    (hu : Xf X₀ lam S - Real.log u / Real.log 2 ≤ 0)
    (hw : Xf X₀ lam (S + 1) - Real.log w / Real.log 2 ≤ 1 / q_h) :
    PsiR q_h q_hi H m X₀ lam (S + 1) v
      ≤ 1 + PsiR q_h q_hi H m X₀ lam S v
        + min (PsiR q_h q_hi H m X₀ lam S u) (PsiR q_h q_hi H m X₀ lam (S + 1) w) := by
  have hIw : Iof q_h q_hi H m (Xf X₀ lam (S + 1) - Real.log w / Real.log 2) ≤ 1 := by
    set ζw := Xf X₀ lam (S + 1) - Real.log w / Real.log 2 with hζw
    have hqζw : q_h * ζw ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hw (le_of_lt hq)
      rwa [mul_one_div, div_self (ne_of_gt hq)] at h
    rcases le_total ζw 0 with h0 | h0
    · rw [Iof_nonpos h0]; norm_num
    · have hζwH : ζw ≤ H := by
        have h2 : q_h * ζw ≤ q_h * H := le_trans hqζw hqH
        exact le_of_mul_le_mul_left h2 hq
      rw [Iof_head hle h0 hζwH]
      exact hqζw
  exact cap_step_half_Psi hS (Iof_nonpos hv) (Iof_nonpos hvp) (Iof_nonpos hu) hIw

theorem band_step_ramp {S u w v : ℕ} {μ : ℝ}
    (hS : 2 ≤ S) (hq : 0 < q_h) (hle : q_h ≤ q_hi) (hqH : 1 ≤ q_h * H)
    (hζpos : 0 < Xf X₀ lam (S + 1) - Real.log v / Real.log 2)
    (hζlam : Xf X₀ lam (S + 1) - Real.log v / Real.log 2 ≤ lam)
    (hlamH : lam ≤ H)
    (hu : Xf X₀ lam S ≤ Real.log u / Real.log 2)
    (hw : Xf X₀ lam (S + 1) - Real.log w / Real.log 2 ≤ 1 / q_h)
    (hμ : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ)))
        ≤ (2 : ℝ) ^ (q_h * (Xf X₀ lam (S + 1) - Real.log v / Real.log 2)))
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
        * (2 : ℝ) ^ (-(q_h * (Xf X₀ lam (S + 1) - Real.log v / Real.log 2))))) :
    PsiR q_h q_hi H m X₀ lam (S + 1) v
      ≤ 1 + PsiR q_h q_hi H m X₀ lam S v
        + min (PsiR q_h q_hi H m X₀ lam S u) (PsiR q_h q_hi H m X₀ lam (S + 1) w) := by
  have hHpos : 0 < H := by nlinarith

  have hIv : Iof q_h q_hi H m (Xf X₀ lam (S + 1) - Real.log v / Real.log 2)
      = q_h * (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) :=
    Iof_head hle (le_of_lt hζpos) (le_trans hζlam hlamH)

  have hIvp : Iof q_h q_hi H m (Xf X₀ lam S - Real.log v / Real.log 2) = 0 := by
    refine Iof_nonpos ?_
    have hx := Xf_succ X₀ lam S
    have : Xf X₀ lam S = Xf X₀ lam (S + 1) - lam := by rw [hx]; ring
    rw [this]; linarith

  have hIu : Iof q_h q_hi H m (Xf X₀ lam S - Real.log u / Real.log 2) = 0 :=
    Iof_nonpos (by linarith)

  have hIw : Iof q_h q_hi H m (Xf X₀ lam (S + 1) - Real.log w / Real.log 2) ≤ 1 := by
    set ζw := Xf X₀ lam (S + 1) - Real.log w / Real.log 2 with hζw
    have hqζw : q_h * ζw ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hw (le_of_lt hq)
      rwa [mul_one_div, div_self (ne_of_gt hq)] at h
    rcases le_total ζw 0 with h0 | h0
    · rw [Iof_nonpos h0]; norm_num
    · have hζwH : ζw ≤ H := by
        have h2 : q_h * ζw ≤ q_h * H := le_trans hqζw hqH
        exact le_of_mul_le_mul_left h2 hq
      rw [Iof_head hle h0 hζwH]
      exact hqζw
  exact band_step_Psi hS hIv hIvp hIu hIw hμ hμx

theorem band_upper_margin {ζ pc pd η : ℝ}
    (hq : 0 < q_h) (hζ0 : 0 ≤ ζ) (hη : 0 ≤ η)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam))
    (hpc : pc ≤ (ζ - lam + tStar q_h lam) + η)
    (hpd : pd ≤ ζ + deltaStar q_h lam) :
    q_h * Real.log 2 / 2 * ζ - q_h * η * Real.log 2
      ≤ idealMargin (q_h * ζ) 0 (q_h * pc) (q_h * pd) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set δc := deltaStar q_h lam with hδc

  have hbal : q_h * (lam - tStar q_h lam) = 1 - q_h * δc := by
    rw [lam_sub_t, hδc]; field_simp
  have hideal : (2 : ℝ) ^ (-(q_h * δc)) = (1 + rhoLam q_h lam) ^ (-q_h) := by
    rw [hδc]; exact two_rpow_neg_q_delta q_h lam
  have hidealpos : (0 : ℝ) < (2 : ℝ) ^ (-(q_h * δc)) := Real.rpow_pos_of_pos (by norm_num) _
  have hidealle : (1 + rhoLam q_h lam) ^ (-q_h) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ 1 + rhoLam q_h lam := by
      have := rhoLam_pos (q := q_h) (lam := lam); linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

  have hc : (2 : ℝ) ^ (-(q_h * δc)) - (2 : ℝ) ^ (-(q_h * δc)) * (q_h * η * Real.log 2)
      ≤ (2 : ℝ) ^ (q_h * ζ - (q_h * pc + 1)) := by
    have hexp : -(q_h * δc) - q_h * η ≤ q_h * ζ - (q_h * pc + 1) := by
      have hmul : q_h * pc ≤ q_h * ((ζ - lam + tStar q_h lam) + η) :=
        mul_le_mul_of_nonneg_left hpc (le_of_lt hq)
      nlinarith [hbal]
    have hmono : (2 : ℝ) ^ (-(q_h * δc) - q_h * η)
        ≤ (2 : ℝ) ^ (q_h * ζ - (q_h * pc + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hsplit : (2 : ℝ) ^ (-(q_h * δc) - q_h * η)
        = (2 : ℝ) ^ (-(q_h * δc)) * (2 : ℝ) ^ (-(q_h * η)) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), sub_eq_add_neg]
    have htan : 1 - q_h * η * Real.log 2 ≤ (2 : ℝ) ^ (-(q_h * η)) :=
      RevPebbling.MarginTransfer.one_sub_le_two_rpow_neg (q_h * η)
    have hstep : (2 : ℝ) ^ (-(q_h * δc)) * (1 - q_h * η * Real.log 2)
        ≤ (2 : ℝ) ^ (-(q_h * δc)) * (2 : ℝ) ^ (-(q_h * η)) :=
      mul_le_mul_of_nonneg_left htan (le_of_lt hidealpos)
    rw [hsplit] at hmono
    nlinarith [hmono, hstep]

  have hd : (2 : ℝ) ^ (-(q_h * δc)) ≤ (2 : ℝ) ^ (q_h * ζ - q_h * pd) := by
    have hexp : -(q_h * δc) ≤ q_h * ζ - q_h * pd := by
      have hmul : q_h * pd ≤ q_h * (ζ + δc) := mul_le_mul_of_nonneg_left hpd (le_of_lt hq)
      nlinarith
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

  have hmin : (2 : ℝ) ^ (-(q_h * δc)) - (2 : ℝ) ^ (-(q_h * δc)) * (q_h * η * Real.log 2)
      ≤ min ((2 : ℝ) ^ (q_h * ζ - (q_h * pc + 1))) ((2 : ℝ) ^ (q_h * ζ - q_h * pd)) := by
    refine le_min hc ?_
    have hslack : (0 : ℝ) ≤ (2 : ℝ) ^ (-(q_h * δc)) * (q_h * η * Real.log 2) := by
      have : (0 : ℝ) ≤ q_h * η * Real.log 2 := by positivity
      positivity
    linarith [hd, hslack]

  have hband := RevPebbling.BandFromC3.band_linear_lower (q_h := q_h) (lam := lam)
    (ζ := ζ) hq hζ0 hC3
  have hfirst : (2 : ℝ) ^ (q_h * ζ - (0 + 1)) = (2 : ℝ) ^ (q_h * ζ - 1) := by norm_num
  have herr : (2 : ℝ) ^ (-(q_h * δc)) * (q_h * η * Real.log 2) ≤ q_h * η * Real.log 2 := by
    have hnn : (0 : ℝ) ≤ q_h * η * Real.log 2 := by positivity
    rw [hideal]
    nlinarith [hidealle, hnn]

  have hband' : q_h * Real.log 2 / 2 * ζ
      ≤ (2 : ℝ) ^ (q_h * ζ - 1) + (1 + rhoLam q_h lam) ^ (-q_h) - 1 := hband
  rw [← hideal] at hband'
  unfold idealMargin
  rw [hfirst]
  linarith [hmin, hband', herr]

theorem band_upper_step_ramp {S u w v : ℕ} {μ M η : ℝ}
    (hS : 2 ≤ S) (hq : 0 < q_h) (hle : q_h ≤ q_hi) (hη : 0 ≤ η)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam))
    (hζpos : 0 < Xf X₀ lam (S + 1) - Real.log v / Real.log 2)
    (hζlam : Xf X₀ lam (S + 1) - Real.log v / Real.log 2 ≤ lam)
    (hlamH : lam ≤ H)
    (hpc0 : 0 ≤ Xf X₀ lam S - Real.log u / Real.log 2)
    (hpcH : Xf X₀ lam S - Real.log u / Real.log 2 ≤ H)
    (hpd0 : 0 ≤ Xf X₀ lam (S + 1) - Real.log w / Real.log 2)
    (hpdH : Xf X₀ lam (S + 1) - Real.log w / Real.log 2 ≤ H)
    (hpc : Xf X₀ lam S - Real.log u / Real.log 2
        ≤ ((Xf X₀ lam (S + 1) - Real.log v / Real.log 2) - lam + tStar q_h lam) + η)
    (hpd : Xf X₀ lam (S + 1) - Real.log w / Real.log 2
        ≤ (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) + deltaStar q_h lam)
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
        * (2 : ℝ) ^ (-(Iof q_h q_hi H m
            (Xf X₀ lam (S + 1) - Real.log v / Real.log 2)))))
    (hdef : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ)))
        ≤ 1 + (q_h * Real.log 2 / 2
            * (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) - q_h * η * Real.log 2)) :
    PsiR q_h q_hi H m X₀ lam (S + 1) v
      ≤ 1 + PsiR q_h q_hi H m X₀ lam S v
        + min (PsiR q_h q_hi H m X₀ lam S u) (PsiR q_h q_hi H m X₀ lam (S + 1) w) := by
  set ζ := Xf X₀ lam (S + 1) - Real.log v / Real.log 2 with hζ
  set pc := Xf X₀ lam S - Real.log u / Real.log 2 with hpcdef
  set pd := Xf X₀ lam (S + 1) - Real.log w / Real.log 2 with hpddef
  have hIv : Iof q_h q_hi H m ζ = q_h * ζ :=
    Iof_head hle (le_of_lt hζpos) (le_trans hζlam hlamH)
  have hIvp : Iof q_h q_hi H m (Xf X₀ lam S - Real.log v / Real.log 2) = 0 := by
    refine Iof_nonpos ?_
    have hx : Xf X₀ lam S = Xf X₀ lam (S + 1) - lam := by rw [Xf_succ]; ring
    rw [hx]; linarith
  have hIu : Iof q_h q_hi H m pc = q_h * pc := Iof_head hle hpc0 hpcH
  have hIw : Iof q_h q_hi H m pd = q_h * pd := Iof_head hle hpd0 hpdH
  have hM := band_upper_margin (q_h := q_h) (lam := lam) (ζ := ζ) (pc := pc) (pd := pd)
    (η := η) hq (le_of_lt hζpos) hη hC3 hpc hpd
  refine step_of_margin_lower hS ?_ hdef ?_
  · rw [hIv] at hμx ⊢; exact hμx
  · rw [hIv, hIvp, hIu, hIw]; exact hM

theorem delta_le_inv_q (hq : 0 < q_h)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam)) :
    deltaStar q_h lam ≤ 1 / q_h := by
  have hhalf : 1 / 2 ≤ (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ (-q_h) :=
    RevPebbling.BandFromC3.second_branch_ge_half hq hC3
  have hideal : (2 : ℝ) ^ (-(q_h * deltaStar q_h lam))
      = (1 + rhoLam q_h lam) ^ (-q_h) := two_rpow_neg_q_delta q_h lam
  have hhalf' : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(q_h * deltaStar q_h lam)) := by
    rw [hideal]
    have hone : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    rw [hone]; exact hhalf
  have hexp : (-(1 : ℝ)) ≤ -(q_h * deltaStar q_h lam) :=
    (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).mp hhalf'
  have : q_h * deltaStar q_h lam ≤ 1 := by linarith
  rw [le_div_iff₀ hq]
  linarith

theorem tStar_le_lam (hq : 0 < q_h)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam)) :
    tStar q_h lam ≤ lam := by
  have h := delta_le_inv_q hq hC3
  unfold tStar
  linarith

theorem band_upper_margin' {ζ c d η : ℝ}
    (hq : 0 < q_h) (hζ0 : 0 ≤ ζ) (hη : 0 ≤ η)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam))
    (hc : c ≤ q_h * (ζ + η)) (hd : d ≤ q_h * (ζ + deltaStar q_h lam)) :
    q_h * Real.log 2 / 2 * ζ - q_h * η * Real.log 2
      ≤ idealMargin (q_h * ζ) 0 c d := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set δc := deltaStar q_h lam with hδc

  have hideal : (2 : ℝ) ^ (-(q_h * δc)) = (1 + rhoLam q_h lam) ^ (-q_h) := by
    rw [hδc]; exact two_rpow_neg_q_delta q_h lam
  have hhalf : 1 / 2 ≤ (1 + (2 : ℝ) ^ (1 / q_h - lam)) ^ (-q_h) :=
    RevPebbling.BandFromC3.second_branch_ge_half hq hC3
  have hhalf' : 1 / 2 ≤ (2 : ℝ) ^ (-(q_h * δc)) := by rw [hideal]; exact hhalf
  have hdbr : 1 / 2 ≤ (2 : ℝ) ^ (q_h * ζ - d) := by
    have hexp : -(q_h * δc) ≤ q_h * ζ - d := by nlinarith
    exact le_trans hhalf' (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

  have hcbr : (1 : ℝ) / 2 - (1 / 2) * (q_h * η * Real.log 2)
      ≤ (2 : ℝ) ^ (q_h * ζ - (c + 1)) := by
    have hexp : -(1 : ℝ) - q_h * η ≤ q_h * ζ - (c + 1) := by nlinarith
    have hmono : (2 : ℝ) ^ (-(1 : ℝ) - q_h * η) ≤ (2 : ℝ) ^ (q_h * ζ - (c + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hsplit : (2 : ℝ) ^ (-(1 : ℝ) - q_h * η)
        = (2 : ℝ) ^ (-(1 : ℝ)) * (2 : ℝ) ^ (-(q_h * η)) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), sub_eq_add_neg]
    have hone : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have htan : 1 - q_h * η * Real.log 2 ≤ (2 : ℝ) ^ (-(q_h * η)) :=
      RevPebbling.MarginTransfer.one_sub_le_two_rpow_neg (q_h * η)
    rw [hsplit, hone] at hmono
    nlinarith [hmono, htan]
  have hmin : (1 : ℝ) / 2 - (1 / 2) * (q_h * η * Real.log 2)
      ≤ min ((2 : ℝ) ^ (q_h * ζ - (c + 1))) ((2 : ℝ) ^ (q_h * ζ - d)) := by
    refine le_min hcbr ?_
    have hnn : (0 : ℝ) ≤ (1 / 2) * (q_h * η * Real.log 2) := by positivity
    linarith

  have hfirst : (2 : ℝ) ^ (q_h * ζ - (0 + 1)) = (2 : ℝ) ^ (q_h * ζ) / 2 := by
    rw [show q_h * ζ - (0 + 1) = q_h * ζ - 1 by ring,
      Real.rpow_sub (by norm_num), Real.rpow_one]
  have htan2 : q_h * ζ * Real.log 2 ≤ (2 : ℝ) ^ (q_h * ζ) - 1 :=
    RevPebbling.BalanceIdentity.two_rpow_sub_one_ge (q_h * ζ)
  have hnn : (0 : ℝ) ≤ q_h * η * Real.log 2 := by positivity
  unfold idealMargin
  rw [hfirst]
  linarith [hmin, htan2, hnn]

theorem band_upper_step_ramp' {S u w v : ℕ} {μ η : ℝ}
    (hS : 2 ≤ S) (hq : 0 < q_h) (hle : q_h ≤ q_hi) (hη : 0 ≤ η)
    (hC3 : (2 : ℝ) ^ (-(1 / q_h)) ≤ 1 - (2 : ℝ) ^ (-lam))
    (hζpos : 0 < Xf X₀ lam (S + 1) - Real.log v / Real.log 2)
    (hζlam : Xf X₀ lam (S + 1) - Real.log v / Real.log 2 ≤ lam)
    (hlamH : lam ≤ H)
    (hpcH : Xf X₀ lam S - Real.log u / Real.log 2 ≤ H)
    (hpdH : Xf X₀ lam (S + 1) - Real.log w / Real.log 2 ≤ H)
    (hpd0 : 0 ≤ Xf X₀ lam (S + 1) - Real.log w / Real.log 2)
    (hpc : Xf X₀ lam S - Real.log u / Real.log 2
        ≤ (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) + η)
    (hpd : Xf X₀ lam (S + 1) - Real.log w / Real.log 2
        ≤ (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) + deltaStar q_h lam)
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
        * (2 : ℝ) ^ (-(Iof q_h q_hi H m
            (Xf X₀ lam (S + 1) - Real.log v / Real.log 2)))))
    (hdef : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ)))
        ≤ 1 + (q_h * Real.log 2 / 2
            * (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) - q_h * η * Real.log 2)) :
    PsiR q_h q_hi H m X₀ lam (S + 1) v
      ≤ 1 + PsiR q_h q_hi H m X₀ lam S v
        + min (PsiR q_h q_hi H m X₀ lam S u) (PsiR q_h q_hi H m X₀ lam (S + 1) w) := by
  set ζ := Xf X₀ lam (S + 1) - Real.log v / Real.log 2 with hζ
  set pc := Xf X₀ lam S - Real.log u / Real.log 2 with hpcdef
  set pd := Xf X₀ lam (S + 1) - Real.log w / Real.log 2 with hpddef
  have hIv : Iof q_h q_hi H m ζ = q_h * ζ :=
    Iof_head hle (le_of_lt hζpos) (le_trans hζlam hlamH)
  have hIvp : Iof q_h q_hi H m (Xf X₀ lam S - Real.log v / Real.log 2) = 0 := by
    refine Iof_nonpos ?_
    have hx : Xf X₀ lam S = Xf X₀ lam (S + 1) - lam := by rw [Xf_succ]; ring
    rw [hx]; linarith

  have hIu : Iof q_h q_hi H m pc ≤ q_h * (ζ + η) := by
    rcases le_total pc 0 with h0 | h0
    · rw [Iof_nonpos h0]
      have : (0 : ℝ) ≤ ζ + η := by linarith
      positivity
    · rw [Iof_head hle h0 hpcH]
      exact mul_le_mul_of_nonneg_left hpc (le_of_lt hq)
  have hIw : Iof q_h q_hi H m pd ≤ q_h * (ζ + deltaStar q_h lam) := by
    rw [Iof_head hle hpd0 hpdH]
    exact mul_le_mul_of_nonneg_left hpd (le_of_lt hq)
  have hM := band_upper_margin' (q_h := q_h) (lam := lam) (ζ := ζ)
    (c := Iof q_h q_hi H m pc) (d := Iof q_h q_hi H m pd) (η := η)
    hq (le_of_lt hζpos) hη hC3 hIu hIw
  refine step_of_margin_lower hS ?_ hdef ?_
  · rw [hIv] at hμx ⊢; exact hμx
  · rw [hIv, hIvp]; exact hM

theorem cap_ge (hS : 7 ≤ S) : 63 ≤ cap S := by
  unfold cap
  have : (2 : ℕ) ^ 6 ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem log_cap_ratio_le {S : ℕ} (hS : 7 ≤ S) :
    Real.log ((cap (S + 1) : ℝ) / (cap S : ℝ)) / Real.log 2 ≤ 1012 / 1000 := by
  have h63 : (63 : ℝ) ≤ (cap S : ℝ) := by exact_mod_cast cap_ge hS
  have hcS : (0 : ℝ) < (cap S : ℝ) := by linarith
  have hsucc : (cap (S + 1) : ℝ) = 2 * (cap S : ℝ) + 1 := by
    have := cap_succ S (by omega)
    exact_mod_cast this
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : (69 / 100 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h
    linarith

  have hfac : (cap (S + 1) : ℝ) / (cap S : ℝ) = 2 * (1 + 1 / (2 * (cap S : ℝ))) := by
    rw [hsucc]; field_simp
  have hy : (0 : ℝ) < 1 + 1 / (2 * (cap S : ℝ)) := by positivity
  have hsplit : Real.log ((cap (S + 1) : ℝ) / (cap S : ℝ))
      = Real.log 2 + Real.log (1 + 1 / (2 * (cap S : ℝ))) := by
    rw [hfac, Real.log_mul (by norm_num) (ne_of_gt hy)]

  have hly : Real.log (1 + 1 / (2 * (cap S : ℝ))) ≤ 1 / (2 * (cap S : ℝ)) := by
    have := Real.log_le_sub_one_of_pos hy
    linarith
  have hsmall : 1 / (2 * (cap S : ℝ)) ≤ 1 / 126 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [div_le_iff₀ hlog2, hsplit]
  linarith [hlog2, hlog2', hly, hsmall]

theorem tail_step_ramp {S u w v : ℕ}
    (hm : 0 < m) (hle : q_h ≤ q_hi) (hlam : 0 ≤ lam) (hS : 7 ≤ S)
    (h0 : 0 ≤ Xf X₀ lam S - Real.log v / Real.log 2)
    (hsat : H + (q_hi - q_h) / m ≤ Xf X₀ lam S - Real.log v / Real.log 2)
    (hql : 1012 / 1000 ≤ q_hi * lam) :
    PsiR q_h q_hi H m X₀ lam (S + 1) v
      ≤ 1 + PsiR q_h q_hi H m X₀ lam S v
        + min (PsiR q_h q_hi H m X₀ lam S u) (PsiR q_h q_hi H m X₀ lam (S + 1) w) := by
  have hcS : (0 : ℝ) < (cap S : ℝ) := by
    have : (63 : ℕ) ≤ cap S := cap_ge hS
    have : (63 : ℝ) ≤ (cap S : ℝ) := by exact_mod_cast this
    linarith
  have hcS1 : (0 : ℝ) < (cap (S + 1) : ℝ) := by
    have hsucc : (cap (S + 1) : ℝ) = 2 * (cap S : ℝ) + 1 := by
      have := cap_succ S (by omega); exact_mod_cast this
    rw [hsucc]; linarith

  have hshift : Xf X₀ lam S - Real.log v / Real.log 2
      = (Xf X₀ lam (S + 1) - Real.log v / Real.log 2) - lam := by
    rw [Xf_succ]; ring
  have htel : Iof q_h q_hi H m (Xf X₀ lam (S + 1) - Real.log v / Real.log 2)
      - Iof q_h q_hi H m (Xf X₀ lam S - Real.log v / Real.log 2) = q_hi * lam := by
    rw [hshift]
    exact Iof_telescope hm hle hlam (by rw [← hshift]; exact h0)
      (by rw [← hshift]; exact hsat)
  refine self_closing_step_of_transfer hcS hcS1 ?_
  rw [htel]
  exact le_trans (log_cap_ratio_le hS) hql

end RevPebbling.Regions
