import RevPebbling.MarginTransfer
import RevPebbling.CriticalRoot

namespace RevPebbling.MarginAnchors

open Real MeasureTheory RevPebbling.CriticalRoot

theorem two_rpow_log_div_log (hρ : 0 < ρ) :
    (2 : ℝ) ^ (Real.log ρ / Real.log 2) = ρ := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show Real.log 2 * (Real.log ρ / Real.log 2) = Real.log ρ by field_simp]
  exact Real.exp_log hρ

theorem F_at_V_eq_one {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hg : G q ρ = 1) :
    G q ((2 : ℝ) ^ (1 / q - (1 / q - Real.log ρ / Real.log 2))) = 1 := by
  have hid : (1 : ℝ) / q - (1 / q - Real.log ρ / Real.log 2)
      = Real.log ρ / Real.log 2 := by ring
  rw [hid, two_rpow_log_div_log hρ]
  exact hg

theorem eps_le_lam_sub_V {Vq κ ε : ℝ} (hV : Vq ≤ κ) :
    ε ≤ (κ + ε) - Vq := by linarith

theorem margin_ge_mul_eps {margin B Vq κ ε : ℝ} (hB : 0 ≤ B) (hV : Vq ≤ κ)
    (h : B * ((κ + ε) - Vq) ≤ margin) : B * ε ≤ margin :=
  le_trans (mul_le_mul_of_nonneg_left (eps_le_lam_sub_V hV) hB) h

theorem integral_ge_of_ge {qf : ℝ → ℝ} {q_h Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hint : IntervalIntegrable qf volume 0 Δ)
    (h : ∀ σ ∈ Set.Icc (0 : ℝ) Δ, q_h ≤ qf σ) :
    q_h * Δ ≤ ∫ σ in (0 : ℝ)..Δ, qf σ := by
  have hconst : IntervalIntegrable (fun _ : ℝ => q_h) volume 0 Δ :=
    intervalIntegrable_const
  have hmono : (∫ σ in (0 : ℝ)..Δ, (q_h : ℝ)) ≤ ∫ σ in (0 : ℝ)..Δ, qf σ :=
    intervalIntegral.integral_mono_on hΔ hconst hint h
  have hval : (∫ _σ in (0 : ℝ)..Δ, (q_h : ℝ)) = q_h * Δ := by
    rw [intervalIntegral.integral_const]
    simp [mul_comm]
  linarith [hmono, hval.symm.le, hval.le]

theorem base_automatic {qf : ℝ → ℝ} {q_h Δ S₀ : ℝ} (hq_h : 0 < q_h) (hΔ : 0 ≤ Δ)
    (hint : IntervalIntegrable qf volume 0 Δ)
    (h : ∀ σ ∈ Set.Icc (0 : ℝ) Δ, q_h ≤ qf σ)
    (hbig : (S₀ - 1) / q_h ≤ Δ) :
    S₀ - 1 ≤ ∫ σ in (0 : ℝ)..Δ, qf σ := by
  have h1 : q_h * ((S₀ - 1) / q_h) ≤ q_h * Δ :=
    mul_le_mul_of_nonneg_left hbig (le_of_lt hq_h)
  have h2 : q_h * ((S₀ - 1) / q_h) = S₀ - 1 := by field_simp
  have h3 : q_h * Δ ≤ ∫ σ in (0 : ℝ)..Δ, qf σ := integral_ge_of_ge hΔ hint h
  linarith

end RevPebbling.MarginAnchors
