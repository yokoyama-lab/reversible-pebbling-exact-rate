import RevPebbling.MarginAnchors
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace RevPebbling.ArcLength

open MeasureTheory

theorem time_le_of_slope_ge {m q_h q_hi T : ℝ} (hm : 0 < m)
    (hclimb : m * T ≤ q_hi - q_h) : T ≤ (q_hi - q_h) / m := by
  rw [le_div_iff₀ hm]
  linarith [hclimb]

theorem arc_time_bound {q_h q_hi ε T : ℝ} (hq_h : 0 < q_h) (hε : 0 < ε)
    (hclimb : (q_h / 10 * ε) * T ≤ q_hi - q_h) :
    T ≤ 10 * (q_hi - q_h) / (q_h * ε) := by
  have hm : (0 : ℝ) < q_h / 10 * ε := by positivity
  have h := time_le_of_slope_ge hm hclimb
  have hid : (q_hi - q_h) / (q_h / 10 * ε) = 10 * (q_hi - q_h) / (q_h * ε) := by
    field_simp
  rwa [hid] at h

theorem climb_of_rate {qq qrate : ℝ → ℝ} {m T q_h q_hi : ℝ} (hT : 0 ≤ T)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt qq (qrate x) x)
    (hint : IntervalIntegrable qrate volume 0 T)
    (hrate : ∀ σ ∈ Set.Icc (0 : ℝ) T, m ≤ qrate σ)
    (hstart : q_h ≤ qq 0) (hend : qq T ≤ q_hi) :
    m * T ≤ q_hi - q_h := by
  have h1 : m * T ≤ ∫ σ in (0 : ℝ)..T, qrate σ :=
    RevPebbling.MarginAnchors.integral_ge_of_ge hT hint hrate
  have h2 : (∫ σ in (0 : ℝ)..T, qrate σ) = qq T - qq 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

theorem arc_time_bound_of_rate {qq qrate : ℝ → ℝ} {q_h q_hi ε T : ℝ}
    (hq_h : 0 < q_h) (hε : 0 < ε) (hT : 0 ≤ T)
    (hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt qq (qrate x) x)
    (hint : IntervalIntegrable qrate volume 0 T)
    (hrate : ∀ σ ∈ Set.Icc (0 : ℝ) T, q_h / 10 * ε ≤ qrate σ)
    (hstart : q_h ≤ qq 0) (hend : qq T ≤ q_hi) :
    T ≤ 10 * (q_hi - q_h) / (q_h * ε) :=
  arc_time_bound hq_h hε (climb_of_rate hT hderiv hint hrate hstart hend)

theorem integral_le_of_le {qf : ℝ → ℝ} {q_hi ζ : ℝ} (hζ : 0 ≤ ζ)
    (hint : IntervalIntegrable qf volume 0 ζ)
    (h : ∀ σ ∈ Set.Icc (0 : ℝ) ζ, qf σ ≤ q_hi) :
    (∫ σ in (0 : ℝ)..ζ, qf σ) ≤ q_hi * ζ := by
  have hconst : IntervalIntegrable (fun _ : ℝ => q_hi) volume 0 ζ :=
    intervalIntegrable_const
  have hmono : (∫ σ in (0 : ℝ)..ζ, qf σ) ≤ ∫ _σ in (0 : ℝ)..ζ, (q_hi : ℝ) :=
    intervalIntegral.integral_mono_on hζ hint hconst h
  have hval : (∫ _σ in (0 : ℝ)..ζ, (q_hi : ℝ)) = q_hi * ζ := by
    rw [intervalIntegral.integral_const]
    simp [mul_comm]
  linarith [hmono, hval.le, hval.symm.le]

theorem S0_explicit {q_h q_hi ε μ I ζ : ℝ}
    (hq_h : 0 < q_h) (hq : q_h ≤ q_hi) (hε : 0 < ε)
    (hζ : ζ ≤ 10 * (q_hi - q_h) / (q_h * ε)) (hζ0 : 0 ≤ ζ)
    (hI : I ≤ q_hi * ζ) (hq_hi : 0 ≤ q_hi) :
    1 + I + Real.log (1 / μ) / Real.log 2
      ≤ 1 + q_hi * (10 * (q_hi - q_h) / (q_h * ε)) + Real.log (1 / μ) / Real.log 2 := by
  have h : I ≤ q_hi * (10 * (q_hi - q_h) / (q_h * ε)) :=
    le_trans hI (mul_le_mul_of_nonneg_left hζ hq_hi)
  linarith

end RevPebbling.ArcLength
