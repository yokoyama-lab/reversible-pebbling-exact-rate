import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.Field

namespace RevPebbling.Readout

open Real Filter Topology

theorem bound_split (K lam S : ℝ) (hS : S ≠ 1) :
    (Real.log K + lam * S * Real.log 2) / (S - 1)
      = lam * Real.log 2 + (Real.log K + lam * Real.log 2) / (S - 1) := by
  have h : S - 1 ≠ 0 := sub_ne_zero.mpr hS
  field_simp
  ring

theorem log_root_le {M K lam S : ℝ} (hM : 0 < M) (hK : 0 < K) (hS : 1 < S)
    (hbound : M ≤ K * (2 : ℝ) ^ (lam * S)) :
    Real.log M / (S - 1)
      ≤ lam * Real.log 2 + (Real.log K + lam * Real.log 2) / (S - 1) := by
  have hS1 : (0 : ℝ) < S - 1 := by linarith
  have hlog : Real.log M ≤ Real.log K + lam * S * Real.log 2 := by
    have h1 : Real.log M ≤ Real.log (K * (2 : ℝ) ^ (lam * S)) :=
      Real.log_le_log hM hbound
    rwa [Real.log_mul (ne_of_gt hK) (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)),
        Real.log_rpow (by norm_num)] at h1
  calc Real.log M / (S - 1)
      ≤ (Real.log K + lam * S * Real.log 2) / (S - 1) := by
        gcongr
    _ = lam * Real.log 2 + (Real.log K + lam * Real.log 2) / (S - 1) :=
        bound_split K lam S (by linarith)

theorem remainder_tendsto_zero (c : ℝ) :
    Tendsto (fun S : ℝ => c / (S - 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun S : ℝ => S - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_id
  exact tendsto_const_nhds.div_atTop h

theorem bound_tendsto (K lam : ℝ) :
    Tendsto (fun S : ℝ => lam * Real.log 2 + (Real.log K + lam * Real.log 2) / (S - 1))
      atTop (𝓝 (lam * Real.log 2)) := by
  have h := remainder_tendsto_zero (Real.log K + lam * Real.log 2)
  simpa using tendsto_const_nhds.add h

end RevPebbling.Readout
