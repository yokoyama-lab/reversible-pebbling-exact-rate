import RevPebbling.AnchorDP
import RevPebbling.AnchorGrowth
import RevPebbling.BlockSim

namespace RevPebbling.AnchorCertify

open RevPebbling.AnchorDP RevPebbling.AnchorPacked RevPebbling.AnchorGrid
open RevPebbling.CompositionAnchor RevPebbling.AnchorGrowth
open RevPebbling.GrowthRate RevPebbling.RowMax RevPebbling.GrowthClosedForm

theorem verify_198 : verify 5 4096 198 = true := by native_decide

theorem cert_198 : flPow2 198 ≤ (rows 5 4096 198)[2205]! := by native_decide

theorem gval_2205 : gval 5 2205 = 62 * 2 ^ 67 := by native_decide

theorem anchor_198 (s : Nat) : midv (s + 198) ≤ midv s * (62 * 2 ^ 67) := by
  have h := midv_le_of_verify (M := 5) (N := 4096) (K := 198) (by omega)
    verify_198 (istar := 2205) (by omega) cert_198 s
  rwa [gval_2205] at h

set_option maxHeartbeats 0 in

theorem verify_1198 : verify 5 14976 1198 = true := by native_decide

set_option maxHeartbeats 0 in

theorem cert_1198 : flPow2 1198 ≤ (rows 5 14976 1198)[13021]! := by native_decide

theorem gval_13021 : gval 5 13021 = 62 * 2 ^ 405 := by native_decide

theorem anchor_1198 (s : Nat) : midv (s + 1198) ≤ midv s * (62 * 2 ^ 405) := by
  have h := midv_le_of_verify (M := 5) (N := 14976) (K := 1198) (by omega)
    verify_1198 (istar := 13021) (by omega) cert_1198 s
  rwa [gval_13021] at h

set_option exponentiation.threshold 2000 in

theorem anchor_witness : 62 * 2 ^ 405 * 1000000 ^ 1198 ≤ 1268421 ^ 1198 := by
  decide

set_option exponentiation.threshold 2000 in
theorem v_le_pow : ((62 * 2 ^ 405 : Nat) : ℝ) ≤ (1268421 / 1000000 : ℝ) ^ 1198 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h : ((62 * 2 ^ 405 * 1000000 ^ 1198 : Nat) : ℝ)
      ≤ ((1268421 ^ 1198 : Nat) : ℝ) := by exact_mod_cast anchor_witness
  push_cast at h ⊢
  linarith

theorem c_le_2_536842 : RevPebbling.BlockSim.c ≤ 2536842 / 1000000 := by
  have h := growth_le_of_anchor RevPebbling.BlockSim.submult_fRow
    (t := 1198) (v := 62 * 2 ^ 405) (by omega) anchor_1198
    (B := 1268421 / 1000000) (by norm_num) v_le_pow
  have hid : (2 : ℝ) * (1268421 / 1000000) = 2536842 / 1000000 := by norm_num
  rw [hid] at h
  exact h

end RevPebbling.AnchorCertify
