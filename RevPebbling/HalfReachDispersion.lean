import RevPebbling.HalfReachQuantile
import RevPebbling.RateTransferLow

namespace RevPebbling.HalfReachDispersion

open RevPebbling.CountRecursion RevPebbling.DifferenceMergeProperty
open RevPebbling.HalfReachBridge RevPebbling.HalfReachQuantile
open RevPebbling.RateTransferLow RevPebbling.DispersionReal
open RevPebbling.HalfReachMerge

theorem halfCost_ge_of_dCount (S n x : Nat) (hx : 1 ≤ x) (hn : n ≤ 2 ^ S - 1) :
    (n - dCount S x) * (x + 1) ≤ halfCost S n := by
  have hlen : n ≤ (halfMarginals (rowsDownFrom S)).length := by
    rw [halfMarginals_length]; exact hn
  have h := sum_take_ge_of_countLe (halfMarginals (rowsDownFrom S)) n x hlen
  rwa [countLe_halfMarginals_eq_dCount S x hx] at h

theorem gameH_ge_of_dCount (S n x : Nat) (hx : 1 ≤ x) (hn : n ≤ 2 ^ S - 1) :
    (n - dCount S x) * (x + 1) ≤ gameH n S := by
  rw [gameH_eq_halfCost S n hn]
  exact halfCost_ge_of_dCount S n x hx hn

theorem gameH_left_ge_of_dCount (S x : Nat) (hx : 1 ≤ x) (hS : 2 ≤ S)
    (hcount : dCount S x ≤ 2 ^ (S - 2)) :
    2 ^ (S - 2) * (x + 1) ≤ gameH (2 ^ (S - 1)) S := by
  have hpow : (2 : Nat) ^ (S - 1) = 2 ^ (S - 2) * 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, S = j + 2 := ⟨S - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 from rfl]
    exact Nat.pow_succ 2 j
  have hone : (1 : Nat) ≤ 2 ^ S := Nat.one_le_two_pow
  have hle : 2 ^ (S - 1) ≤ 2 ^ S - 1 := by
    have h1 : (2 : Nat) ^ S = 2 ^ (S - 1) * 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, S = j + 1 := ⟨S - 1, by omega⟩
      simpa using Nat.pow_succ 2 j
    have h2 : (1 : Nat) ≤ 2 ^ (S - 1) := Nat.one_le_two_pow
    omega
  have h := gameH_ge_of_dCount S (2 ^ (S - 1)) x hx hle
  have hsub : 2 ^ (S - 2) ≤ 2 ^ (S - 1) - dCount S x := by omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) h

theorem one_lt_lam {M q lam th : ℝ} (hM : 1 ≤ M) (_hth0 : 0 ≤ th) (hth1 : th < 1)
    (hstep : 1 / M + 1 + max (lam * th ^ q) ((1 - th) ^ q) ≤ lam) : 1 < lam := by
  have hMpos : (0 : ℝ) < M := by linarith
  have hinv : (0 : ℝ) < 1 / M := by positivity
  have hnn : (0 : ℝ) ≤ (1 - th) ^ q := Real.rpow_nonneg (by linarith) q
  have hmax : (0 : ℝ) ≤ max (lam * th ^ q) ((1 - th) ^ q) :=
    le_trans hnn (le_max_right _ _)
  linarith

theorem dCount_le_geom (M q lam th : ℝ)
    (hM : 1 ≤ M) (hq : 0 ≤ q) (hlam : 1 ≤ lam)
    (hth0 : 0 ≤ th) (hth1 : th < 1)
    (hstep : 1 / M + 1 + max (lam * th ^ q) ((1 - th) ^ q) ≤ lam) :
    ∀ (S x : Nat), (dCount S x : ℝ)
      ≤ (S : ℝ) + Phi M q (x / 2) * ∑ j ∈ Finset.range S, lam ^ j := by
  have hdisp := dispersion_real M q lam th hM hq hlam hth0 hth1 hstep
  intro S
  induction S with
  | zero => intro x; simp [dCount]
  | succ S ih =>
      intro x
      have hP : (0 : ℝ) ≤ Phi M q (x / 2) := Phi_nonneg (by linarith) _
      have hlam0 : (0 : ℝ) ≤ lam := by linarith
      have hstepUp : (countLe (rowOf (S + 1)) (x / 2) : ℝ)
          ≤ Phi M q (x / 2) * lam ^ S := by
        match S with
        | 0 =>
            have : countLe (rowOf 1) (x / 2) = 0 := rfl
            rw [this]
            simpa using hP
        | j + 1 =>
            have hrow : rowOf (j + 1 + 1) = rowIter j := rfl
            rw [hrow]
            refine le_trans (hdisp j (x / 2)) ?_
            have hp : lam ^ j ≤ lam ^ (j + 1) := by
              rw [pow_succ]
              nlinarith [pow_nonneg hlam0 j]
            exact mul_le_mul_of_nonneg_left hp hP
      have hih := ih x
      have hexp : (dCount (S + 1) x : ℝ)
          = 1 + (countLe (rowOf (S + 1)) (x / 2) : ℝ) + (dCount S x : ℝ) := by
        show ((1 + countLe (rowOf (S + 1)) (x / 2) + dCount S x : Nat) : ℝ) = _
        push_cast
        ring
      rw [hexp, Finset.sum_range_succ, mul_add]
      push_cast
      linarith

theorem geom_range_le {lam : ℝ} (h : 1 < lam) (S : Nat) :
    ∑ j ∈ Finset.range S, lam ^ j ≤ lam ^ S / (lam - 1) := by
  have hd : (0 : ℝ) < lam - 1 := by linarith
  have hpos : (0 : ℝ) < 1 / (lam - 1) := div_pos one_pos hd
  rw [geom_sum_eq (ne_of_gt h) S, sub_div]
  linarith

theorem dCount_le_dispersion (M q lam th : ℝ)
    (hM : 1 ≤ M) (hq : 0 ≤ q) (hlam : 1 ≤ lam)
    (hth0 : 0 ≤ th) (hth1 : th < 1)
    (hstep : 1 / M + 1 + max (lam * th ^ q) ((1 - th) ^ q) ≤ lam)
    (S x : Nat) :
    (dCount S x : ℝ) ≤ (S : ℝ) + Phi M q (x / 2) * (lam ^ S / (lam - 1)) := by
  have h1 := dCount_le_geom M q lam th hM hq hlam hth0 hth1 hstep S x
  have hlt := one_lt_lam hM hth0 hth1 hstep
  have hP : (0 : ℝ) ≤ Phi M q (x / 2) := Phi_nonneg (by linarith) _
  have h2 := geom_range_le hlt S
  nlinarith [mul_le_mul_of_nonneg_left h2 hP]

theorem gameH_left_ge_of_dispersion (M q lam th : ℝ)
    (hM : 1 ≤ M) (hq : 0 ≤ q) (hlam : 1 ≤ lam)
    (hth0 : 0 ≤ th) (hth1 : th < 1)
    (hstep : 1 / M + 1 + max (lam * th ^ q) ((1 - th) ^ q) ≤ lam)
    (S x : Nat) (hx : 1 ≤ x) (hS : 2 ≤ S)
    (hsmall : (S : ℝ) + Phi M q (x / 2) * (lam ^ S / (lam - 1))
      ≤ ((2 ^ (S - 2) : Nat) : ℝ)) :
    2 ^ (S - 2) * (x + 1) ≤ gameH (2 ^ (S - 1)) S := by
  refine gameH_left_ge_of_dCount S x hx hS ?_
  have h := dCount_le_dispersion M q lam th hM hq hlam hth0 hth1 hstep S x
  have : ((dCount S x : Nat) : ℝ) ≤ ((2 ^ (S - 2) : Nat) : ℝ) := le_trans h hsmall
  exact_mod_cast this

theorem dCount_five_one : dCount 5 1 = 5 := by decide

theorem gameH_sixteen_five_ge : 22 ≤ gameH (2 ^ 4) 5 := by
  have h := gameH_ge_of_dCount 5 (2 ^ 4) 1 (by omega) (by omega)
  rw [dCount_five_one] at h
  norm_num at h
  exact h

theorem pigeonhole_five : Fpre (rowIter 3) (2 ^ 2 + 1) = 9 := by decide

example : 9 ≤ gameH (2 ^ 4) 5 := by
  have h := fpre_le_gameH_left 2
  norm_num [pigeonhole_five] at h ⊢
  exact h

unseal RevPebbling.DifferenceMergeProperty.smerge in

example : halfCost 5 (2 ^ 4) = 29 := by decide

#print axioms halfCost_ge_of_dCount
#print axioms gameH_ge_of_dCount
#print axioms gameH_left_ge_of_dCount
#print axioms one_lt_lam
#print axioms dCount_le_geom
#print axioms geom_range_le
#print axioms dCount_le_dispersion
#print axioms gameH_left_ge_of_dispersion
#print axioms gameH_sixteen_five_ge

end RevPebbling.HalfReachDispersion
