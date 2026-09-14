import RevPebbling.RowMax

namespace RevPebbling.DoublingLower

open RevPebbling.DifferenceMergeProperty RevPebbling.CountRecursion
open RevPebbling.RowMax

theorem smerge_sum (a b : List Nat) : (smerge a b).sum = a.sum + b.sum := by
  fun_induction smerge a b with
  | case1 b => simp
  | case2 a => simp
  | case3 x xs y ys h ih => simp only [List.sum_cons, ih]; omega
  | case4 x xs y ys h ih => simp only [List.sum_cons, ih]; omega

theorem sum_le_zipWith_add : ∀ (a b : List Nat), b.length ≤ a.length →
    b.sum ≤ (List.zipWith (· + ·) a b).sum
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
      have ih := sum_le_zipWith_add xs ys (by simpa using h)
      simp only [List.zipWith_cons_cons, List.sum_cons]
      omega

theorem two_mul_fRow_le (s : Nat) : 2 * fRow (s + 2) ≤ fRow (s + 3) := by
  have hlen : (rowIter s).length ≤ (rowIter (s + 1)).length :=
    rowIter_succ_length_ge s

  have hsum : (rowIter (s + 1)).sum
      = 1 + ((rowIter s).sum
          + (List.zipWith (· + ·) (rowIter (s + 1)) (rowIter s)).sum) := by
    calc (rowIter (s + 1)).sum
        = (1 :: smerge (rowIter s)
            (List.zipWith (· + ·) (rowIter (s + 1)) (rowIter s))).sum :=
          congrArg List.sum (rowIter_succ_rep s)
      _ = 1 + ((rowIter s).sum
            + (List.zipWith (· + ·) (rowIter (s + 1)) (rowIter s)).sum) := by
          rw [List.sum_cons, smerge_sum]
  have hB := sum_le_zipWith_add (rowIter (s + 1)) (rowIter s) hlen
  show 2 * (1 + 2 * (rowIter s).sum) ≤ 1 + 2 * (rowIter (s + 1)).sum
  omega

theorem fRow_lower_doubling (s : Nat) : 2 * fRow (s + 2) - 1 ≤ fRow (s + 3) := by
  have := two_mul_fRow_le s
  omega

theorem two_pow_le_fRow : ∀ (s : Nat), 2 ^ (s + 1) + 1 ≤ fRow (s + 2)
  | 0 => by decide
  | s + 1 => by
      have ih := two_pow_le_fRow s
      have hd := two_mul_fRow_le s
      have hpow : (2:Nat) ^ (s + 2) = 2 * 2 ^ (s + 1) := by
        rw [Nat.pow_succ]; omega

      have hidx : fRow (s + 1 + 2) = fRow (s + 3) := rfl
      have hidx2 : (2:Nat) ^ (s + 1 + 1) = 2 ^ (s + 2) := rfl
      rw [hidx, hidx2]
      omega

example : ((List.range 5).all fun s =>
    decide (2 * fRow (s + 2) ≤ fRow (s + 3)) &&
    decide (2 ^ (s + 1) + 1 ≤ fRow (s + 2))) = true := by decide

end RevPebbling.DoublingLower
