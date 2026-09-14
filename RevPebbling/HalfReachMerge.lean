import RevPebbling.HalfReachRecurrence
import RevPebbling.CountRecursion

namespace RevPebbling.HalfReachMerge

open RevPebbling.DifferenceMergeProperty
open RevPebbling.CountRecursion

def fullMarginals (row : List Nat) : List Nat :=
  1 :: row.map (fun v => 2 * v)

def halfMarginals : List (List Nat) → List Nat
  | [] => []
  | row :: rows => smerge (fullMarginals row) (halfMarginals rows)

def predictedCount : List (List Nat) → Nat → Nat
  | [], _ => 0
  | row :: rows, x => 1 + countLe row (x / 2) + predictedCount rows x

theorem half_marginal_merge_is_min_convolution (a b : List Nat)
    (ha : NDec a) (hb : NDec b) (n : Nat)
    (hn : n ≤ a.length + b.length) :
    (∀ k l, k + l = n → k ≤ a.length → l ≤ b.length →
      ((smerge a b).take n).sum ≤ (a.take k).sum + (b.take l).sum) ∧
    (∃ k l, k + l = n ∧ k ≤ a.length ∧ l ≤ b.length ∧
      ((smerge a b).take n).sum = (a.take k).sum + (b.take l).sum) :=
  merged_prefix_is_min_split a b ha hb n hn

theorem countLe_map_two_mul (row : List Nat) (x : Nat) :
    countLe (row.map (fun v => 2 * v)) x = countLe row (x / 2) := by
  induction row with
  | nil => rfl
  | cons v row ih =>
      rw [List.map_cons, countLe_cons, countLe_cons, ih]
      congr 1
      have hiff : 2 * v ≤ x ↔ v ≤ x / 2 := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        omega
      simp [hiff]

theorem countLe_fullMarginals (row : List Nat) (x : Nat) (hx : 1 ≤ x) :
    countLe (fullMarginals row) x = 1 + countLe row (x / 2) := by
  rw [fullMarginals, countLe_cons, countLe_map_two_mul]
  simp [hx, Nat.add_comm]

theorem halfMarginals_countLe (rows : List (List Nat)) (x : Nat) (hx : 1 ≤ x) :
    countLe (halfMarginals rows) x = predictedCount rows x := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      unfold halfMarginals predictedCount
      rw [countLe, smerge_countP]
      change countLe (fullMarginals row) x + countLe (halfMarginals rows) x = _
      rw [countLe_fullMarginals row x hx, ih]

end RevPebbling.HalfReachMerge
