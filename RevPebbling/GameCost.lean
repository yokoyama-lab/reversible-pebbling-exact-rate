import RevPebbling.GameKnill
import RevPebbling.RowMax
import Mathlib.Order.Lattice.Nat

namespace RevPebbling.GameCost

open RevPebbling.PebblingFoundations RevPebbling.DifferenceMergeProperty
open RevPebbling.CountRecursion RevPebbling.GameReach RevPebbling.GameKnill
open RevPebbling.RowMax

noncomputable def gameF (n S : Nat) : Nat := sInf {t | ReachIn n S t}

theorem gameF_le {n S t : Nat} (h : ReachIn n S t) : gameF n S ≤ t :=
  Nat.sInf_le h

theorem reachIn_gameF {n S : Nat} (h : ∃ t, ReachIn n S t) :
    ReachIn n S (gameF n S) :=
  Nat.sInf_mem h

theorem gameF_le_Fpre (s n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ (s + 1)) :
    gameF n (s + 2) ≤ Fpre (rowIter s) n :=
  gameF_le (reachIn_Fpre s n h1 h2)

theorem Fpre_reach_limit (s : Nat) :
    Fpre (rowIter s) (2 ^ (s + 1)) = fRow (s + 2) := by
  have hlen := rowIter_length s
  have h2 := two_pow_ge_one s
  have htake : (rowIter s).take (2 ^ (s + 1) - 1) = rowIter s := by
    refine List.take_of_length_le ?_
    omega
  show 1 + 2 * ((rowIter s).take (2 ^ (s + 1) - 1)).sum = 1 + 2 * (rowIter s).sum
  rw [htake]

theorem gameF_le_fRow (s : Nat) : gameF (2 ^ (s + 1)) (s + 2) ≤ fRow (s + 2) := by
  rw [← Fpre_reach_limit s]
  exact gameF_le_Fpre s (2 ^ (s + 1)) (two_pow_ge_one (s + 1)) (Nat.le_refl _)

example : gameF 2 2 ≤ 3 := by
  have h := gameF_le_fRow 0
  have hf : fRow 2 = 3 := by decide
  simpa [hf] using h

end RevPebbling.GameCost
