import RevPebbling.GameGap
import RevPebbling.GameKnill
import RevPebbling.KnillUnique

namespace RevPebbling.GameDecomposition

open RevPebbling.PebblingFoundations RevPebbling.DifferenceMergeProperty
open RevPebbling.CountRecursion RevPebbling.GameReach RevPebbling.GameKnill
open RevPebbling.GameCost RevPebbling.GameGap RevPebbling.KnillUnique
open RevPebbling.RowMax

theorem gameF_one (S : Nat) (hS : 1 ≤ S) : gameF 1 S = 1 := by
  refine Nat.le_antisymm (gameF_le (reachIn_one S hS)) ?_
  by_contra hlt
  have hzero : gameF 1 S = 0 := by omega
  obtain ⟨t, hlen, _, _, hex, _⟩ :=
    reachIn_gameF (n := 1) (S := S) ⟨1, reachIn_one S hS⟩
  rw [hzero] at hlen
  have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [ht] at hex
  simp [execB, emptyBoard, doneBoard] at hex

theorem gameF_knill_le (s : Nat) :
    ∀ k l, k ≤ (rowIter s).length → l ≤ (rowIter s).length →
      gameF (k + l + 2) (s + 3)
        ≤ gameF (l + 1) (s + 3)
          + Fpre (rowIter s) (l + 1) + Fpre (rowIter s) (k + 1) := by
  intro k l hk hl
  rw [rowIter_length s] at hk hl
  have hpow : (1:Nat) ≤ 2 ^ (s + 1) := two_pow_ge_one (s + 1)
  have hpow2 : (2:Nat) ^ (s + 2) = 2 * 2 ^ (s + 1) := by
    rw [Nat.pow_succ]; omega

  have hnonempty : ∃ t, ReachIn (l + 1) (s + 1 + 2) t :=
    ⟨_, reachIn_Fpre (s + 1) (l + 1) (by omega) (by omega)⟩
  have hA : ReachIn (l + 1) (s + 3) (gameF (l + 1) (s + 3)) :=
    reachIn_gameF hnonempty

  have hC : ReachIn (k + 1) (s + 2) (Fpre (rowIter s) (k + 1)) :=
    reachIn_Fpre s (k + 1) (by omega) (by omega)
  have hB : ReachIn (l + 1) (s + 2) (Fpre (rowIter s) (l + 1)) :=
    reachIn_Fpre s (l + 1) (by omega) (by omega)
  have hcomp := reach_compose (m := l + 1) (k := k + 1) (S := s + 3)
    (by omega) (by omega) (by omega) hA (by simpa using hC) (by simpa using hB)
  have hn : l + 1 + (k + 1) = k + l + 2 := by omega
  rw [hn] at hcomp
  have := gameF_le hcomp
  omega

def GameAttain : Prop :=
  ∀ (s n : Nat), 2 ≤ n → n ≤ 2 * (rowIter s).length + 2 →
    ∃ k l, k + l + 2 = n ∧ k ≤ (rowIter s).length ∧ l ≤ (rowIter s).length ∧
      gameF n (s + 3) = gameF (l + 1) (s + 3)
        + Fpre (rowIter s) (l + 1) + Fpre (rowIter s) (k + 1)

theorem solvesKnill_of_attain (h : GameAttain) (s : Nat) :
    SolvesKnill (rowIter s) (fun n => gameF n (s + 3)) where
  base := gameF_one (s + 3) (by omega)
  le := gameF_knill_le s
  attain := h s

theorem gameF_eq_Fpre (h : GameAttain) (s n : Nat)
    (h1 : 1 ≤ n) (h2 : n ≤ 2 * (rowIter s).length + 2) :
    gameF n (s + 3) = Fpre (rowIter (s + 1)) n := by
  obtain ⟨hsort, hpos⟩ := rowIter_invariant s
  have hrow : (gen (rowIter s) (2 * (rowIter s).length)).1 = rowIter (s + 1) := rfl
  have hs := solves_eq_gen hsort hpos (solvesKnill_of_attain h s) n h1 h2
  rw [hrow] at hs
  exact hs

theorem three_le_gameF_two : 3 ≤ gameF 2 2 := by
  by_contra hlt
  obtain ⟨t, hlen, hr, hleg, hex, _⟩ :=
    reachIn_gameF (n := 2) (S := 2) ⟨3, reach_two⟩
  have hlen2 : t.length ≤ 2 := by omega
  match t, hlen2 with
  | [], _ => simp [execB, emptyBoard, doneBoard] at hex
  | [a], _ =>
      have ha : a = 0 ∨ a = 1 := by have := hr a (by simp); omega
      rcases ha with rfl | rfl <;>
        simp [execB, emptyBoard, doneBoard, toggle, nth, legalB, okMove] at hex hleg
  | [a, b], _ =>
      have ha : a = 0 ∨ a = 1 := by have := hr a (by simp); omega
      have hb : b = 0 ∨ b = 1 := by have := hr b (by simp); omega
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [execB, emptyBoard, doneBoard, toggle, nth, legalB, okMove] at hex hleg

theorem gameOptimal_of_attain (h : GameAttain) : GameOptimal := by
  intro s
  match s with
  | 0 =>
      have hf : fRow 2 = 3 := by decide
      rw [hf]
      simpa using three_le_gameF_two
  | s + 1 =>
      have hlen := rowIter_length s
      have hpow : (1:Nat) ≤ 2 ^ (s + 1) := two_pow_ge_one (s + 1)
      have hbound : 2 ^ (s + 1 + 1) ≤ 2 * (rowIter s).length + 2 := by
        rw [hlen, Nat.pow_succ]; omega
      have heq := gameF_eq_Fpre h s (2 ^ (s + 2)) (by
        have : (1:Nat) ≤ 2 ^ (s + 2) := two_pow_ge_one (s + 2)
        omega) (by simpa using hbound)
      rw [heq, Fpre_reach_limit (s + 1)]

end RevPebbling.GameDecomposition
