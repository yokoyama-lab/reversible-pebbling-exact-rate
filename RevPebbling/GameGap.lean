import RevPebbling.GameCost

namespace RevPebbling.GameGap

open RevPebbling.GameReach RevPebbling.GameCost RevPebbling.RowMax

def GameOptimal : Prop := ∀ s : Nat, fRow (s + 2) ≤ gameF (2 ^ (s + 1)) (s + 2)

theorem gameF_eq_fRow (h : GameOptimal) (s : Nat) :
    gameF (2 ^ (s + 1)) (s + 2) = fRow (s + 2) :=
  Nat.le_antisymm (gameF_le_fRow s) (h s)

theorem gameF_eq_row_sum (h : GameOptimal) (s : Nat) :
    gameF (2 ^ (s + 1)) (s + 2) = 1 + 2 * (RevPebbling.CountRecursion.rowIter s).sum :=
  gameF_eq_fRow h s

end RevPebbling.GameGap
