import Std

namespace RevPebbling.PebblingGame

def popcount : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

def legalMoves (n p st : Nat) : List Nat :=
  (List.range n).filterMap fun i =>
    if i = 0 || st / 2 ^ (i - 1) % 2 = 1 then
      let ns := st ^^^ 2 ^ i
      if popcount ns ≤ p then some ns else none
    else none

def expand (n p : Nat) (visited frontier : List Nat) : List Nat :=
  ((frontier.flatMap (legalMoves n p)).filter
    (fun st => !(visited.contains st))).eraseDups

def bfsGo (n p : Nat) : Nat → List Nat → List Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, visited, frontier, steps =>
      if frontier.contains (2 ^ (n - 1)) then some steps
      else
        let next := expand n p visited frontier
        match next with
        | [] => none
        | _ => bfsGo n p fuel (visited ++ next) next (steps + 1)

def mstar (n p : Nat) : Option Nat :=
  bfsGo n p 100 [0] [0] 0

def pmin : Nat → Nat
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 3
  | 5 => 4 | 6 => 4 | 7 => 4 | _ => 4

theorem mstar_table :
    ((List.range 8).map fun i => mstar (i + 1) (pmin (i + 1))) =
      [some 1, some 3, some 5, some 9, some 11, some 15, some 19,
       some 25] := by
  native_decide

theorem pmin_table :
    ((List.range 7).map fun i => mstar (i + 2) (pmin (i + 2) - 1)) =
      [none, none, none, none, none, none, none] := by
  native_decide

end RevPebbling.PebblingGame
