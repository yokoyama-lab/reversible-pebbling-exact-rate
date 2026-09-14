import RevPebbling.KnillRecursion
import RevPebbling.GameDecomposition

namespace RevPebbling.AttainSplit

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.GameCost
open RevPebbling.CountRecursion RevPebbling.DifferenceMergeProperty

def LowerRowExact (s : Nat) : Prop :=
  ∀ m, 1 ≤ m → m ≤ 2 ^ (s + 1) → gameF m (s + 2) = Fpre (rowIter s) m

theorem lowerRowExact_le (s m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ (s + 1)) :
    gameF m (s + 2) ≤ Fpre (rowIter s) m :=
  gameF_le_Fpre s m h1 h2

theorem attain_split_of_recursion {s n x : Nat}
    (hx : x + 1 < n)
    (hxb : x + 1 ≤ 2 ^ (s + 1))
    (hkb : n - (x + 1) ≤ 2 ^ (s + 1))
    (hk1 : 1 ≤ n - (x + 1))
    (hrec : gameF n (s + 3)
      = gameF (x + 1) (s + 3) + gameF (x + 1) (s + 2)
        + gameF (n - (x + 1)) (s + 2))
    (hlow : LowerRowExact s) :
    ∃ k l, k + l + 2 = n ∧ k ≤ (rowIter s).length ∧ l ≤ (rowIter s).length ∧
      gameF n (s + 3) = gameF (l + 1) (s + 3)
        + Fpre (rowIter s) (l + 1) + Fpre (rowIter s) (k + 1) := by
  have hlen := rowIter_length s
  refine ⟨n - (x + 1) - 1, x, by omega, ?_, ?_, ?_⟩
  · rw [hlen]; omega
  · rw [hlen]; omega
  · have hidx : n - (x + 1) - 1 + 1 = n - (x + 1) := by omega
    rw [hidx, hrec, hlow (x + 1) (by omega) hxb, hlow (n - (x + 1)) hk1 hkb]

theorem attain_split_cutFull {s n S : Nat} {p : List Nat}
    (hS : 1 ≤ S) (hn : 2 ≤ n) (hSlv : S + 1 = s + 3)
    (hx : RevPebbling.CutFull.cutFull n S p + 1 < n)
    (hxb : RevPebbling.CutFull.cutFull n S p + 1 ≤ 2 ^ (s + 1))
    (hkb : n - (RevPebbling.CutFull.cutFull n S p + 1) ≤ 2 ^ (s + 1))
    (hk1 : 1 ≤ n - (RevPebbling.CutFull.cutFull n S p + 1))
    (hrec : gameF n (s + 3)
      = gameF (RevPebbling.CutFull.cutFull n S p + 1) (s + 3)
        + gameF (RevPebbling.CutFull.cutFull n S p + 1) (s + 2)
        + gameF (n - (RevPebbling.CutFull.cutFull n S p + 1)) (s + 2))
    (hlow : LowerRowExact s) :
    ∃ k l, k + l + 2 = n ∧ k ≤ (rowIter s).length ∧ l ≤ (rowIter s).length ∧
      gameF n (s + 3) = gameF (l + 1) (s + 3)
        + Fpre (rowIter s) (l + 1) + Fpre (rowIter s) (k + 1) :=
  attain_split_of_recursion hx hxb hkb hk1 hrec hlow

end RevPebbling.AttainSplit
