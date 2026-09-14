import RevPebbling.CutLower
import RevPebbling.CutPlays

namespace RevPebbling.CutSum

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.GameCost
open RevPebbling.CutOptimal RevPebbling.CutUpper RevPebbling.CutLower
open RevPebbling.CutAccounting

theorem three_way_sum_le {n S a x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x)
    (hdom : ∀ k w, firstOn (execB (emptyBoard n) (s.take k)) = some w → w ≤ x)
    (hpk : maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S) :
    gameF (x + 1) (S + 1) + gameF (x + 1) S + gameF (n - (x + 1)) S
      ≤ s.length := by
  have h1 := gameF_le_lower_prefix (n := n) (S := S + 1) (a := a) (x := x)
    (by omega) hleg hpeak hfirst
  have h2 := gameF_le_lower_suffix (n := n) (S := S) (a := a) (x := x)
    hx hleg hex hfirst hpk
  have h3 := gameF_le_upper (n := n) (S := S) (x := x) hx hr hleg hex hpeak hdom
  have hsum := length_cut3 x a s
  omega

theorem gameF_recursion_ge {n S a x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hopt : s.length ≤ gameF n (S + 1))
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x)
    (hdom : ∀ k w, firstOn (execB (emptyBoard n) (s.take k)) = some w → w ≤ x)
    (hpk : maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S) :
    gameF (x + 1) (S + 1) + gameF (x + 1) S + gameF (n - (x + 1)) S
      ≤ gameF n (S + 1) :=
  Nat.le_trans
    (three_way_sum_le hx hr hleg hex hpeak hfirst hdom hpk) hopt

theorem gameF_split_le {m k S : Nat} (hm : 1 ≤ m) (hk : 1 ≤ k) (hS : 1 ≤ S)
    (h1 : ∃ t, ReachIn m S t) (h2 : ∃ t, ReachIn m (S - 1) t)
    (h3 : ∃ t, ReachIn k (S - 1) t) :
    gameF (m + k) S ≤ gameF m S + gameF k (S - 1) + gameF m (S - 1) :=
  gameF_le (reach_compose hm hk hS (reachIn_gameF h1) (reachIn_gameF h3)
    (reachIn_gameF h2))

end RevPebbling.CutSum
