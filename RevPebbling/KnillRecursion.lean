import RevPebbling.CutTime
import RevPebbling.CutLower
import RevPebbling.CutSum

namespace RevPebbling.KnillRecursion

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.GameCost
open RevPebbling.CutOptimal RevPebbling.CutLower RevPebbling.CutFull
open RevPebbling.CutTime RevPebbling.CutAccounting RevPebbling.CutSum

theorem gameF_recursion_ge_cutFull {n S : Nat} {s : List Nat}
    (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s = S + 1)
    (hpk : ∀ a, firstOn (execB (emptyBoard n) (s.take a)) = some (cutFull n S s) →
      maxOnes (doneBoard (cutFull n S s + 1))
        (keepBelow (cutFull n S s + 1) (s.drop a)) ≤ S) :
    gameF (cutFull n S s + 1) (S + 1)
      + gameF (cutFull n S s + 1) S
      + gameF (n - (cutFull n S s + 1)) S ≤ s.length := by
  obtain ⟨a, ha⟩ := cut_time_exists hpeak
  have hx : cutFull n S s + 1 < n := cutFull_lt hS hn
  have h1 := gameF_le_lower_prefix (n := n) (S := S + 1) (a := a)
    (x := cutFull n S s) (by omega) hleg (Nat.le_of_eq hpeak) ha
  have h2 := gameF_le_lower_suffix (n := n) (S := S) (a := a)
    (x := cutFull n S s) hx hleg hex ha (hpk a ha)
  have h3 := gameF_le_upper_cutFull hS hn hr hleg hex (Nat.le_of_eq hpeak)
  have hsum := length_cut3 (cutFull n S s) a s
  omega

theorem gameF_recursion_ge_opt {n S : Nat} {s : List Nat}
    (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s = S + 1)
    (hopt : s.length ≤ gameF n (S + 1))
    (hpk : ∀ a, firstOn (execB (emptyBoard n) (s.take a)) = some (cutFull n S s) →
      maxOnes (doneBoard (cutFull n S s + 1))
        (keepBelow (cutFull n S s + 1) (s.drop a)) ≤ S) :
    gameF (cutFull n S s + 1) (S + 1)
      + gameF (cutFull n S s + 1) S
      + gameF (n - (cutFull n S s + 1)) S ≤ gameF n (S + 1) :=
  Nat.le_trans
    (gameF_recursion_ge_cutFull hS hn hr hleg hex hpeak hpk) hopt

theorem gameF_recursion_eq {n S : Nat} {s : List Nat}
    (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s = S + 1)
    (hopt : s.length ≤ gameF n (S + 1))
    (hpk : ∀ a, firstOn (execB (emptyBoard n) (s.take a)) = some (cutFull n S s) →
      maxOnes (doneBoard (cutFull n S s + 1))
        (keepBelow (cutFull n S s + 1) (s.drop a)) ≤ S)
    (p1 : ∃ t, ReachIn (cutFull n S s + 1) (S + 1) t)
    (p2 : ∃ t, ReachIn (cutFull n S s + 1) S t)
    (p3 : ∃ t, ReachIn (n - (cutFull n S s + 1)) S t) :
    gameF n (S + 1)
      = gameF (cutFull n S s + 1) (S + 1)
        + gameF (cutFull n S s + 1) S
        + gameF (n - (cutFull n S s + 1)) S := by
  have hx : cutFull n S s + 1 < n := cutFull_lt hS hn
  have hge := gameF_recursion_ge_opt hS hn hr hleg hex hpeak hopt hpk
  have hle := gameF_split_le (m := cutFull n S s + 1)
    (k := n - (cutFull n S s + 1)) (S := S + 1)
    (by omega) (by omega) (by omega) p1 (by simpa using p2) (by simpa using p3)
  rw [show cutFull n S s + 1 + (n - (cutFull n S s + 1)) = n by omega] at hle
  simp only [Nat.add_sub_cancel] at hle
  omega

end RevPebbling.KnillRecursion
