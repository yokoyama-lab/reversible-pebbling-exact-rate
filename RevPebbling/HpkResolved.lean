import RevPebbling.UpperPersist
import RevPebbling.KnillRecursion

namespace RevPebbling.HpkResolved

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.GameCost
open RevPebbling.CutOptimal RevPebbling.CutLower RevPebbling.CutFull
open RevPebbling.CutTime RevPebbling.CutAccounting RevPebbling.CutSum
open RevPebbling.FullWindow RevPebbling.LowerSuffixPeak RevPebbling.UpperPersist

theorem shiftAbove_ne_nil_of_mem {x : Nat} {t : List Nat} {i : Nat}
    (hi : i ∈ t) (hx : x < i) : shiftAbove x t ≠ [] := by
  intro h
  have : (i - (x + 1)) ∈ shiftAbove x t :=
    List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simpa using hx⟩, rfl⟩
  rw [h] at this
  exact absurd this (by simp)

theorem upper_empty_of_no_move {n x q : Nat} {s : List Nat}
    (h : shiftAbove x (s.take q) = []) :
    ones ((execB (emptyBoard n) (s.take q)).drop (x + 1)) = 0 := by
  rw [ones, List.count_eq_zero]
  intro hc
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hc
  have hval : nth ((execB (emptyBoard n) (s.take q)).drop (x + 1)) j = true := by
    rw [nth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, hjv]; rfl
  rw [RevPebbling.LiftAbove.nth_drop_add] at hval
  have hnot : (j + (x + 1)) ∉ s.take q := by
    intro hm
    exact shiftAbove_ne_nil_of_mem hm (by omega) h
  rw [nth_exec_of_not_mem _ _ _ hnot] at hval
  rw [show emptyBoard n = List.replicate n false from rfl, nth_replicate] at hval
  exact Bool.noConfusion hval

theorem upper_ones_at_full_cut {n S x a : Nat} {s : List Nat}
    (hfull : ones (execB (emptyBoard n) (s.take a)) = S + 1)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x) :
    S ≤ ones ((execB (emptyBoard n) (s.take a)).drop (x + 1)) := by
  set c := execB (emptyBoard n) (s.take a) with hc
  obtain ⟨hon, hlow⟩ := firstOn_spec c x hfirst

  have hz : ones (c.take x) = 0 := ones_take_zero hlow

  have hsplit1 := ones_take_drop (c.take (x + 1)) x
  have htt : (c.take (x + 1)).take x = c.take x := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hd1 : ones ((c.take (x + 1)).drop x) ≤ 1 := by
    have hlen : ((c.take (x + 1)).drop x).length ≤ 1 := by
      rw [List.length_drop, List.length_take]; omega
    have := List.count_le_length (a := true) (l := (c.take (x + 1)).drop x)
    rw [ones]; omega
  rw [htt, hz] at hsplit1
  have hsplit2 := ones_take_drop c (x + 1)
  omega

theorem hpk_at_full_cut {n S x a : Nat} {s : List Nat}
    (hx : x + 1 ≤ n) (hS : 1 ≤ S)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hopt : s.length ≤ gameF n (S + 1))
    (hfull : ones (execB (emptyBoard n) (s.take a)) = S + 1)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x) :
    maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S := by

  have hua := upper_ones_at_full_cut hfull hfirst
  have hmovea : shiftAbove x (s.take a) ≠ [] := by
    intro h
    have := upper_empty_of_no_move (n := n) h
    omega
  refine hpk_of_upper_nonempty hpeak (lower_cfg_eq_doneBoard (by omega) hfirst) ?_
  intro k
  refine upper_nonempty_of_optimal (S := S + 1) hx hr hleg hex hpeak hopt ?_

  intro h
  refine hmovea ?_
  rcases List.eq_nil_or_concat (shiftAbove x (s.take a)) with hnil | ⟨_, i, hcons⟩
  · exact hnil
  · exfalso
    have hmem : i ∈ shiftAbove x (s.take a) := by rw [hcons]; simp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    have hjf := List.mem_filter.mp hj
    have hjt : j ∈ s.take (a + k) := by
      have : s.take a = (s.take (a + k)).take a := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [this] at hjf
      exact List.mem_of_mem_take hjf.1
    exact shiftAbove_ne_nil_of_mem hjt (by simpa using hjf.2) h

theorem gameF_recursion_ge_final {n S : Nat} {s : List Nat}
    (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s = S + 1)
    (hopt : s.length ≤ gameF n (S + 1)) :
    gameF (cutFull n S s + 1) (S + 1)
      + gameF (cutFull n S s + 1) S
      + gameF (n - (cutFull n S s + 1)) S ≤ gameF n (S + 1) := by
  obtain ⟨a, hafull, ha⟩ := cutFull_attained (exists_full_time hpeak)
  have hx : cutFull n S s + 1 < n := cutFull_lt hS hn
  have hpk := hpk_at_full_cut (x := cutFull n S s) (a := a) (by omega) hS hr hleg hex
    (Nat.le_of_eq hpeak) hopt hafull ha
  have h1 := gameF_le_lower_prefix (n := n) (S := S + 1) (a := a)
    (x := cutFull n S s) (by omega) hleg (Nat.le_of_eq hpeak) ha
  have h2 := gameF_le_lower_suffix (n := n) (S := S) (a := a)
    (x := cutFull n S s) hx hleg hex ha hpk
  have h3 := gameF_le_upper_cutFull hS hn hr hleg hex (Nat.le_of_eq hpeak)
  have hsum := length_cut3 (cutFull n S s) a s
  omega

theorem gameF_recursion_eq_final {n S : Nat} {s : List Nat}
    (hS : 1 ≤ S) (hn : 2 ≤ n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s = S + 1)
    (hopt : s.length ≤ gameF n (S + 1))
    (p1 : ∃ t, ReachIn (cutFull n S s + 1) (S + 1) t)
    (p2 : ∃ t, ReachIn (cutFull n S s + 1) S t)
    (p3 : ∃ t, ReachIn (n - (cutFull n S s + 1)) S t) :
    gameF n (S + 1)
      = gameF (cutFull n S s + 1) (S + 1)
        + gameF (cutFull n S s + 1) S
        + gameF (n - (cutFull n S s + 1)) S := by
  have hx : cutFull n S s + 1 < n := cutFull_lt hS hn
  have hge := gameF_recursion_ge_final hS hn hr hleg hex hpeak hopt
  have hle := gameF_split_le (m := cutFull n S s + 1)
    (k := n - (cutFull n S s + 1)) (S := S + 1)
    (by omega) (by omega) (by omega) p1 (by simpa using p2) (by simpa using p3)
  rw [show cutFull n S s + 1 + (n - (cutFull n S s + 1)) = n by omega] at hle
  simp only [Nat.add_sub_cancel] at hle
  omega

end RevPebbling.HpkResolved
