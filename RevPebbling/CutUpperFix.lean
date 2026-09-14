import RevPebbling.CutSum

namespace RevPebbling.CutUpperFix

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.LiftAbove
open RevPebbling.GameCost RevPebbling.CutOptimal RevPebbling.CutUpper
open RevPebbling.CutLower RevPebbling.CutAccounting

theorem firstOn_doneBoard {n : Nat} (hn : 1 ≤ n) :
    firstOn (doneBoard n) = some (n - 1) := by
  cases hf : firstOn (doneBoard n) with
  | none =>
      exfalso
      have hz := ones_zero_of_firstOn_none _ hf
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      rw [ones_doneBoard j] at hz
      exact absurd hz (by omega)
  | some w =>
      obtain ⟨hon, _⟩ := firstOn_spec _ w hf
      rw [nth_doneBoard n w hn] at hon
      simp only [decide_eq_true_eq] at hon
      rw [hon]

theorem dom_impossible {n x : Nat} {s : List Nat} (hx : x + 1 < n)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hdom : ∀ k w, firstOn (execB (emptyBoard n) (s.take k)) = some w → w ≤ x) :
    False := by
  have hself : s.take s.length = s := List.take_of_length_le (Nat.le_refl _)
  have hf : firstOn (execB (emptyBoard n) (s.take s.length)) = some (n - 1) := by
    rw [hself, hex]
    exact firstOn_doneBoard (by omega)
  have := hdom s.length (n - 1) hf
  omega

theorem gameF_le_upper_of_peak {n S x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hupk : maxOnes (List.replicate (n - (x + 1)) false) (shiftAbove x s) ≤ S) :
    gameF (n - (x + 1)) S ≤ (shiftAbove x s).length := by
  have hdrop : (emptyBoard n).drop (x + 1) = emptyBoard (n - (x + 1)) := by
    show (List.replicate n false).drop (x + 1) = List.replicate (n - (x + 1)) false
    exact drop_replicate n (x + 1) false
  refine gameF_le ⟨shiftAbove x s, Nat.le_refl _, ?_, ?_, ?_, hupk⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have hif := List.mem_filter.mp hi
    have h1 := hr i hif.1
    have h2 : x < i := by simpa using hif.2
    omega
  · have h := legalB_shiftAbove x s (emptyBoard n) hleg
    rwa [hdrop] at h
  · have h := execB_shiftAbove x s (emptyBoard n)
    rw [hex, hdrop] at h
    rw [← h, doneBoard_drop hx]

theorem three_way_sum_le_peak {n S a x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x)
    (hupk : maxOnes (List.replicate (n - (x + 1)) false) (shiftAbove x s) ≤ S)
    (hpk : maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S) :
    gameF (x + 1) (S + 1) + gameF (x + 1) S + gameF (n - (x + 1)) S
      ≤ s.length := by
  have h1 := gameF_le_lower_prefix (n := n) (S := S + 1) (a := a) (x := x)
    (by omega) hleg hpeak hfirst
  have h2 := gameF_le_lower_suffix (n := n) (S := S) (a := a) (x := x)
    hx hleg hex hfirst hpk
  have h3 := gameF_le_upper_of_peak hx hr hleg hex hupk
  have hsum := length_cut3 x a s
  omega

theorem gameF_recursion_ge_peak {n S a x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hopt : s.length ≤ gameF n (S + 1))
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x)
    (hupk : maxOnes (List.replicate (n - (x + 1)) false) (shiftAbove x s) ≤ S)
    (hpk : maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S) :
    gameF (x + 1) (S + 1) + gameF (x + 1) S + gameF (n - (x + 1)) S
      ≤ gameF n (S + 1) :=
  Nat.le_trans
    (three_way_sum_le_peak hx hr hleg hex hpeak hfirst hupk hpk) hopt

end RevPebbling.CutUpperFix
