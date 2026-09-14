import RevPebbling.CutOptimal
import RevPebbling.PeakRestriction

namespace RevPebbling.CutUpper

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.LiftAbove
open RevPebbling.GameCost RevPebbling.CutOptimal RevPebbling.PeakRestriction

theorem nth_doneBoard (m i : Nat) (hm : 1 ≤ m) :
    nth (doneBoard m) i = decide (i = m - 1) := by
  by_cases h : i = m - 1
  · subst h
    show nth ((emptyBoard m).set (m - 1) true) (m - 1) = _
    rw [nth_set_eq _ _ _ (by rw [emptyBoard_length]; omega)]
    simp
  · show nth ((emptyBoard m).set (m - 1) true) i = _
    rw [nth_set_ne _ _ _ _ (by omega : m - 1 ≠ i)]
    show nth (List.replicate m false) i = _
    rw [nth_replicate]
    simp [h]

theorem doneBoard_drop {n x : Nat} (hx : x + 1 < n) :
    (doneBoard n).drop (x + 1) = doneBoard (n - (x + 1)) := by
  refine board_ext ?_ ?_
  · rw [List.length_drop, doneBoard_length', doneBoard_length']
  · intro i
    rw [nth_drop_add, nth_doneBoard n (i + (x + 1)) (by omega),
        nth_doneBoard (n - (x + 1)) i (by omega)]
    have hiff : (i + (x + 1) = n - 1) ↔ (i = n - (x + 1) - 1) := by omega
    simp [hiff]

theorem gameF_le_upper {n S x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpk : maxOnes (emptyBoard n) s ≤ S + 1)
    (hdom : ∀ k w, firstOn (execB (emptyBoard n) (s.take k)) = some w → w ≤ x) :
    gameF (n - (x + 1)) S ≤ (shiftAbove x s).length := by
  have hdrop : (emptyBoard n).drop (x + 1) = emptyBoard (n - (x + 1)) := by
    show (List.replicate n false).drop (x + 1) = List.replicate (n - (x + 1)) false
    exact drop_replicate n (x + 1) false
  refine gameF_le ⟨shiftAbove x s, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
  ·                                                 
    intro j hj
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
  · exact maxOnes_shiftAbove_le hpk hdom

end RevPebbling.CutUpper
