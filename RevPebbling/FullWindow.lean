import RevPebbling.UpperPeak
import RevPebbling.CutVocabulary

namespace RevPebbling.FullWindow

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.CutVocabulary

theorem hfull_fails :
    ∃ (n S x : Nat) (s : List Nat),
      legalB (emptyBoard n) s = true ∧
      maxOnes (emptyBoard n) s ≤ S + 1 ∧
      ¬ (∀ k, ones (cfg n s k) = S + 1 →
          1 ≤ ones ((cfg n s k).take (x + 1))) := by
  refine ⟨4, 1, 0, [0, 1, 0, 2], by decide, by decide, ?_⟩
  intro h
  have hk := h 4 (by decide)
  revert hk
  decide

theorem exists_firstOn_of_ones_pos {b : Board} (h : 1 ≤ ones b) :
    ∃ w, firstOn b = some w := by
  cases hf : firstOn b with
  | none =>
      exfalso
      have := ones_zero_of_firstOn_none b hf
      omega
  | some w => exact ⟨w, rfl⟩

theorem ones_take_pos_of_le {b : Board} {w x : Nat}
    (hw : w ≤ x) (hon : nth b w = true) : 1 ≤ ones (b.take (x + 1)) := by
  have htk : nth (b.take (x + 1)) w = true := by
    rw [nth_take _ _ _ (by omega)]
    exact hon
  exact ones_pos_of_nth htk

theorem hfull_in_window {n S a b : Nat} {s : List Nat} :
    ∀ k, a ≤ k → k ≤ b → ones (cfg n s k) = S + 1 →
      1 ≤ ones ((cfg n s k).take (cutAt n s a b + 1)) := by
  intro k hka hkb hones
  obtain ⟨w, hw⟩ := exists_firstOn_of_ones_pos (b := cfg n s k) (by omega)
  obtain ⟨hon, _⟩ := firstOn_spec _ w hw
  exact ones_take_pos_of_le (cutAt_dominates k w hka hkb hw) hon

theorem hfull_of_full_in_window {n S a b : Nat} {s : List Nat}
    (hwin : ∀ k, ones (cfg n s k) = S + 1 → a ≤ k ∧ k ≤ b) :
    ∀ k, ones (cfg n s k) = S + 1 →
      1 ≤ ones ((cfg n s k).take (cutAt n s a b + 1)) := by
  intro k hones
  obtain ⟨hka, hkb⟩ := hwin k hones
  exact hfull_in_window k hka hkb hones

end RevPebbling.FullWindow
