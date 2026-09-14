import RevPebbling.PebblingFoundations

namespace RevPebbling.PeakRestriction

open RevPebbling.PebblingFoundations

theorem cfg_take (n : Nat) (s : List Nat) (a k : Nat) :
    cfg n (s.take a) k = cfg n s (min k a) := by
  unfold cfg
  rw [List.take_take]

theorem maxOnes_shiftAbove_le {n x P : Nat} {s : List Nat}
    (hpeak : maxOnes (List.replicate n false) s ≤ P + 1)
    (hlow : ∀ k w, firstOn (cfg n s k) = some w → w ≤ x) :
    maxOnes (List.replicate (n - (x + 1)) false) (shiftAbove x s) ≤ P := by
  have hpre : ∀ j, ones (execB (List.replicate (n - (x + 1)) false)
      ((shiftAbove x s).take j)) ≤ P := by
    intro j
    obtain ⟨k, hk⟩ := filter_take_surj (fun i => decide (x < i)) s j
    have hsj : (shiftAbove x s).take j = shiftAbove x (s.take k) := by
      unfold shiftAbove
      rw [← List.map_take, hk]
    rw [hsj, ← drop_replicate n (x + 1) false, ← execB_shiftAbove]
    cases hf : firstOn (cfg n s k) with
    | none =>

        have hz := ones_zero_of_firstOn_none _ hf
        have := ones_take_drop (cfg n s k) (x + 1)
        show ones ((cfg n s k).drop (x + 1)) ≤ P
        omega
    | some w =>

        obtain ⟨hon, _⟩ := firstOn_spec _ w hf
        have hwx : w ≤ x := hlow k w hf
        have htk : nth ((cfg n s k).take (x + 1)) w = true := by
          rw [nth_take _ _ _ (by omega)]
          exact hon
        have h1 := ones_pos_of_nth htk
        have h2 := ones_take_drop (cfg n s k) (x + 1)
        have h3 : ones (cfg n s k) ≤ P + 1 :=
          Nat.le_trans (ones_prefix_le_maxOnes s _ k) hpeak
        show ones ((cfg n s k).drop (x + 1)) ≤ P
        omega
  exact maxOnes_le_of_prefixes _ _ P hpre

theorem maxOnes_shiftAbove_le_window {n x P a : Nat} {s : List Nat}
    (hpeak : maxOnes (List.replicate n false) (s.take a) ≤ P + 1)
    (hlow : ∀ k w, k ≤ a → firstOn (cfg n s k) = some w → w ≤ x) :
    maxOnes (List.replicate (n - (x + 1)) false)
      (shiftAbove x (s.take a)) ≤ P := by
  refine maxOnes_shiftAbove_le hpeak ?_
  intro k w hf
  rw [cfg_take] at hf
  exact hlow (min k a) w (Nat.min_le_right _ _) hf

theorem maxOnes_shiftAbove_midX {n P : Nat} {s : List Nat}
    (hpeak : maxOnes (List.replicate n false) s ≤ P + 1) :
    maxOnes (List.replicate (n - (midX n s + 1)) false)
      (shiftAbove (midX n s) s) ≤ P := by
  refine maxOnes_shiftAbove_le hpeak ?_
  intro k w hf
  have := midX_ge n s k
  rw [hf] at this
  simpa using this

end RevPebbling.PeakRestriction
