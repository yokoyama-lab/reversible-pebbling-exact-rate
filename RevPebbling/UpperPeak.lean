import RevPebbling.CutUpperFix

namespace RevPebbling.UpperPeak

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.GameCost RevPebbling.CutUpperFix

theorem upper_peak_le {n S x : Nat} {s : List Nat}
    (hpeak : maxOnes (List.replicate n false) s ≤ S + 1)
    (hfull : ∀ k, ones (cfg n s k) = S + 1 →
      1 ≤ ones ((cfg n s k).take (x + 1))) :
    maxOnes (List.replicate (n - (x + 1)) false) (shiftAbove x s) ≤ S := by
  refine maxOnes_le_of_prefixes _ _ _ ?_
  intro j
  obtain ⟨k, hk⟩ := filter_take_surj (fun i => decide (x < i)) s j
  have hsj : (shiftAbove x s).take j = shiftAbove x (s.take k) := by
    unfold shiftAbove
    rw [← List.map_take, hk]
  rw [hsj, ← drop_replicate n (x + 1) false, ← execB_shiftAbove]
  show ones ((cfg n s k).drop (x + 1)) ≤ S
  have h1 := ones_take_drop (cfg n s k) (x + 1)
  have h2 : ones (cfg n s k) ≤ S + 1 :=
    Nat.le_trans (ones_prefix_le_maxOnes s _ k) hpeak
  by_cases hc : ones (cfg n s k) = S + 1
  · have := hfull k hc
    omega
  · omega

theorem final_not_full {n S : Nat} {s : List Nat} (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hex : execB (emptyBoard n) s = doneBoard n) :
    ¬ (ones (cfg n s s.length) = S + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have hcfg : cfg (j + 1) s s.length = doneBoard (j + 1) := by
    show execB (List.replicate (j + 1) false) (s.take s.length) = _
    rw [List.take_of_length_le (Nat.le_refl _)]
    exact hex
  rw [hcfg, ones_doneBoard j]
  omega

theorem gameF_le_upper_of_full {n S x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hfull : ∀ k, ones (cfg n s k) = S + 1 →
      1 ≤ ones ((cfg n s k).take (x + 1))) :
    gameF (n - (x + 1)) S ≤ (shiftAbove x s).length :=
  gameF_le_upper_of_peak hx hr hleg hex (upper_peak_le hpeak hfull)

theorem three_way_sum_le_of_full {n S a x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x)
    (hfull : ∀ k, ones (cfg n s k) = S + 1 →
      1 ≤ ones ((cfg n s k).take (x + 1)))
    (hpk : maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S) :
    gameF (x + 1) (S + 1) + gameF (x + 1) S + gameF (n - (x + 1)) S
      ≤ s.length :=
  three_way_sum_le_peak hx hr hleg hex hpeak hfirst (upper_peak_le hpeak hfull) hpk

end RevPebbling.UpperPeak
