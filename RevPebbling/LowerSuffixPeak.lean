import RevPebbling.CutFull

namespace RevPebbling.LowerSuffixPeak

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.CutFull

theorem hpk_of_upper_nonempty {n S a x : Nat} {s : List Nat}
    (hpeak : maxOnes (emptyBoard n) s ≤ S + 1)
    (hlow : (execB (emptyBoard n) (s.take a)).take (x + 1) = doneBoard (x + 1))
    (hup : ∀ k, 1 ≤ ones ((execB (emptyBoard n) (s.take (a + k))).drop (x + 1))) :
    maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S := by
  refine maxOnes_le_of_prefixes _ _ _ ?_
  intro j
  obtain ⟨k, hk⟩ := filter_take_surj (fun i => decide (i < x + 1)) (s.drop a) j
  have hkB : (keepBelow (x + 1) (s.drop a)).take j
      = keepBelow (x + 1) ((s.drop a).take k) := hk
  rw [hkB, ← hlow, ← execB_keepBelow]
  have hcat : execB (execB (emptyBoard n) (s.take a)) ((s.drop a).take k)
      = execB (emptyBoard n) (s.take (a + k)) := by
    rw [← exec_append, List.take_add]
  rw [hcat]
  have h1 := ones_take_drop (execB (emptyBoard n) (s.take (a + k))) (x + 1)
  have h2 : ones (execB (emptyBoard n) (s.take (a + k))) ≤ S + 1 :=
    Nat.le_trans (ones_prefix_le_maxOnes s _ (a + k)) hpeak
  have h3 := hup k
  omega

def example_play : List Nat := [0, 1, 2, 0, 3, 2, 0, 1, 0]

theorem example_play_legal : legalB (emptyBoard 4) example_play = true := by decide

theorem example_play_reaches :
    execB (emptyBoard 4) example_play = doneBoard 4 := by decide

theorem example_play_peak : maxOnes (emptyBoard 4) example_play = 2 + 1 := by decide

theorem example_play_cut : cutFull 4 2 example_play = 1 := by decide

theorem hpk_holds_on_example :
    ∀ a, a ≤ example_play.length →
      firstOn (execB (emptyBoard 4) (example_play.take a)) = some 1 →
      maxOnes (doneBoard 2) (keepBelow 2 (example_play.drop a)) ≤ 2 := by
  decide

end RevPebbling.LowerSuffixPeak
