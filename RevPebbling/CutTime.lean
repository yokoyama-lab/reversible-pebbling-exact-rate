import RevPebbling.CutFull

namespace RevPebbling.CutTime

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.CutVocabulary RevPebbling.CutFull RevPebbling.FullWindow

theorem exists_full_time {n S : Nat} {s : List Nat}
    (h : maxOnes (emptyBoard n) s = S + 1) :
    ∃ k, k ≤ s.length ∧ ones (cfg n s k) = S + 1 := by
  by_contra hc
  push_neg at hc
  have hle : maxOnes (emptyBoard n) s ≤ S := by
    refine maxOnes_le_of_prefixes _ _ _ ?_
    intro j
    have hb : ones (cfg n s j) ≤ S + 1 := by
      rw [← h]; exact ones_prefix_le_maxOnes s _ j
    have hne := hc (min j s.length) (Nat.min_le_right _ _)
    rw [← cfg_clip] at hne
    show ones (cfg n s j) ≤ S
    omega
  omega

theorem cutFull_attained {n S : Nat} {s : List Nat}
    (hne : ∃ k, k ≤ s.length ∧ ones (cfg n s k) = S + 1) :
    ∃ a, ones (cfg n s a) = S + 1 ∧
      firstOn (cfg n s a) = some (cutFull n S s) := by
  obtain ⟨k₀, hk₀len, hk₀⟩ := hne
  rcases natMax_attained ((fullTimes n S s).map (loAt n s)) with h0 | hmem
  ·                                                                    
    have hcut : cutFull n S s = 0 := h0
    obtain ⟨w, hw⟩ := exists_firstOn_of_ones_pos (b := cfg n s k₀) (by omega)
    have hle := loAt_le_cutFull (S := S) hk₀
    unfold loAt at hle
    rw [hw] at hle
    simp only [Option.getD_some, hcut] at hle
    have hw0 : w = 0 := by omega
    refine ⟨k₀, hk₀, ?_⟩
    rw [hw, hcut, hw0]
  ·                                          
    obtain ⟨a, ha, hav⟩ := List.mem_map.mp hmem
    have hafull : ones (cfg n s a) = S + 1 := by
      have := (List.mem_filter.mp ha).2
      simpa using this
    obtain ⟨w, hw⟩ := exists_firstOn_of_ones_pos (b := cfg n s a) (by omega)
    refine ⟨a, hafull, ?_⟩
    unfold loAt at hav
    rw [hw] at hav
    simp only [Option.getD_some] at hav
    rw [hw]
    unfold cutFull loAt
    rw [hav]

theorem cut_time_exists {n S : Nat} {s : List Nat}
    (h : maxOnes (emptyBoard n) s = S + 1) :
    ∃ a, firstOn (execB (emptyBoard n) (s.take a)) = some (cutFull n S s) := by
  obtain ⟨a, _, ha⟩ := cutFull_attained (exists_full_time h)
  exact ⟨a, ha⟩

end RevPebbling.CutTime
