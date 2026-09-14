import RevPebbling.CutPlays
import RevPebbling.GameCost

namespace RevPebbling.CutOptimal

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.GameCost RevPebbling.CutPlays

theorem board_ext {b c : Board} (hlen : b.length = c.length)
    (h : ∀ i, nth b i = nth c i) : b = c := by
  refine List.ext_getElem hlen ?_
  intro i h1 h2
  have hi := h i
  rw [nth, nth, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at hi
  simpa using hi

@[simp] theorem doneBoard_length' (m : Nat) : (doneBoard m).length = m := by
  simp [doneBoard, emptyBoard]

theorem lower_cfg_eq_doneBoard {n a x : Nat} {s : List Nat} (hx : x < n)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x) :
    (execB (emptyBoard n) (s.take a)).take (x + 1) = doneBoard (x + 1) := by
  obtain ⟨hon, hlow⟩ := firstOn_spec _ x hfirst
  have hclen : (execB (emptyBoard n) (s.take a)).length = n := by
    rw [CutVocabulary.execB_length]; simp
  refine board_ext ?_ ?_
  · rw [List.length_take, hclen, doneBoard_length']
    omega
  · intro i
    rcases Nat.lt_or_ge i (x + 1) with hi | hi
    · rw [nth_take _ _ _ hi]
      rcases Nat.lt_or_ge i x with hix | hix
      · rw [hlow i hix]
        show false = nth ((emptyBoard (x + 1)).set x true) i
        rw [nth_set_ne _ _ _ _ (by omega : x ≠ i)]
        exact (nth_replicate _ i).symm
      · have hxi : i = x := by omega
        subst hxi
        rw [hon]
        show true = nth ((emptyBoard (i + 1)).set i true) i
        rw [nth_set_eq _ _ _ (by simp)]
    · rw [nth_ge_length _ _ (by rw [List.length_take, hclen]; omega),
          nth_ge_length _ _ (by rw [doneBoard_length']; omega)]

theorem gameF_le_lower_prefix {n S a x : Nat} {s : List Nat} (hx : x < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hpk : maxOnes (emptyBoard n) s ≤ S)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x) :
    gameF (x + 1) S ≤ (keepBelow (x + 1) (s.take a)).length := by
  have hlegA : legalB (emptyBoard n) (s.take a) = true := legal_take a hleg
  have htake : (emptyBoard n).take (x + 1) = emptyBoard (x + 1) := by
    show (List.replicate n false).take (x + 1) = List.replicate (x + 1) false
    rw [List.take_replicate, Nat.min_eq_left (by omega)]
  refine gameF_le ⟨keepBelow (x + 1) (s.take a), Nat.le_refl _, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := List.of_mem_filter hi
    simpa using this
  · have h := legalB_keepBelow (x + 1) (s.take a) (emptyBoard n) hlegA
    rwa [htake] at h
  · have h := execB_keepBelow (x + 1) (s.take a) (emptyBoard n)
    rw [htake] at h
    rw [← h]
    exact lower_cfg_eq_doneBoard hx hfirst
  · have h := maxOnes_keepBelow_le (x + 1) (emptyBoard n) (s.take a)
    rw [htake] at h
    have h2 := maxOnes_take_le (emptyBoard n) s a
    omega

end RevPebbling.CutOptimal
