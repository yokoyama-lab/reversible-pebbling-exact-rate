import RevPebbling.CutVocabulary
import RevPebbling.CutAccounting
import RevPebbling.OptimalNormal

namespace RevPebbling.CutPlays

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.CutVocabulary RevPebbling.CutAccounting

theorem maxOnes_keepBelow_le (x : Nat) (b : Board) (s : List Nat) :
    maxOnes (b.take x) (keepBelow x s) ≤ maxOnes b s := by
  refine maxOnes_le_of_prefixes _ _ _ ?_
  intro j
  obtain ⟨k, hk⟩ := filter_take_surj (fun i => decide (i < x)) s j
  have hkB : (keepBelow x s).take j = keepBelow x (s.take k) := hk
  rw [hkB, ← execB_keepBelow]
  have h1 := ones_take_drop (execB b (s.take k)) x
  have h2 := ones_prefix_le_maxOnes s b k
  omega

theorem cut_at_time {n S a : Nat} {s : List Nat}
    (hleg : legalB (emptyBoard n) s = true)
    (hpk : maxOnes (emptyBoard n) (s.take a) ≤ S + 1) :
    legalB ((emptyBoard n).take (cutAt n s 0 a + 1))
        (keepBelow (cutAt n s 0 a + 1) (s.take a)) = true
    ∧ maxOnes ((emptyBoard n).take (cutAt n s 0 a + 1))
        (keepBelow (cutAt n s 0 a + 1) (s.take a)) ≤ S + 1
    ∧ legalB (List.replicate (n - (cutAt n s 0 a + 1)) false)
        (shiftAbove (cutAt n s 0 a) (s.take a)) = true
    ∧ maxOnes (List.replicate (n - (cutAt n s 0 a + 1)) false)
        (shiftAbove (cutAt n s 0 a) (s.take a)) ≤ S
    ∧ (keepBelow (cutAt n s 0 a + 1) (s.take a)).length
        + (shiftAbove (cutAt n s 0 a) (s.take a)).length = (s.take a).length := by
  have hlegA : legalB (emptyBoard n) (s.take a) = true := legal_take a hleg
  refine ⟨legalB_keepBelow _ _ _ hlegA, ?_, ?_,
    maxOnes_shiftAbove_cutAt hpk, ?_⟩
  · exact Nat.le_trans (maxOnes_keepBelow_le _ _ _) hpk
  · have h := legalB_shiftAbove (cutAt n s 0 a) (s.take a) _ hlegA
    rwa [show (emptyBoard n) = List.replicate n false from rfl, drop_replicate] at h
  · have h := length_cut (cutAt n s 0 a) (s.take a)
    omega

theorem cut_three_way {n a : Nat} (s : List Nat) :
    (keepBelow (cutAt n s 0 a + 1) (s.take a)).length
      + (keepBelow (cutAt n s 0 a + 1) (s.drop a)).length
      + (shiftAbove (cutAt n s 0 a) s).length = s.length :=
  length_cut3 (cutAt n s 0 a) a s

end RevPebbling.CutPlays
