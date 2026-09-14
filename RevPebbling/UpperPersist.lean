import RevPebbling.LowerSuffixPeak
import RevPebbling.CutOptimal

namespace RevPebbling.UpperPersist

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.GameCost RevPebbling.CutOptimal
open RevPebbling.CutAccounting RevPebbling.LowerSuffixPeak

theorem eq_emptyBoard_of_ones_zero : ∀ (c : Board), ones c = 0 →
    c = emptyBoard c.length
  | [], _ => rfl
  | a :: t, h => by
      cases a with
      | true => simp [ones] at h
      | false =>
          have ht : ones t = 0 := by simpa [ones] using h
          have := eq_emptyBoard_of_ones_zero t ht
          show false :: t = emptyBoard (t.length + 1)
          rw [show emptyBoard (t.length + 1) = false :: emptyBoard t.length from rfl,
              ← this]

theorem keepBelow_lt {x : Nat} {t : List Nat} {i : Nat}
    (h : i ∈ keepBelow (x + 1) t) : i < x + 1 := by
  have := List.of_mem_filter h
  simpa using this

theorem exec_keepBelow_prefix {n x q : Nat} {s : List Nat}
    (hx : x + 1 ≤ n)
    (hup : ones ((execB (emptyBoard n) (s.take q)).drop (x + 1)) = 0) :
    execB (emptyBoard n) (keepBelow (x + 1) (s.take q))
      = execB (emptyBoard n) (s.take q) := by
  have hlen : (emptyBoard (x + 1)).length = x + 1 := by simp
  have hrange : ∀ i ∈ keepBelow (x + 1) (s.take q), i < (emptyBoard (x + 1)).length := by
    intro i hi; rw [hlen]; exact keepBelow_lt hi
  have hsplit : emptyBoard n = emptyBoard (x + 1) ++ emptyBoard (n - (x + 1)) := by
    rw [← emptyBoard_split]
    congr 1
    omega

  have hlow : execB (emptyBoard (x + 1)) (keepBelow (x + 1) (s.take q))
      = (execB (emptyBoard n) (s.take q)).take (x + 1) := by
    have h := execB_keepBelow (x + 1) (s.take q) (emptyBoard n)
    have ht : (emptyBoard n).take (x + 1) = emptyBoard (x + 1) := by
      show (List.replicate n false).take (x + 1) = List.replicate (x + 1) false
      rw [List.take_replicate, Nat.min_eq_left hx]
    rw [ht] at h
    exact h.symm

  have hclen : (execB (emptyBoard n) (s.take q)).length = n := by
    rw [CutVocabulary.execB_length]; simp
  have hdrop : (execB (emptyBoard n) (s.take q)).drop (x + 1)
      = emptyBoard (n - (x + 1)) := by
    have h := eq_emptyBoard_of_ones_zero _ hup
    rw [List.length_drop, hclen] at h
    exact h
  calc execB (emptyBoard n) (keepBelow (x + 1) (s.take q))
      = execB (emptyBoard (x + 1)) (keepBelow (x + 1) (s.take q))
          ++ emptyBoard (n - (x + 1)) := by
        rw [hsplit, execB_pad _ _ _ hrange]
    _ = (execB (emptyBoard n) (s.take q)).take (x + 1)
          ++ (execB (emptyBoard n) (s.take q)).drop (x + 1) := by
        rw [hlow, hdrop]
    _ = execB (emptyBoard n) (s.take q) := List.take_append_drop _ _

theorem upper_nonempty_of_optimal {n S x q : Nat} {s : List Nat}
    (hx : x + 1 ≤ n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpeak : maxOnes (emptyBoard n) s ≤ S)
    (hopt : s.length ≤ gameF n S)
    (hmove : shiftAbove x (s.take q) ≠ []) :
    1 ≤ ones ((execB (emptyBoard n) (s.take q)).drop (x + 1)) := by
  by_contra hc
  have hup : ones ((execB (emptyBoard n) (s.take q)).drop (x + 1)) = 0 := by omega

  have hcfg := exec_keepBelow_prefix (n := n) (x := x) (q := q) (s := s) hx hup
  have hsplit : emptyBoard n = emptyBoard (x + 1) ++ emptyBoard (n - (x + 1)) := by
    rw [← emptyBoard_split]; congr 1; omega
  have hlen1 : (emptyBoard (x + 1)).length = x + 1 := by simp
  have hrange : ∀ i ∈ keepBelow (x + 1) (s.take q), i < (emptyBoard (x + 1)).length := by
    intro i hi; rw [hlen1]; exact keepBelow_lt hi

  have hlegPre : legalB (emptyBoard n) (keepBelow (x + 1) (s.take q)) = true := by
    have hb := legalB_keepBelow (x + 1) (s.take q) (emptyBoard n) (legal_take q hleg)
    have ht : (emptyBoard n).take (x + 1) = emptyBoard (x + 1) := by
      show (List.replicate n false).take (x + 1) = List.replicate (x + 1) false
      rw [List.take_replicate, Nat.min_eq_left hx]
    rw [ht] at hb
    rw [hsplit, legalB_pad _ _ _ hrange]
    exact hb

  have hlegSuf : legalB (execB (emptyBoard n) (s.take q)) (s.drop q) = true := by
    have h := hleg
    rw [← List.take_append_drop q s, legal_append, Bool.and_eq_true] at h
    exact h.2
  set t := keepBelow (x + 1) (s.take q) ++ s.drop q with ht
  have hlegT : legalB (emptyBoard n) t = true := by
    rw [ht, legal_append, hlegPre, hcfg, hlegSuf]
    simp
  have hexT : execB (emptyBoard n) t = doneBoard n := by
    rw [ht, exec_append, hcfg, ← exec_append, List.take_append_drop]
    exact hex
  have hrT : ∀ i ∈ t, i < n := by
    intro i hi
    rw [ht] at hi
    rcases List.mem_append.mp hi with h | h
    · have := keepBelow_lt h; omega
    · exact hr i (List.mem_of_mem_drop h)

  have hpkT : maxOnes (emptyBoard n) t ≤ S := by
    rw [ht, maxOnes_append, hcfg]
    have h1 : maxOnes (emptyBoard n) (keepBelow (x + 1) (s.take q)) ≤ S := by
      rw [hsplit, maxOnes_pad _ _ _ hrange]
      have hkb := CutPlays.maxOnes_keepBelow_le (x + 1) (emptyBoard n) (s.take q)
      have ht' : (emptyBoard n).take (x + 1) = emptyBoard (x + 1) := by
        show (List.replicate n false).take (x + 1) = List.replicate (x + 1) false
        rw [List.take_replicate, Nat.min_eq_left hx]
      rw [ht'] at hkb
      have h2 := maxOnes_take_le (emptyBoard n) s q
      have h3 : ones (emptyBoard (n - (x + 1))) = 0 := ones_emptyBoard _
      omega
    have h2 : maxOnes (execB (emptyBoard n) (s.take q)) (s.drop q) ≤ S := by
      have h := maxOnes_append (emptyBoard n) (s.take q) (s.drop q)
      rw [List.take_append_drop] at h
      omega
    omega

  have hcut := length_cut x (s.take q)
  have hpos : 0 < (shiftAbove x (s.take q)).length := by
    cases hsa : shiftAbove x (s.take q) with
    | nil => exact absurd hsa hmove
    | cons a l => simp [hsa]
  have hlenT : t.length < s.length := by
    have hq : (s.take q).length + (s.drop q).length = s.length := by
      rw [← List.length_append, List.take_append_drop]
    rw [ht, List.length_append]
    omega
  have := gameF_le (n := n) (S := S) ⟨t, Nat.le_refl _, hrT, hlegT, hexT, hpkT⟩
  omega

end RevPebbling.UpperPersist
