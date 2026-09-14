import RevPebbling.GameLinearLower
import RevPebbling.ReachLimit

namespace RevPebbling.GameStructure

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.GameCost RevPebbling.GameLinearLower
open RevPebbling.ReachLimit

theorem reachIn_mono_space {n p p' t : Nat} (h : p ≤ p') (hr : ReachIn n p t) :
    ReachIn n p' t := by
  obtain ⟨s, hlen, hrange, hleg, hex, hpk⟩ := hr
  exact ⟨s, hlen, hrange, hleg, hex, Nat.le_trans hpk h⟩

theorem gameF_antitone_space {n p p' : Nat} (h : p ≤ p')
    (hne : ∃ t, ReachIn n p t) : gameF n p' ≤ gameF n p :=
  gameF_le (reachIn_mono_space h (reachIn_gameF hne))

theorem gameF_antitone_space_of_reach {n p p' : Nat} (hn : 1 ≤ n)
    (hp2 : 2 ≤ p) (hp : p ≤ p') (hreach : n ≤ 2 ^ (p - 1)) :
    gameF n p' ≤ gameF n p := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 2 := ⟨p - 2, by omega⟩
  exact gameF_antitone_space hp ((reachIn_iff n s hn).mpr (by simpa using hreach))

theorem length_filter_even (s : List Nat) : ∀ m,
    (∀ i, i < m → s.count i % 2 = 0) →
      (s.filter (fun i => decide (i < m))).length % 2 = 0
  | 0, _ => by simp
  | m + 1, h => by
      rw [length_filter_succ m s]
      have ih := length_filter_even s m (fun i hi => h i (by omega))
      have hm := h m (by omega)
      omega

theorem length_odd_of_reach {n : Nat} (hn : 1 ≤ n) {s : List Nat}
    (hr : ∀ i ∈ s, i < n) (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n) :
    s.length % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdb : doneBoard (m + 1) = (emptyBoard (m + 1)).set m true := rfl
  have hlen : ∀ i, i < m + 1 → i < (emptyBoard (m + 1)).length := by
    intro i hi; rw [emptyBoard_length]; exact hi

  have htop : s.count m % 2 = 1 := by
    have hp := nth_execB_parity s (emptyBoard (m + 1)) m (hlen m (by omega))
    rw [hex, hdb, nth_set_eq _ _ _ (hlen m (by omega))] at hp
    simp only [nth_emptyBoard] at hp
    by_cases hc : s.count m % 2 = 1
    · exact hc
    · rw [if_neg hc] at hp
      exact absurd hp (by simp)

  have hlow : ∀ i, i < m → s.count i % 2 = 0 := by
    intro i hi
    have hp := nth_execB_parity s (emptyBoard (m + 1)) i (hlen i (by omega))
    rw [hex, hdb, nth_set_ne _ _ _ _ (by omega : m ≠ i)] at hp
    simp only [nth_emptyBoard] at hp
    by_cases hc : s.count i % 2 = 1
    · rw [if_pos hc] at hp
      exact absurd hp (by simp)
    · omega

  have hself : s.filter (fun i => decide (i < m + 1)) = s :=
    List.filter_eq_self.mpr (fun i hi => by simpa using hr i hi)
  have hsplit := length_filter_succ m s
  rw [hself] at hsplit
  have heven := length_filter_even s m hlow
  omega

theorem gameF_odd {n S : Nat} (hn : 1 ≤ n) (hne : ∃ t, ReachIn n S t) :
    gameF n S % 2 = 1 := by
  obtain ⟨s, hlen, hr, hleg, hex, hpk⟩ := reachIn_gameF hne

  have hle : gameF n S ≤ s.length :=
    gameF_le ⟨s, Nat.le_refl _, hr, hleg, hex, hpk⟩
  have hodd := length_odd_of_reach hn hr hleg hex
  omega

end RevPebbling.GameStructure
