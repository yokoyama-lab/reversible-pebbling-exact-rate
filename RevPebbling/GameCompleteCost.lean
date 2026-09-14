import RevPebbling.CompleteReach

namespace RevPebbling.GameCompleteCost

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.GameCost RevPebbling.CompleteCost RevPebbling.CompleteReach

def CompleteInAt (n p t : Nat) : Prop :=
  ∃ s : List Nat, s.length ≤ t ∧ (∀ i ∈ s, i < n) ∧
    legalB (emptyBoard n) s = true ∧
    execB (emptyBoard n) s = emptyBoard n ∧
    maxOnes (emptyBoard n) s ≤ p ∧
    everOn (emptyBoard n) s (n - 1)

theorem completeIn_iff_exists (n p : Nat) :
    CompleteIn n p ↔ ∃ t, CompleteInAt n p t := by
  constructor
  · rintro ⟨s, hr, hleg, hex, hpk, htop⟩
    exact ⟨s.length, s, Nat.le_refl _, hr, hleg, hex, hpk, htop⟩
  · rintro ⟨t, s, _, hr, hleg, hex, hpk, htop⟩
    exact ⟨s, hr, hleg, hex, hpk, htop⟩

noncomputable def gameT (n p : Nat) : Nat := sInf {t | CompleteInAt n p t}

theorem gameT_le {n p t : Nat} (h : CompleteInAt n p t) : gameT n p ≤ t :=
  Nat.sInf_le h

theorem completeInAt_gameT {n p : Nat} (h : CompleteIn n p) :
    CompleteInAt n p (gameT n p) :=
  Nat.sInf_mem ((completeIn_iff_exists n p).mp h)

theorem gameT_feasible_iff (n p : Nat) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (∃ t, CompleteInAt n p t) ↔ n ≤ 2 ^ p - 1 :=
  (completeIn_iff_exists n p).symm.trans (completeIn_iff n p hn hp)

theorem two_mul_le_gameT {n p : Nat} (hn : 1 ≤ n) (h : CompleteIn n p) :
    2 * n ≤ gameT n p := by
  obtain ⟨s, hlen, hr, hleg, hex, _, htop⟩ := completeInAt_gameT h
  exact Nat.le_trans (two_mul_le_length_of_complete hn hr hleg hex htop) hlen

theorem gameT_even {n p : Nat} (h : CompleteIn n p) : gameT n p % 2 = 0 := by
  obtain ⟨s, hlen, hr, hleg, hex, hpk, htop⟩ := completeInAt_gameT h
  have hle : gameT n p ≤ s.length :=
    gameT_le ⟨s, Nat.le_refl _, hr, hleg, hex, hpk, htop⟩
  have heven := length_even_of_complete hr hex
  omega

theorem gameT_linear {n p : Nat} (hn : 1 ≤ n) (hp : n ≤ p) :
    gameT n p = 2 * n := by
  obtain ⟨hleg, hex, hpk, hlen, hcov⟩ := complete_walk n
  have hrange : ∀ i ∈ List.range n ++ (List.range n).reverse, i < n := by
    intro i hi
    rcases List.mem_append.mp hi with h | h
    · simpa using List.mem_range.mp h
    · simpa using List.mem_range.mp (List.mem_reverse.mp h)
  have hcomplete : CompleteIn n p :=
    ⟨_, hrange, hleg, hex, Nat.le_trans hpk hp, hcov (n - 1) (by omega)⟩
  refine Nat.le_antisymm ?_ (two_mul_le_gameT hn hcomplete)
  refine gameT_le ⟨_, Nat.le_of_eq hlen, hrange, hleg, hex,
    Nat.le_trans hpk hp, hcov (n - 1) (by omega)⟩

theorem gameT_le_two_mul_gameF {n p : Nat} (hn : 1 ≤ n)
    (hne : ∃ t, ReachIn n p t) : gameT n p ≤ 2 * gameF n p := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s, hlen, hr, hleg, hex, hpk⟩ := reachIn_gameF hne
  have hend : nth (execB (emptyBoard (j + 1)) s) j = true := by
    rw [hex]; exact ReachLimit.nth_doneBoard_self j
  obtain ⟨h1, h2, h3, h4⟩ := roundtrip_complete (j + 1) s j hleg hend
  refine gameT_le ⟨s ++ s.reverse, ?_, ?_, h1, h2, ?_, ?_⟩
  · simp only [List.length_append, List.length_reverse]
    omega
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hr i hi
    · exact hr i (by simpa using hi)
  · show maxOnes (List.replicate (j + 1) false) (s ++ s.reverse) ≤ p
    rw [h3]; exact hpk
  · show everOn (List.replicate (j + 1) false) (s ++ s.reverse) j
    exact h4 j (Nat.le_refl _)

theorem gameT_antitone_space {n p p' : Nat} (h : p ≤ p') (hc : CompleteIn n p) :
    gameT n p' ≤ gameT n p := by
  obtain ⟨s, hlen, hr, hleg, hex, hpk, htop⟩ := completeInAt_gameT hc
  exact gameT_le ⟨s, hlen, hr, hleg, hex, Nat.le_trans hpk h, htop⟩

end RevPebbling.GameCompleteCost
