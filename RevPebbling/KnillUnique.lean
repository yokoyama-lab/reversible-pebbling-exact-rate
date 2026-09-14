import RevPebbling.DifferenceMergeProperty

namespace RevPebbling.KnillUnique

open RevPebbling.DifferenceMergeProperty

structure SolvesKnill (prev : List Nat) (G : Nat → Nat) : Prop where

  base : G 1 = 1

  le : ∀ k l, k ≤ prev.length → l ≤ prev.length →
    G (k + l + 2) ≤ G (l + 1) + Fpre prev (l + 1) + Fpre prev (k + 1)

  attain : ∀ n, 2 ≤ n → n ≤ 2 * prev.length + 2 →
    ∃ k l, k + l + 2 = n ∧ k ≤ prev.length ∧ l ≤ prev.length ∧
      G n = G (l + 1) + Fpre prev (l + 1) + Fpre prev (k + 1)

theorem solves_unique {prev : List Nat} {G H : Nat → Nat}
    (hG : SolvesKnill prev G) (hH : SolvesKnill prev H) :
    ∀ n, 1 ≤ n → n ≤ 2 * prev.length + 2 → G n = H n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1 hN
    rcases Nat.lt_or_ge n 2 with hlt2 | hge2
    ·                                             
      have : n = 1 := by omega
      subst this
      rw [hG.base, hH.base]
    ·                                                           
      obtain ⟨k, l, hkl, hk, hl, hGn⟩ := hG.attain n hge2 hN
      obtain ⟨k', l', hkl', hk', hl', hHn⟩ := hH.attain n hge2 hN
      have e : G (l + 1) = H (l + 1) :=
        ih (l + 1) (by omega) (by omega) (by omega)
      have e' : G (l' + 1) = H (l' + 1) :=
        ih (l' + 1) (by omega) (by omega) (by omega)

      have hGle : G n ≤ H n := by
        have := hG.le k' l' hk' hl'
        rw [hkl'] at this
        rw [hHn, ← e']
        exact this

      have hHle : H n ≤ G n := by
        have := hH.le k l hk hl
        rw [hkl] at this
        rw [hGn, e]
        exact this
      omega

theorem gen_solvesKnill (prev : List Nat) (hprev : NDec prev)
    (hpos : ∀ q ∈ prev, 1 ≤ q) :
    SolvesKnill prev (Fpre (gen prev (2 * prev.length)).1) := by
  obtain ⟨hle, hattain⟩ := gen_satisfies_knill prev hprev hpos
  exact { base := by simp [Fpre], le := hle, attain := hattain }

theorem solves_eq_gen {prev : List Nat} (hprev : NDec prev)
    (hpos : ∀ q ∈ prev, 1 ≤ q) {G : Nat → Nat} (hG : SolvesKnill prev G) :
    ∀ n, 1 ≤ n → n ≤ 2 * prev.length + 2 →
      G n = Fpre (gen prev (2 * prev.length)).1 n :=
  solves_unique hG (gen_solvesKnill prev hprev hpos)

end RevPebbling.KnillUnique
