namespace RevPebbling.IntRoot

def irootAux (r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if (fuel + 1) ^ r ≤ n then fuel + 1 else irootAux r fuel n

def iroot (r n : Nat) : Nat := irootAux r n n

theorem irootAux_pow_le (r n : Nat) (hr : 0 < r) :
    ∀ fuel, irootAux r fuel n ^ r ≤ n
  | 0 => by
      show (0:Nat) ^ r ≤ n
      rw [Nat.zero_pow (by omega)]
      exact Nat.zero_le n
  | fuel + 1 => by
      unfold irootAux
      by_cases h : (fuel + 1) ^ r ≤ n
      · simp [h]
      · simp only [h, if_false]; exact irootAux_pow_le r n hr fuel

theorem irootAux_max (r n k : Nat) (hk : k ^ r ≤ n) :
    ∀ fuel, k ≤ fuel → k ≤ irootAux r fuel n
  | 0, hf => by omega
  | fuel + 1, hf => by
      unfold irootAux
      by_cases h : (fuel + 1) ^ r ≤ n
      · simp [h]; omega
      · simp only [h, if_false]
        rcases Nat.lt_or_ge k (fuel + 1) with hlt | hge
        · exact irootAux_max r n k hk fuel (by omega)
        · exact absurd (Nat.le_trans (Nat.pow_le_pow_left hge r) hk) h

theorem iroot_pow_le (r n : Nat) (hr : 0 < r) : iroot r n ^ r ≤ n :=
  irootAux_pow_le r n hr n

theorem le_iroot (r n k : Nat) (hr : 0 < r) (hk : k ^ r ≤ n) : k ≤ iroot r n := by
  have hkn : k ≤ n := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · omega
    · have h1 : k ^ 1 ≤ k ^ r := Nat.pow_le_pow_right hpos hr
      simp only [Nat.pow_one] at h1
      omega
  exact irootAux_max r n k hk n hkn

theorem lt_succ_iroot (r n : Nat) (hr : 0 < r) : n < (iroot r n + 1) ^ r := by
  rcases Nat.lt_or_ge n ((iroot r n + 1) ^ r) with h | h
  · exact h
  · have := le_iroot r n (iroot r n + 1) hr h
    omega

theorem lt_of_pow_lt_pow {a b r : Nat} (h : a ^ r < b ^ r) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · exact absurd (Nat.pow_le_pow_left hge r) (by omega)

end RevPebbling.IntRoot
