import RevPebbling.CountRecursion
import Mathlib.Data.Nat.Init
import Mathlib.Order.MinMax

namespace RevPebbling.Subsolution

open RevPebbling.CountRecursion

theorem subsolution_le_of_step {C Psi : Nat → Nat → Nat} {S₀ : Nat}
    (hrec : ∀ s u w, 1 ≤ u + w →
      1 + C s (u + w) + min (C s u) (C (s + 1) w) ≤ C (s + 1) (u + w))
    (hbase : ∀ v, Psi S₀ v ≤ C S₀ v)
    (hone : ∀ s, S₀ ≤ s → Psi (s + 1) 1 ≤ 1 + Psi s 1)
    (hzeroP : ∀ s, S₀ ≤ s → Psi (s + 1) 0 ≤ C (s + 1) 0)
    (hstep : ∀ s, S₀ ≤ s → ∀ v, 2 ≤ v → ∃ u w, u + w = v ∧ 1 ≤ u ∧ 1 ≤ w ∧
      Psi (s + 1) v ≤ 1 + Psi s v + min (Psi s u) (Psi (s + 1) w)) :
    ∀ s, S₀ ≤ s → ∀ v, Psi s v ≤ C s v := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hbase
  | succ s hs ih =>

    intro v
    induction v using Nat.strong_induction_on with
    | _ v ihv =>
      match v with
      | 0 => exact hzeroP s hs
      | 1 =>

        have h := hrec s 1 0 (by omega)
        simp only [Nat.add_zero] at h
        have hmin0 : 0 ≤ min (C s 1) (C (s + 1) 0) := Nat.zero_le _
        have h1 : Psi s 1 ≤ C s 1 := ih 1
        have h2 : Psi (s + 1) 1 ≤ 1 + Psi s 1 := hone s hs
        omega
      | (n + 2) =>
        obtain ⟨u, w, huw, hu, hw, hstep'⟩ := hstep s hs (n + 2) (by omega)
        have hwlt : w < n + 2 := by omega
        have hPw : Psi (s + 1) w ≤ C (s + 1) w := ihv w hwlt
        have hPu : Psi s u ≤ C s u := ih u
        have hPv : Psi s (n + 2) ≤ C s (n + 2) := ih (n + 2)
        have hmin : min (Psi s u) (Psi (s + 1) w) ≤ min (C s u) (C (s + 1) w) :=
          min_le_min hPu hPw
        have hcnt := hrec s u w (by omega)
        rw [huw] at hcnt
        omega

theorem subsolution_le_count {Psi : Nat → Nat → Nat} {S₀ : Nat}
    (hbase : ∀ v, Psi S₀ v ≤ countLe (rowIter S₀) v)
    (hone : ∀ s, S₀ ≤ s → Psi (s + 1) 1 ≤ 1 + Psi s 1)
    (hzeroP : ∀ s, S₀ ≤ s → Psi (s + 1) 0 = 0)
    (hstep : ∀ s, S₀ ≤ s → ∀ v, 2 ≤ v → ∃ u w, u + w = v ∧ 1 ≤ u ∧ 1 ≤ w ∧
      Psi (s + 1) v ≤ 1 + Psi s v + min (Psi s u) (Psi (s + 1) w)) :
    ∀ s, S₀ ≤ s → ∀ v, Psi s v ≤ countLe (rowIter s) v := by
  refine subsolution_le_of_step (C := fun s v => countLe (rowIter s) v)
    (fun s u w h => count_recursion_split s u w h)
    hbase hone (fun s hs => by rw [hzeroP s hs]; exact Nat.zero_le _) hstep

end RevPebbling.Subsolution
