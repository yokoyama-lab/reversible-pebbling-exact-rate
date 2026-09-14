import RevPebbling.PeakRestriction

namespace RevPebbling.CutVocabulary

open RevPebbling.PebblingFoundations

theorem toggle_length (b : Board) (i : Nat) : (toggle b i).length = b.length := by
  simp [toggle]

theorem execB_length : ∀ (b : Board) (s : List Nat),
    (execB b s).length = b.length
  | _, [] => rfl
  | b, i :: rest => by
      show (execB (toggle b i) rest).length = b.length
      rw [execB_length (toggle b i) rest, toggle_length]

@[simp] theorem cfg_length (n : Nat) (s : List Nat) (k : Nat) :
    (cfg n s k).length = n := by
  unfold cfg
  rw [execB_length]
  simp

def loAt (n : Nat) (s : List Nat) (k : Nat) : Nat :=
  (firstOn (cfg n s k)).getD 0

def window (a b : Nat) : List Nat :=
  (List.range (b + 1 - a)).map (fun i => a + i)

def cutAt (n : Nat) (s : List Nat) (a b : Nat) : Nat :=
  natMax ((window a b).map (loAt n s))

def cutTime (n : Nat) (s : List Nat) (a b : Nat) : Nat :=
  ((window a b).find? (fun k => decide (loAt n s k = cutAt n s a b))).getD a

theorem mem_window {a b k : Nat} : k ∈ window a b ↔ a ≤ k ∧ k ≤ b := by
  simp only [window, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨k - a, by omega, by omega⟩

theorem loAt_le_cutAt {n a b k : Nat} {s : List Nat}
    (h1 : a ≤ k) (h2 : k ≤ b) : loAt n s k ≤ cutAt n s a b := by
  apply le_natMax_of_mem
  exact List.mem_map.mpr ⟨k, mem_window.mpr ⟨h1, h2⟩, rfl⟩

theorem cutAt_dominates {n a b : Nat} {s : List Nat} :
    ∀ k w, a ≤ k → k ≤ b → firstOn (cfg n s k) = some w → w ≤ cutAt n s a b := by
  intro k w h1 h2 hf
  have h := loAt_le_cutAt (n := n) (s := s) h1 h2
  unfold loAt at h
  rw [hf] at h
  simpa using h

theorem cutAt_attained (n : Nat) (s : List Nat) (a b : Nat) :
    cutAt n s a b = 0 ∨
      ∃ k, a ≤ k ∧ k ≤ b ∧ loAt n s k = cutAt n s a b := by
  rcases natMax_attained ((window a b).map (loAt n s)) with h0 | hmem
  · exact Or.inl h0
  · obtain ⟨k, hk, hval⟩ := List.mem_map.mp hmem
    obtain ⟨h1, h2⟩ := mem_window.mp hk
    exact Or.inr ⟨k, h1, h2, hval⟩

theorem cutTime_spec {n a b : Nat} {s : List Nat} (h : cutAt n s a b ≠ 0) :
    a ≤ cutTime n s a b ∧ cutTime n s a b ≤ b
      ∧ loAt n s (cutTime n s a b) = cutAt n s a b := by
  rcases cutAt_attained n s a b with h0 | ⟨k, hk1, hk2, hkv⟩
  · exact absurd h0 h
  cases hfind : (window a b).find?
      (fun j => decide (loAt n s j = cutAt n s a b)) with
  | none =>
      exfalso
      have hno := List.find?_eq_none.mp hfind k (mem_window.mpr ⟨hk1, hk2⟩)
      simp [hkv] at hno
  | some j =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hp := List.find?_some hfind
      obtain ⟨h1, h2⟩ := mem_window.mp hmem
      have hct : cutTime n s a b = j := by unfold cutTime; rw [hfind]; rfl
      rw [hct]
      exact ⟨h1, h2, by simpa using hp⟩

theorem natMax_lt {l : List Nat} {c : Nat} (hc : 0 < c)
    (h : ∀ x ∈ l, x < c) : natMax l < c := by
  rcases natMax_attained l with h0 | hmem
  · omega
  · exact h _ hmem

theorem loAt_lt {n : Nat} (hn : 0 < n) (s : List Nat) (k : Nat) :
    loAt n s k < n := by
  unfold loAt
  cases hf : firstOn (cfg n s k) with
  | none => simpa [hf] using hn
  | some w =>
      obtain ⟨hon, _⟩ := firstOn_spec _ w hf
      have hw := nth_true_lt_length hon
      rw [cfg_length] at hw
      simpa [hf] using hw

theorem cutAt_lt {n : Nat} (hn : 0 < n) (s : List Nat) (a b : Nat) :
    cutAt n s a b < n := by
  refine natMax_lt hn ?_
  intro x hx
  obtain ⟨k, _, hkv⟩ := List.mem_map.mp hx
  rw [← hkv]
  exact loAt_lt hn s k

theorem cutAt_mono {n : Nat} {s : List Nat} {a b a' b' : Nat}
    (h1 : a' ≤ a) (h2 : b ≤ b') : cutAt n s a b ≤ cutAt n s a' b' := by
  rcases cutAt_attained n s a b with h0 | ⟨k, hk1, hk2, hkv⟩
  · omega
  · rw [← hkv]; exact loAt_le_cutAt (by omega) (by omega)

theorem cutAt_univ (n : Nat) (s : List Nat) :
    cutAt n s 0 s.length = midX n s := by
  unfold cutAt midX loAt window
  simp

theorem maxOnes_shiftAbove_cutAt {n P a : Nat} {s : List Nat}
    (hpeak : maxOnes (List.replicate n false) (s.take a) ≤ P + 1) :
    maxOnes (List.replicate (n - (cutAt n s 0 a + 1)) false)
      (shiftAbove (cutAt n s 0 a) (s.take a)) ≤ P :=
  PeakRestriction.maxOnes_shiftAbove_le_window hpeak
    (fun k w hk hf => cutAt_dominates k w (Nat.zero_le _) hk hf)

end RevPebbling.CutVocabulary
