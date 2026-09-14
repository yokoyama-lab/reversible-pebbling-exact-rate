import RevPebbling.GameStructure

namespace RevPebbling.OptimalNormal

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.GameCost

theorem exec_loop {b : Board} {u v : List Nat}
    (hcfg : execB b (u ++ v) = execB b u) : execB (execB b u) v = execB b u := by
  rw [← exec_append]; exact hcfg

theorem legal_splice {b : Board} {u v w : List Nat}
    (h : legalB b (u ++ (v ++ w)) = true)
    (hcfg : execB b (u ++ v) = execB b u) :
    legalB b (u ++ w) = true := by
  rw [legal_append, Bool.and_eq_true] at h
  obtain ⟨hu, hvw⟩ := h
  rw [legal_append, Bool.and_eq_true] at hvw
  obtain ⟨_, hw⟩ := hvw
  rw [exec_loop hcfg] at hw
  rw [legal_append, Bool.and_eq_true]
  exact ⟨hu, hw⟩

theorem exec_splice {b : Board} {u v w : List Nat}
    (hcfg : execB b (u ++ v) = execB b u) :
    execB b (u ++ w) = execB b (u ++ (v ++ w)) := by
  rw [exec_append, exec_append, exec_append, exec_loop hcfg]

theorem maxOnes_splice {b : Board} {u v w : List Nat}
    (hcfg : execB b (u ++ v) = execB b u) :
    maxOnes b (u ++ w) ≤ maxOnes b (u ++ (v ++ w)) := by
  rw [maxOnes_append, maxOnes_append, maxOnes_append, exec_loop hcfg]
  omega

theorem no_repeat_cfg {n p : Nat} {s : List Nat}
    (hr : ∀ i ∈ s, i < n) (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hpk : maxOnes (emptyBoard n) s ≤ p)
    (hopt : s.length ≤ gameF n p)
    {i j : Nat} (hij : i < j) (hj : j ≤ s.length) :
    execB (emptyBoard n) (s.take i) ≠ execB (emptyBoard n) (s.take j) := by
  intro heq

  have hsplit1 : s.take i ++ (s.drop i).take (j - i) = s.take j := by
    rw [← List.take_add]
    congr 1
    omega
  have hsplit : s.take i ++ ((s.drop i).take (j - i) ++ s.drop j) = s := by
    rw [← List.append_assoc, hsplit1, List.take_append_drop]

  have hcfg : execB (emptyBoard n) (s.take i ++ (s.drop i).take (j - i))
      = execB (emptyBoard n) (s.take i) := by
    rw [hsplit1]; exact heq.symm

  have hlegS : legalB (emptyBoard n) (s.take i ++ s.drop j) = true := by
    refine legal_splice ?_ hcfg
    rw [hsplit]; exact hleg
  have hexS : execB (emptyBoard n) (s.take i ++ s.drop j) = doneBoard n := by
    rw [exec_splice hcfg, hsplit]; exact hex
  have hpkS : maxOnes (emptyBoard n) (s.take i ++ s.drop j) ≤ p := by
    refine Nat.le_trans (maxOnes_splice hcfg) ?_
    rw [hsplit]; exact hpk
  have hrS : ∀ x ∈ s.take i ++ s.drop j, x < n := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hr x (List.mem_of_mem_take hx)
    · exact hr x (List.mem_of_mem_drop hx)

  have hlenS : (s.take i ++ s.drop j).length < s.length := by
    rw [List.length_append, List.length_take, List.length_drop]
    omega
  have hreach : ReachIn n p (s.take i ++ s.drop j).length :=
    ⟨_, Nat.le_refl _, hrS, hlegS, hexS, hpkS⟩
  have := gameF_le hreach
  omega

theorem no_move_above (x : Nat) : ∀ (s : List Nat) (b : Board),
    legalB b s = true →
    (∀ i, x < i → nth b i = false) →
    (∀ k, nth (execB b (s.take k)) x = false) →
    ∀ i ∈ s, i ≤ x
  | [], _, _, _, _ => by simp
  | j :: rest, b, hleg, habove, hoff => by
      simp only [legalB, Bool.and_eq_true] at hleg

      have hjx : j ≤ x := by
        by_contra hc
        have hj : x < j := by omega
        have hok := hleg.1
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · omega
        · have hne : ¬ (j = 0) := by omega
          simp only [okMove, Bool.or_eq_true, beq_iff_eq, hne, false_or] at hok
          rcases Nat.lt_or_ge x (j - 1) with hlt | hge
          · rw [habove (j - 1) hlt] at hok
            exact Bool.noConfusion hok
          · have hjx1 : j - 1 = x := by omega
            rw [hjx1] at hok
            have := hoff 0
            simp only [List.take_zero] at this
            rw [show execB b [] = b from rfl] at this
            rw [this] at hok
            exact Bool.noConfusion hok

      have habove' : ∀ i, x < i → nth (toggle b j) i = false := by
        intro i hi
        rw [toggle, nth_set_ne _ _ _ _ (by omega : j ≠ i)]
        exact habove i hi
      have hoff' : ∀ k, nth (execB (toggle b j) (rest.take k)) x = false := by
        intro k
        have := hoff (k + 1)
        simpa [execB] using this
      have hrec := no_move_above x rest (toggle b j) hleg.2 habove' hoff'
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hjx
      · exact hrec i hi

theorem freeze_above (x : Nat) (s : List Nat) (b : Board)
    (hleg : legalB b s = true)
    (habove : ∀ i, x < i → nth b i = false)
    (hoff : ∀ k, nth (execB b (s.take k)) x = false) :
    ∀ k i, x < i → nth (execB b (s.take k)) i = false := by
  intro k i hi
  have hnot : i ∉ s.take k := by
    intro hc
    have := no_move_above x s b hleg habove hoff i (List.mem_of_mem_take hc)
    omega
  rw [nth_exec_of_not_mem _ _ _ hnot]
  exact habove i hi

end RevPebbling.OptimalNormal
