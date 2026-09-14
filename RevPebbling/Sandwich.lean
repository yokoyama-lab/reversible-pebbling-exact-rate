import RevPebbling.RowMax

namespace RevPebbling.Sandwich

open RevPebbling.DifferenceMergeProperty RevPebbling.CountRecursion
open RevPebbling.CompositionAnchor RevPebbling.RowMax

theorem length_mul_le_sum : ∀ (l : List Nat) (v : Nat),
    (∀ z ∈ l, v ≤ z) → l.length * v ≤ l.sum
  | [], _, _ => by simp
  | x :: t, v, h => by
      have hx : v ≤ x := h x (by simp)
      have ih := length_mul_le_sum t v (fun z hz => h z (List.mem_cons_of_mem _ hz))
      have hsucc : (t.length + 1) * v = t.length * v + v := Nat.succ_mul _ _
      simp only [List.length_cons, List.sum_cons]
      omega

theorem sum_drop_le (l : List Nat) (i : Nat) : (l.drop i).sum ≤ l.sum := by
  have h : (l.take i).sum + (l.drop i).sum = l.sum := by
    rw [← List.sum_append, List.take_append_drop]
  omega

theorem le_of_mem_drop {l : List Nat} (hsort : NDec l) {i : Nat}
    (hi : i < l.length) {z : Nat} (hz : z ∈ l.drop i) : l[i] ≤ z := by
  obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hz
  rw [List.length_drop] at hj
  rw [← hval, List.getElem_drop]
  exact sorted_getElem_le hsort (by omega) (by omega)

theorem tail_mul_getElem_le_sum {l : List Nat} (hsort : NDec l) {i : Nat}
    (hi : i < l.length) : (l.length - i) * l[i] ≤ l.sum := by
  have h1 : (l.drop i).length * l[i] ≤ (l.drop i).sum :=
    length_mul_le_sum _ _ (fun _ hz => le_of_mem_drop hsort hi hz)
  rw [List.length_drop] at h1
  have h2 := sum_drop_le l i
  omega

theorem two_pow_mul_midv_le_fRow :
    ∀ (s : Nat), 2 ^ (s + 1) * midv s ≤ fRow (s + 2)
  | 0 => by decide
  | s + 1 => by
      obtain ⟨hsort, _⟩ := rowIter_invariant (s + 1)
      have hlen := rowIter_length (s + 1)
      have h2 : 2 ≤ 2 ^ (s + 1) := two_le_two_pow_succ s
      have hpow : (2:Nat) ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by
        rw [Nat.pow_succ]; omega
      have hi : 2 ^ (s + 1) - 2 < (rowIter (s + 1)).length := by omega
      have key := tail_mul_getElem_le_sum hsort hi

      have hm : (rowIter (s + 1))[2 ^ (s + 1) - 2]'hi = midv (s + 1) := rfl

      have hcount : (rowIter (s + 1)).length - (2 ^ (s + 1) - 2)
          = 2 ^ (s + 1) + 1 := by
        rw [hlen]; omega
      rw [hm, hcount] at key

      have hexp : (2 ^ (s + 1) + 1) * midv (s + 1)
          = 2 ^ (s + 1) * midv (s + 1) + midv (s + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hexp2 : 2 ^ (s + 1 + 1) * midv (s + 1)
          = 2 * (2 ^ (s + 1) * midv (s + 1)) := by
        rw [hpow, Nat.mul_assoc]
      show 2 ^ (s + 1 + 1) * midv (s + 1) ≤ 1 + 2 * (rowIter (s + 1)).sum
      omega

theorem countLe_zipAdd_le (s v : Nat) :
    countLe (List.zipWith (· + ·) (rowIter (s + 1)) (rowIter s)) v
      ≤ countLe (rowIter s) v := by
  apply countP_mono_pointwise _ _ _ _ ?_ ?_
  · rw [List.length_zipWith]
    omega
  · intro i hil him hp
    rw [List.getElem_zipWith] at hp
    simp only [decide_eq_true_eq] at hp ⊢
    omega

theorem midv_le_succ (s : Nat) : midv s ≤ midv (s + 1) := by
  have hpos := midv_pos (s + 1)
  refine midv_le_of_countLe s (midv (s + 1)) hpos ?_
  have hbase := countLe_midv (s + 1)
  have hsplit := countLe_split s (midv (s + 1))
  have hB := countLe_zipAdd_le s (midv (s + 1))
  have h2 : (2:Nat) ^ (s + 1) = 2 * 2 ^ s := by rw [Nat.pow_succ]; omega
  have h1 := two_pow_ge_one s
  rw [if_pos hpos] at hsplit
  omega

theorem rowMax_le_succ_mul_midv : ∀ (s : Nat), rowMax s ≤ (s + 1) * midv s
  | 0 => by decide
  | s + 1 => by
      have ih := rowMax_le_succ_mul_midv s
      have hstep := rowMax_succ s
      have hmul : (s + 1) * midv s ≤ (s + 1) * midv (s + 1) :=
        Nat.mul_le_mul_left _ (midv_le_succ s)
      have hexp : (s + 1 + 1) * midv (s + 1)
          = (s + 1) * midv (s + 1) + midv (s + 1) := Nat.succ_mul _ _
      omega

theorem rowMax_le_mul_midv (s : Nat) : rowMax s ≤ (s + 2) * midv s := by
  have h := rowMax_le_succ_mul_midv s
  have hmul : (s + 1) * midv s ≤ (s + 2) * midv s :=
    Nat.mul_le_mul_right _ (by omega)
  omega

example : ((List.range 5).all fun s =>
    decide (2 ^ (s + 1) * midv s ≤ fRow (s + 2)) &&
    decide (fRow (s + 2) ≤ 2 ^ (s + 2) * rowMax s) &&
    decide (rowMax s ≤ (s + 2) * midv s)) = true := by decide

example : ((List.range 5).all fun s => decide (midv s ≤ midv (s + 1)))
    = true := by decide

end RevPebbling.Sandwich
