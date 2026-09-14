import RevPebbling.CountRecursion

namespace RevPebbling.MergeFixUnique

open RevPebbling.DifferenceMergeProperty RevPebbling.CountRecursion

def MergeFix (prev cur : List Nat) : Prop :=
  cur = 1 :: smerge prev (List.zipWith (· + ·) cur prev)

theorem smerge_nil_left (b : List Nat) : smerge [] b = b := by
  rw [smerge]

theorem smerge_nil_right : ∀ (a : List Nat), smerge a [] = a
  | [] => by rw [smerge]
  | _ :: _ => by rw [smerge] <;> simp

theorem smerge_cons_cons (x y : Nat) (xs ys : List Nat) :
    smerge (x :: xs) (y :: ys)
      = if x ≤ y then x :: smerge xs (y :: ys)
        else y :: smerge (x :: xs) ys := by
  rw [smerge]

theorem zipWith_add_take : ∀ (k : Nat) (a b : List Nat),
    (List.zipWith (· + ·) a b).take k
      = List.zipWith (· + ·) (a.take k) (b.take k)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | k + 1, x :: xs, y :: ys => by
      simp only [List.zipWith_cons_cons, List.take_succ_cons,
        List.cons.injEq, true_and]
      exact zipWith_add_take k xs ys

theorem smerge_take_congr : ∀ (k : Nat) (a a' b b' : List Nat),
    a.take k = a'.take k → b.take k = b'.take k →
    (smerge a b).take k = (smerge a' b').take k
  | 0, _, _, _, _, _, _ => by simp
  | k + 1, a, a', b, b', ha, hb => by
      match a, a' with
      | [], [] =>
          rw [smerge_nil_left, smerge_nil_left]
          exact hb
      | [], _ :: _ => simp at ha
      | _ :: _, [] => simp at ha
      | x :: xs, x' :: xs' =>
          simp only [List.take_succ_cons, List.cons.injEq] at ha
          obtain ⟨hx, hxs⟩ := ha
          subst hx
          match b, b' with
          | [], [] =>
              rw [smerge_nil_right, smerge_nil_right]
              simp only [List.take_succ_cons, List.cons.injEq, true_and]
              exact hxs
          | [], _ :: _ => simp at hb
          | _ :: _, [] => simp at hb
          | y :: ys, y' :: ys' =>
              simp only [List.take_succ_cons, List.cons.injEq] at hb
              obtain ⟨hy, hys⟩ := hb
              subst hy

              have hxs' : xs.take k = xs'.take k := hxs
              have hys' : ys.take k = ys'.take k := hys
              have hbb : (y :: ys).take k = (y :: ys').take k := by
                match k with
                | 0 => simp
                | k + 1 =>
                    simp only [List.take_succ_cons, List.cons.injEq,
                      true_and]
                    have := congrArg (List.take k) hys'
                    simpa [List.take_take, Nat.min_eq_left,
                      Nat.le_succ] using this
              have haa : (x :: xs).take k = (x :: xs').take k := by
                match k with
                | 0 => simp
                | k + 1 =>
                    simp only [List.take_succ_cons, List.cons.injEq,
                      true_and]
                    have := congrArg (List.take k) hxs'
                    simpa [List.take_take, Nat.min_eq_left,
                      Nat.le_succ] using this
              rw [smerge_cons_cons, smerge_cons_cons]
              by_cases hle : x ≤ y
              · simp only [hle, if_true, List.take_succ_cons,
                  List.cons.injEq, true_and]
                exact smerge_take_congr k xs xs' (y :: ys) (y :: ys')
                  hxs' hbb
              · simp only [hle, if_false, List.take_succ_cons,
                  List.cons.injEq, true_and]
                exact smerge_take_congr k (x :: xs) (x :: xs') ys ys'
                  haa hys'

theorem mergeFix_take {prev cur cur' : List Nat}
    (h : MergeFix prev cur) (h' : MergeFix prev cur') :
    ∀ k, cur.take k = cur'.take k
  | 0 => by simp
  | k + 1 => by
      have ih := mergeFix_take h h' k
      have hB : (List.zipWith (· + ·) cur prev).take k
          = (List.zipWith (· + ·) cur' prev).take k := by
        rw [zipWith_add_take, zipWith_add_take, ih]
      have hm := smerge_take_congr k prev prev
        (List.zipWith (· + ·) cur prev) (List.zipWith (· + ·) cur' prev)
        rfl hB
      calc cur.take (k + 1)
          = (1 :: smerge prev (List.zipWith (· + ·) cur prev)).take (k + 1) := by
            rw [← h]
        _ = 1 :: (smerge prev (List.zipWith (· + ·) cur prev)).take k := by
            simp
        _ = 1 :: (smerge prev (List.zipWith (· + ·) cur' prev)).take k := by
            rw [hm]
        _ = (1 :: smerge prev (List.zipWith (· + ·) cur' prev)).take (k + 1) := by
            simp
        _ = cur'.take (k + 1) := by rw [← h']

theorem mergeFix_unique {prev cur cur' : List Nat}
    (h : MergeFix prev cur) (h' : MergeFix prev cur') : cur = cur' := by
  have hk := mergeFix_take h h' (cur.length + cur'.length)
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at hk
  exact hk

theorem rowIter_mergeFix (s : Nat) : MergeFix (rowIter s) (rowIter (s + 1)) :=
  rowIter_succ_rep s

theorem eq_rowIter_of_mergeFix {s : Nat} {cur : List Nat}
    (h : MergeFix (rowIter s) cur) : cur = rowIter (s + 1) :=
  mergeFix_unique h (rowIter_mergeFix s)

theorem mergeFix_length {prev cur : List Nat} (h : MergeFix prev cur) :
    cur.length = 2 * prev.length + 1 := by
  have hlen := congrArg List.length h
  rw [List.length_cons, smerge_length, List.length_zipWith] at hlen
  rcases Nat.le_total cur.length prev.length with hc | hc
  · rw [Nat.min_eq_left hc] at hlen
    omega
  · rw [Nat.min_eq_right hc] at hlen
    omega

end RevPebbling.MergeFixUnique
