import RevPebbling.PebblingGame
import Std

namespace RevPebbling.PebblingTheory

open RevPebbling.PebblingGame (mstar popcount)

def optAdd : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def optMin : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

def knillRow (N : Nat) (prev : List (Option Nat)) : List (Option Nat) :=
  (List.range N).foldl
    (fun cur n1 =>
      if n1 = 0 then cur ++ [some 1]
      else
        let n := n1 + 1
        let val := (List.range (n - 1)).foldl
          (fun acc m1 =>
            let m := m1 + 1
            optMin acc
              (optAdd (cur[m - 1]?.getD none)
                (optAdd (prev[m - 1]?.getD none)
                  (prev[n - m - 1]?.getD none))))
          none
        cur ++ [val])
    []

def knillTable (N Smax : Nat) : List (List (Option Nat)) :=
  let row1 : List (Option Nat) :=
    (List.range N).map fun n1 => if n1 = 0 then some 1 else none
  (List.range (Smax - 1)).foldl
    (fun rows _ => rows ++ [knillRow N (rows.getLast!)])
    [row1]

def F (n S : Nat) : Option Nat :=
  ((knillTable 64 24)[S - 1]?.getD [])[n - 1]?.getD none

theorem knill_recursion_agrees_with_game :
    ((List.range 12).all fun n1 =>
      (List.range 5).all fun s1 =>
        F (n1 + 1) (s1 + 1) == mstar (n1 + 1) (s1 + 1)) = true := by
  native_decide

theorem knill_finiteness_characterisation :
    ((List.range 64).all fun n1 =>
      (List.range 8).all fun s1 =>
        (F (n1 + 1) (s1 + 1)).isSome == decide (n1 + 1 ≤ 2 ^ s1)) = true := by
  native_decide

theorem knill_floor :
    ((List.range 20).all fun n1 =>
      F (n1 + 1) (n1 + 1) == some (2 * (n1 + 1) - 1)) = true := by
  native_decide

theorem knill_monotone_in_space :
    ((List.range 32).all fun n1 =>
      (List.range 7).all fun s1 =>
        match F (n1 + 1) (s1 + 1), F (n1 + 1) (s1 + 2) with
        | some a, some b => b ≤ a
        | none, _ => true
        | some _, none => false) = true := by
  native_decide

theorem knill_table_entries :
    F 8 4 = some 25 ∧ F 8 5 = some 21 ∧ F 8 6 = some 19 ∧
    F 16 5 = some 71 ∧ F 16 6 = some 51 ∧ F 16 7 = some 49 ∧
    F 32 6 = some 193 := by
  native_decide

def cSucc (n p : Nat) (code : Nat) : List Nat :=
  let st := code / (n + 1)
  let mc := code % (n + 1)
  (List.range n).filterMap fun i =>
    if i = 0 || st / 2 ^ (i - 1) % 2 = 1 then
      let ns := st ^^^ 2 ^ i
      if popcount ns ≤ p then
        some (ns * (n + 1) +
          (if ns / 2 ^ i % 2 = 1 then max mc (i + 1) else mc))
      else none
    else none

def cBfs (n p : Nat) : Nat → Std.HashSet Nat → List Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, visited, frontier, steps =>
      if frontier.contains n then some steps                                
      else
        let (next, visited') := frontier.foldl
          (fun (acc : List Nat × Std.HashSet Nat) code =>
            (cSucc n p code).foldl
              (fun (acc : List Nat × Std.HashSet Nat) c =>
                if acc.2.contains c then acc
                else (c :: acc.1, acc.2.insert c))
              acc)
          ([], visited)
        match next with
        | [] => none
        | _ => cBfs n p fuel visited' next (steps + 1)

def T (n p : Nat) : Option Nat :=
  cBfs n p 300 (Std.HashSet.emptyWithCapacity.insert 0) [0] 0

theorem kralovic_space_characterisation :
    ((List.range 16).all fun n1 =>
      (List.range 4).all fun p1 =>
        (T (n1 + 1) (p1 + 1)).isSome ==
          decide (n1 + 1 ≤ 2 ^ (p1 + 1) - 1)) = true := by
  native_decide

theorem exact_complete_times :
    T 1 1 = some 2 ∧ T 3 2 = some 8 ∧ T 7 3 = some 26 ∧
    T 15 4 = some 76 := by
  native_decide

theorem kralovic_time_recurrence :
    ((List.range 3).all fun p1 =>
      let p := p1 + 1
      match T (2 ^ (p + 1) - 1) (p + 1), T (2 ^ p - 1) p with
      | some tBig, some tSmall =>
          2 * (2 ^ p - 1) + 2 + 2 * tSmall ≤ tBig
      | _, _ => false) = true := by
  native_decide

def bennettR (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * n - 1) * bennettR n k

theorem bennettR_closed (n k : Nat) : bennettR n k = (2 * n - 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bennettR, ih, Nat.pow_succ, Nat.mul_comm]

def bennettP (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => bennettP n k + (n - 1)

theorem bennettP_closed (n k : Nat) : bennettP n k = k * (n - 1) + 1 := by
  induction k with
  | zero => simp [bennettP]
  | succ k ih => simp [bennettP, ih, Nat.succ_mul]; omega

def kraticA (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + ((List.range (n - 1)).map fun i => kraticA (i + 1) k).sum

def kraticS (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + 2 * ((List.range (n - 1)).map fun i => kraticS (i + 1) k).sum

theorem pesu_prop34 :
    ((List.range 12).all fun n1 =>
      (List.range 8).all fun k =>
        kraticS (n1 + 1) k ≤ 2 ^ k * kraticA (n1 + 1) k) = true := by
  native_decide

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem pesu_prop36 :
    ((List.range 17).all fun k1 =>
      let k := k1 + 1
      2 ^ (k - 1) * fact k ≤ k ^ k) = true := by
  native_decide

theorem kratic_within_knill_bound :
    ((List.range 12).all fun n1 =>
      (List.range 8).all fun k =>
        kraticA (n1 + 1) k ≤ choose (n1 + k) k) = true := by
  native_decide

theorem kratic_saturates_reach :
    ((List.range 10).all fun n1 =>
      let n := n1 + 1
      (((List.range (n + 1)).map fun k => kraticA n k).foldl max 0)
        == 2 ^ (n - 1)) = true := by
  native_decide

def hSucc (n p mask : Nat) : List Nat :=
  (List.range n).filterMap fun i =>
    if i = 0 || mask / 2 ^ (i - 1) % 2 = 1 then
      let ns := mask ^^^ 2 ^ i
      if popcount ns ≤ p then some ns else none
    else none

def hBfs (n p : Nat) : Nat → Std.HashSet Nat → List Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, visited, frontier, steps =>
      if frontier.any (fun m => m / 2 ^ (n - 1) % 2 = 1) then some steps
      else
        let (next, visited') := frontier.foldl
          (fun (acc : List Nat × Std.HashSet Nat) mask =>
            (hSucc n p mask).foldl
              (fun (acc : List Nat × Std.HashSet Nat) c =>
                if acc.2.contains c then acc
                else (c :: acc.1, acc.2.insert c))
              acc)
          ([], visited)
        match next with
        | [] => none
        | _ => hBfs n p fuel visited' next (steps + 1)

def H (n p : Nat) : Option Nat :=
  hBfs n p 300 (Std.HashSet.emptyWithCapacity.insert 0) [0] 0

theorem bridge_complete_eq_twice_half :
    ((List.range 15).all fun n1 =>
      (List.range 4).all fun p1 =>
        match T (n1 + 1) (p1 + 1), H (n1 + 1) (p1 + 1) with
        | some t, some h => t == 2 * h
        | none, none => true
        | _, _ => false) = true := by
  native_decide

theorem bridge_linear_regime :
    ((List.range 7).all fun n1 =>
      match F (n1 + 1) 4, T (n1 + 1) 4 with
      | some f, some t => t == f + 1
      | _, _ => false) = true := by
  native_decide

theorem complete_can_beat_reach :
    T 8 4 = some 24 ∧ F 8 4 = some 25 ∧
    T 16 5 = some 58 ∧ F 16 5 = some 71 := by
  native_decide

theorem corner_split_arith (k m : Nat)
    (h1 : m ≤ 2 ^ k) (h2 : 2 ^ (k + 1) - m ≤ 2 ^ k) : m = 2 ^ k := by
  have hsum : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ]; omega
  omega

theorem corner_split_forced :
    ((List.range 5).all fun p3 =>
      let p := p3 + 3
      let n := 2 ^ (p - 1)
      (List.range (n - 1)).all fun m1 =>
        let m := m1 + 1
        (m == 2 ^ (p - 2)) ||
          !((F m (p - 1)).isSome && (F (n - m) (p - 1)).isSome)) = true := by
  native_decide

theorem corner_half_split_recurrence :
    ((List.range 6).all fun p2 =>
      let p := p2 + 2
      match F (2 ^ (p - 1)) p, F (2 ^ (p - 2)) (p - 1), F (2 ^ (p - 2)) p with
      | some fp, some fprev, some fsame => fp == 2 * fprev + fsame
      | _, _, _ => false) = true := by
  native_decide

def Fw (n S : Nat) : Option Nat :=
  ((knillTable 128 8)[S - 1]?.getD [])[n - 1]?.getD none

def deltaRow (S : Nat) : List Nat :=
  let row := (knillTable 128 8)[S - 1]?.getD []
  (List.range (2 ^ (S - 1) - 1)).map fun i =>
    match row[i + 1]?.getD none, row[i]?.getD none with
    | some a, some b => (a - b) / 2
    | _, _ => 0

def sortedLe : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a ≤ b && sortedLe (b :: t)

theorem delta_even :
    ((List.range 7).all fun s1 =>
      let S := s1 + 2
      (List.range (2 ^ (S - 1) - 1)).all fun i =>
        match Fw (i + 2) S, Fw (i + 1) S with
        | some a, some b => (a - b) % 2 == 0
        | _, _ => false) = true := by
  native_decide

theorem delta_sorted :
    ((List.range 7).all fun s1 => sortedLe (deltaRow (s1 + 2))) = true := by
  native_decide

theorem delta_merge_representation :
    ((List.range 6).all fun s3 =>
      let S := s3 + 3
      let cur := deltaRow S
      let prev := deltaRow (S - 1)
      let B := (prev.zip cur).map fun pc => pc.1 + pc.2
      let merged := 1 :: prev ++ B
      cur.all (· < 40) &&
      cur.length == merged.length &&
      (List.range 40).all fun v => cur.count v == merged.count v) = true := by
  native_decide

theorem delta_count_laws :
    ((List.range 7).all fun s1 =>
      let S := s1 + 2
      let r := deltaRow S
      r.count 1 == S - 1 &&
      r.count 2 == choose (S - 1) 2 &&
      r.count 3 == S - 3 &&
      r.count 4 == choose (S - 1) 3 - (S - 3) &&
      r.count 5 == choose (S - 3) 2) = true := by
  native_decide

theorem delta_gap_law :
    ((List.range 2).all fun s7 =>
      let S := s7 + 7
      let r := deltaRow S
      let mx := r.foldl max 0
      ((List.range mx).filter fun v => v != 0 && !(r.contains v))
        == [mx - 3]) = true := by
  native_decide

def knillRowA (N : Nat) (prev : Array (Option Nat)) : Array (Option Nat) := Id.run do
  let mut cur : Array (Option Nat) := #[some 1]
  for n1 in [1:N] do
    let n := n1 + 1
    let mut best : Option Nat := none
    for m1 in [0:n-1] do
      let m := m1 + 1
      best := optMin best
        (optAdd (cur[m-1]!) (optAdd (prev[m-1]!) (prev[n-m-1]!)))
    cur := cur.push best
  return cur

def knillTableA (N Smax : Nat) : Array (Array (Option Nat)) := Id.run do
  let row1 : Array (Option Nat) :=
    (Array.range N).map fun i => if i = 0 then some 1 else none
  let mut rows := #[row1]
  for _ in [0:Smax-1] do
    rows := rows.push (knillRowA N rows.back!)
  return rows

theorem knillA_agrees_with_F :
    ((List.range 8).all fun s1 =>
      let S := s1 + 1
      let row := (knillTableA 64 8)[S - 1]!
      (List.range 64).all fun n1 =>
        row[n1]! == F (n1 + 1) S) = true := by
  native_decide

def deltaRowA (N S : Nat) : List Nat :=
  let row := (knillTableA N S)[S - 1]!
  (List.range (2 ^ (S - 1) - 1)).map fun i =>
    match row[i + 1]!, row[i]! with
    | some a, some b => (a - b) / 2
    | _, _ => 0

theorem tail_invariance_base :
    (let r := deltaRowA 1024 11
     let M := r.foldl max 0
     M == 41 &&
     r.count M == 1 && r.count (M-1) == 2 && r.count (M-2) == 3 &&
     r.count (M-3) == 0 && r.count (M-4) == 3 && r.count (M-5) == 3 &&
     r.count (M-6) == 7 && r.count (M-7) == 2 && r.count (M-8) == 9 &&
     ((List.range M).filter fun v => v != 0 && !(r.contains v)) == [M-3] &&
     ((List.range 30).all fun j => r[2 ^ 9 - 2 - j]?.getD 0 == 11) &&
     r[2 ^ 9 - 32]?.getD 0 < 11) = true := by
  native_decide

theorem tail_invariance_step12 :
    (let r := deltaRowA 2048 12
     let M := r.foldl max 0
     M == 57 &&
     ((List.range 30).all fun j => r[2 ^ 10 - 2 - j]?.getD 0 == 16) &&
     r.count M == 1 && r.count (M-1) == 2 && r.count (M-2) == 3 &&
     r.count (M-3) == 0 && r.count (M-4) == 3 && r.count (M-5) == 3 &&
     r.count (M-6) == 7 && r.count (M-7) == 2 && r.count (M-8) == 9 &&
     ((List.range M).filter fun v => v != 0 && !(r.contains v)) == [M-3]) = true := by
  native_decide

theorem midpoint_monotone_doubling :
    ((List.range 5).all fun s4 =>
      let S := s4 + 4
      let mPrev := (deltaRow (S - 1))[2 ^ (S - 3) - 2]?.getD 0
      let mCur := (deltaRow S)[2 ^ (S - 2) - 2]?.getD 0
      decide (mPrev ≤ mCur) && decide (mCur ≤ 2 * mPrev)) = true := by
  native_decide

theorem count_amplification :
    ((List.range 6).all fun s3 =>
      let S := s3 + 3
      let cur := deltaRow S
      let prev := deltaRow (S - 1)
      (List.range 40).all fun v => prev.count v ≤ cur.count v) = true := by
  native_decide

theorem delta_count_laws_678_and_P3 :
    ((List.range 3).all fun s6 =>
      let S := s6 + 6
      let r := deltaRow S
      r.count 6 == 3 * S - 16 &&
      r.count 7 == choose (S - 2) 2 - 5 &&
      r.count 8 == choose (S - 1) 4 + 3 * S + 13 - S * S &&
      (r.filter (· ≤ 8)).length ==
        ((List.range 5).map fun i => choose (S - 1) i).sum) = true := by
  native_decide

def fval (p : Nat) : Option Nat := F (2 ^ (p - 1)) p

theorem fval_submult :
    ((List.range 7).all fun p0 =>
      (List.range 7).all fun q0 =>
        let p := p0 + 1
        let q := q0 + 1
        if p + q ≤ 8 then
          match fval (p + q - 1), fval p, fval q with
          | some a, some b, some cc => decide (a ≤ b * cc)
          | _, _, _ => false
        else true) = true := by
  native_decide

theorem c_below_three_witness :
    fval 4 = some 25 ∧ 25 < 3 ^ 3 := by
  native_decide

theorem fval_lower_doubling :
    ((List.range 6).all fun s2 =>
      let S := s2 + 2
      match fval S, fval (S - 1) with
      | some a, some b => decide (2 * b - 1 ≤ a)
      | _, _ => false) = true := by
  native_decide

theorem delta_pointwise_ratio_floor :
    ((List.range 6).all fun s3 =>
      let S := s3 + 3
      let cur := deltaRow S
      let prev := deltaRow (S - 1)
      (List.range (2 ^ (S - 2) - 1)).all fun i =>
        decide (prev[i]?.getD 0 ≤ 4 * (cur[i]?.getD 0))) = true := by
  native_decide

theorem c_eq_2d_sandwich :
    ((List.range 6).all fun s3 =>
      let S := s3 + 3
      let r := deltaRow S
      let f := 1 + 2 * r.sum
      let m := r[2 ^ (S - 2) - 2]?.getD 0
      let M := r.foldl max 0
      decide (2 ^ (S - 1) * m ≤ f) &&
      decide (f ≤ 2 ^ S * M) &&
      decide (M ≤ S * m)) = true := by
  native_decide

theorem max_decomposition :
    ((List.range 5).all fun s4 =>
      let S := s4 + 4
      let m := (deltaRow S)[2 ^ (S - 2) - 2]?.getD 0
      let M := (deltaRow S).foldl max 0
      let Mp := (deltaRow (S - 1)).foldl max 0
      M == m + Mp) = true := by
  native_decide

def cCount (S v : Nat) : Nat := ((deltaRow S).filter (· ≤ v)).length

theorem count_recursion :
    ((List.range 6).all fun s3 =>
      let S := s3 + 3
      (List.range 64).all fun v0 =>
        let v := v0 + 1
        decide (cCount S v ≤ 1 + cCount (S - 1) v + cCount S (v / 2))) =
      true := by
  native_decide

theorem count_binomial_bound :
    ((List.range 7).all fun s2 =>
      let S := s2 + 2
      (List.range 9).all fun k =>
        decide (cCount S (2 ^ k) + 1 ≤ 2 * choose (S + k - 1) (k + 1))) =
      true := by
  native_decide

theorem count_lower_recursion :
    ((List.range 6).all fun s3 =>
      let S := s3 + 3
      (List.range 64).all fun v0 =>
        let v := v0 + 1
        decide (1 + cCount (S - 1) v + cCount (S - 1) (v / 2) ≤
          cCount S v)) = true := by
  native_decide

theorem pk_nonneg :
    ((List.range 7).all fun s2 =>
      let S := s2 + 2
      (List.range 11).all fun k =>
        decide (((List.range (k + 2)).map fun i => choose (S - 1) i).sum ≤
          cCount S (2 ^ k) + 1)) = true := by
  native_decide

theorem midpoint_sqrt_bound :
    ((List.range 5).all fun s4 =>
      let S := s4 + 4
      decide ((deltaRow S)[2 ^ (S - 2) - 2]?.getD 0 ≤ 2 ^ ((S + 1) / 2)))
      = true := by
  native_decide

end RevPebbling.PebblingTheory
