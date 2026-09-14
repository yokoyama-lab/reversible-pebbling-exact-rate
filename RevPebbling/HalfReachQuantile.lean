import RevPebbling.RateTransfer
import RevPebbling.HalfReachMerge

namespace RevPebbling.HalfReachQuantile

open RevPebbling.PebblingFoundations RevPebbling.GameReach
open RevPebbling.CountRecursion RevPebbling.DifferenceMergeProperty
open RevPebbling.RowMax RevPebbling.RowExact RevPebbling.GameCost
open RevPebbling.HalfReachRecurrence RevPebbling.HalfReachBridge
open RevPebbling.HalfReachMerge RevPebbling.ReachLimit RevPebbling.RateTransfer
open RevPebbling.GameCompleteCost RevPebbling.CompleteReach

def rowOf : Nat → List Nat
  | 0 => []
  | 1 => []
  | i + 2 => rowIter i

def rowsDownFrom : Nat → List (List Nat)
  | 0 => []
  | S + 1 => rowOf (S + 1) :: rowsDownFrom S

def Fcost (row : List Nat) (m : Nat) : Nat := ((fullMarginals row).take m).sum

def halfCost (S n : Nat) : Nat := ((halfMarginals (rowsDownFrom S)).take n).sum

theorem rowsDownFrom_succ (S : Nat) :
    rowsDownFrom (S + 1) = rowOf (S + 1) :: rowsDownFrom S := rfl

theorem halfCost_succ (S n : Nat) :
    halfCost (S + 1) n =
      ((smerge (fullMarginals (rowOf (S + 1)))
          (halfMarginals (rowsDownFrom S))).take n).sum := rfl

theorem Fcost_zero (row : List Nat) : Fcost row 0 = 0 := rfl

theorem halfCost_zero (S : Nat) : halfCost S 0 = 0 := rfl

set_option maxRecDepth 8000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range 5).map (fun S => fullMarginals (rowOf S))
    = [[1], [1], [1, 2], [1, 2, 2, 4], [1, 2, 2, 2, 4, 4, 4, 6]] := by decide

set_option maxRecDepth 8000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : halfMarginals (rowsDownFrom 4)
    = [1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 4, 4, 4, 4, 6] := by decide

set_option maxRecDepth 100000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range 16).map (halfCost 4)
    = [0, 1, 2, 3, 4, 6, 8, 10, 12, 14, 16, 20, 24, 28, 32, 38] := by decide

set_option maxRecDepth 400000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range 32).map (halfCost 5)
    = [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25,
       29, 33, 37, 41, 45, 49, 53, 57, 61, 65, 71, 77, 83, 91, 99, 109] := by decide

set_option maxRecDepth 400000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range 8).map (fun S => halfCost S (2 ^ S - 1))
    = [0, 1, 4, 13, 38, 109, 302, 833] := by decide

set_option maxRecDepth 400000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range' 1 7).map (fun S => halfCost S (2 ^ (S - 1)))
    = [1, 2, 5, 12, 29, 80, 195] := by decide

set_option maxRecDepth 400000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range 8).map (fun S => (halfMarginals (rowsDownFrom S)).length)
    = [0, 1, 3, 7, 15, 31, 63, 127] := by decide

theorem rowOf_length : ∀ S : Nat, 1 ≤ S → (rowOf S).length = 2 ^ (S - 1) - 1
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | i + 2, _ => by
      show (rowIter i).length = 2 ^ (i + 2 - 1) - 1
      have h : i + 2 - 1 = i + 1 := by omega
      rw [h, rowIter_length]

theorem fullMarginals_length (row : List Nat) :
    (fullMarginals row).length = row.length + 1 := by
  simp [fullMarginals]

theorem marginals_length (S : Nat) (hS : 1 ≤ S) :
    (fullMarginals (rowOf S)).length = 2 ^ (S - 1) := by
  have h := rowOf_length S hS
  have h1 : (1 : Nat) ≤ 2 ^ (S - 1) := Nat.one_le_two_pow
  rw [fullMarginals_length, h]
  omega

theorem halfMarginals_length : ∀ S : Nat,
    (halfMarginals (rowsDownFrom S)).length = 2 ^ S - 1
  | 0 => rfl
  | S + 1 => by
      have ih := halfMarginals_length S
      have hm := marginals_length (S + 1) (by omega)
      have h1 : (1 : Nat) ≤ 2 ^ S := Nat.one_le_two_pow
      have hp : (2 : Nat) ^ (S + 1) = 2 ^ S * 2 := Nat.pow_succ 2 S
      show (smerge (fullMarginals (rowOf (S + 1)))
        (halfMarginals (rowsDownFrom S))).length = _
      rw [smerge_length, ih]
      simp only [Nat.add_sub_cancel] at hm
      omega

theorem rowOf_invariant : ∀ S : Nat, NDec (rowOf S) ∧ ∀ q ∈ rowOf S, 1 ≤ q
  | 0 => ⟨List.Pairwise.nil, by intro q hq; cases hq⟩
  | 1 => ⟨List.Pairwise.nil, by intro q hq; cases hq⟩
  | i + 2 => rowIter_invariant i

theorem fullMarginals_NDec {row : List Nat} (hs : NDec row)
    (hp : ∀ q ∈ row, 1 ≤ q) : NDec (fullMarginals row) := by
  refine List.Pairwise.cons ?_ ?_
  · intro z hz
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hz
    have := hp q hq
    omega
  · rw [List.pairwise_map]
    exact hs.imp (fun {a b} h => by omega)

theorem halfMarginals_NDec : ∀ S : Nat, NDec (halfMarginals (rowsDownFrom S))
  | 0 => List.Pairwise.nil
  | S + 1 => by
      obtain ⟨hs, hp⟩ := rowOf_invariant (S + 1)
      exact smerge_sorted _ _ (fullMarginals_NDec hs hp) (halfMarginals_NDec S)

theorem sum_take_map_two_mul : ∀ (l : List Nat) (k : Nat),
    ((l.map (fun v => 2 * v)).take k).sum = 2 * (l.take k).sum
  | [], k => by simp
  | x :: t, 0 => by simp
  | x :: t, k + 1 => by
      have ih := sum_take_map_two_mul t k
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons, ih]
      omega

theorem Fcost_eq_Fpre (row : List Nat) {m : Nat} (hm : 1 ≤ m) :
    Fcost row m = Fpre row m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  show ((1 :: row.map (fun v => 2 * v)).take (j + 1)).sum = 1 + 2 * _
  rw [List.take_succ_cons, List.sum_cons, sum_take_map_two_mul]
  simp

theorem gameF_eq_Fcost : ∀ (S m : Nat), 1 ≤ S → 1 ≤ m → m ≤ 2 ^ (S - 1) →
    gameF m S = Fcost (rowOf S) m
  | 0, _, h, _, _ => absurd h (by omega)
  | 1, m, _, hm, hle => by
      have hm1 : m = 1 := by
        have : (2 : Nat) ^ (1 - 1) = 1 := rfl
        omega
      subst hm1
      rw [RevPebbling.GameDecomposition.gameF_one 1 (Nat.le_refl _)]
      rfl
  | i + 2, m, _, hm, hle => by
      have hle' : m ≤ 2 ^ (i + 1) := by
        simpa using hle
      rw [gameF_eq_row i m hm hle', Fcost_eq_Fpre (rowOf (i + 2)) hm]
      rfl

theorem smerge_sum (a b : List Nat) : (smerge a b).sum = a.sum + b.sum := by
  fun_induction smerge a b with
  | case1 b => simp
  | case2 a => simp
  | case3 x xs y ys h ih => simp [ih]; omega
  | case4 x xs y ys h ih => simp [ih]; omega

theorem fullMarginals_sum (row : List Nat) :
    (fullMarginals row).sum = 1 + 2 * row.sum := by
  show 1 + (row.map (fun v => 2 * v)).sum = _
  induction row with
  | nil => simp
  | cons x t ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; omega

theorem fullMarginals_sum_eq_fRow : ∀ S : Nat, 1 ≤ S →
    (fullMarginals (rowOf S)).sum = fRow S
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | i + 2, _ => fullMarginals_sum (rowIter i)

theorem halfMarginals_sum : ∀ S : Nat,
    (halfMarginals (rowsDownFrom S)).sum = sumF S
  | 0 => rfl
  | S + 1 => by
      show (smerge (fullMarginals (rowOf (S + 1)))
        (halfMarginals (rowsDownFrom S))).sum = _
      rw [smerge_sum, halfMarginals_sum S,
        fullMarginals_sum_eq_fRow (S + 1) (by omega), sumF_succ]
      omega

theorem halfCost_full (S : Nat) : halfCost S (2 ^ S - 1) = sumF S := by
  show ((halfMarginals (rowsDownFrom S)).take (2 ^ S - 1)).sum = _
  rw [List.take_of_length_le (by rw [halfMarginals_length]), halfMarginals_sum]

theorem halfCost_le_split {S n m k : Nat} (hmk : m + k = n)
    (hm : m ≤ 2 ^ S) (hk : k ≤ 2 ^ S - 1) :
    halfCost (S + 1) n ≤ Fcost (rowOf (S + 1)) m + halfCost S k := by
  have hma := marginals_length (S + 1) (by omega)
  have hba := halfMarginals_length S
  simp only [Nat.add_sub_cancel] at hma
  obtain ⟨hle, _⟩ :=
    merged_prefix_is_min_split (fullMarginals (rowOf (S + 1)))
      (halfMarginals (rowsDownFrom S))
      (fullMarginals_NDec (rowOf_invariant (S + 1)).1 (rowOf_invariant (S + 1)).2)
      (halfMarginals_NDec S) n (by omega)
  rw [halfCost_succ]
  exact hle m k hmk (by omega) (by omega)

theorem halfCost_split_exists {S n : Nat} (hn : n ≤ 2 ^ (S + 1) - 1) :
    ∃ m k, m + k = n ∧ m ≤ 2 ^ S ∧ k ≤ 2 ^ S - 1 ∧
      halfCost (S + 1) n = Fcost (rowOf (S + 1)) m + halfCost S k := by
  have hma := marginals_length (S + 1) (by omega)
  have hba := halfMarginals_length S
  simp only [Nat.add_sub_cancel] at hma
  have h1 : (1 : Nat) ≤ 2 ^ S := Nat.one_le_two_pow
  have hp : (2 : Nat) ^ (S + 1) = 2 ^ S * 2 := Nat.pow_succ 2 S
  obtain ⟨_, m, k, hmk, hm, hk, heq⟩ :=
    merged_prefix_is_min_split (fullMarginals (rowOf (S + 1)))
      (halfMarginals (rowsDownFrom S))
      (fullMarginals_NDec (rowOf_invariant (S + 1)).1 (rowOf_invariant (S + 1)).2)
      (halfMarginals_NDec S) n (by omega)
  exact ⟨m, k, hmk, by omega, by omega, by rw [halfCost_succ]; exact heq⟩

theorem halfReachIn_halfCost : ∀ (S n : Nat), n ≤ 2 ^ S - 1 →
    HalfReachIn n S (halfCost S n)
  | 0, n, hn => by
      have hn0 : n = 0 := by simpa using hn
      subst hn0
      exact HalfReachIn.zero 0 _
  | S + 1, n, hn => by
      obtain ⟨m, k, hmk, hm, hk, heq⟩ := halfCost_split_exists (S := S) (n := n) hn
      have hih : HalfReachIn k S (halfCost S k) := halfReachIn_halfCost S k hk
      rw [heq]
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      ·                                                                      

        have hkn : k = n := by omega
        subst hkn
        rw [Fcost_zero, Nat.zero_add]
        exact halfReach_mono_space (Nat.le_succ S) hih
      · have hex : ∃ t, ReachIn m (S + 1) t := by
          rcases Nat.eq_zero_or_pos S with rfl | hS
          · have hm1' : m = 1 := by
              have : (2 : Nat) ^ 0 = 1 := rfl
              omega
            subst hm1'
            exact ⟨1, RevPebbling.GameKnill.reachIn_one 1 (Nat.le_refl _)⟩
          · obtain ⟨j, rfl⟩ : ∃ j, S = j + 1 := ⟨S - 1, by omega⟩
            exact (reachIn_iff m j hm1).mpr hm
        have hr : ReachIn m (S + 1) (gameF m (S + 1)) := reachIn_gameF hex
        rw [gameF_eq_Fcost (S + 1) m (by omega) hm1 (by simpa using hm)] at hr
        have hc := halfReach_compose (m := m) (k := k) (S := S + 1)
          (tf := Fcost (rowOf (S + 1)) m) (th := halfCost S k)
          hm1 (by omega) hr (by simpa using hih)
        rwa [hmk] at hc

theorem halfCost_le_of_halfReachIn : ∀ (S : Nat) {n t : Nat},
    HalfReachIn n S t → halfCost S n ≤ t
  | 0, n, t, h => by
      have hz := eq_zero_of_halfReachIn_zero h
      subst hz
      simp [halfCost_zero]
  | S + 1, n, t, h => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [halfCost_zero]
      obtain ⟨m, tf, th, hm, hmn, hf, hh, htime⟩ :=
        halfReach_decompose hn (Nat.succ_le_succ (Nat.zero_le S)) h
      have hmle : m ≤ 2 ^ S := by simpa using le_two_pow_of_reachIn hm hf
      have hh' : HalfReachIn (n - m) S th := by simpa using hh
      have hkle : n - m ≤ 2 ^ S - 1 := le_two_pow_sub_one_of_halfReachIn S hh'
      have hgf : gameF m (S + 1) ≤ tf := gameF_le hf
      rw [gameF_eq_Fcost (S + 1) m (by omega) hm (by simpa using hmle)] at hgf
      have hih : halfCost S (n - m) ≤ th := halfCost_le_of_halfReachIn S hh'
      have hsplit := halfCost_le_split (S := S) (n := n) (m := m) (k := n - m)
        (by omega) hmle hkle
      omega

theorem gameH_eq_halfCost (S n : Nat) (hn : n ≤ 2 ^ S - 1) :
    gameH n S = halfCost S n :=
  Nat.le_antisymm (gameH_le (halfReachIn_halfCost S n hn))
    (halfCost_le_of_halfReachIn S
      (halfReachIn_gameH ⟨_, halfReachIn_halfCost S n hn⟩))

theorem gameT_eq_two_mul_halfCost (S n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ S - 1) :
    gameT n S = 2 * halfCost S n := by
  have hcomp : ∃ t, CompleteInAt n S t :=
    ⟨2 * halfCost S n,
      completeInAt_two_mul_of_halfReachIn hn1 (halfReachIn_halfCost S n hn)⟩
  rw [RevPebbling.HalfReach.gameT_eq_two_mul_gameH hcomp, ← gameH_bridge_eq hn1,
    gameH_eq_halfCost S n hn]

theorem countLe_halfMarginals (S x : Nat) (hx : 1 ≤ x) :
    countLe (halfMarginals (rowsDownFrom S)) x =
      predictedCount (rowsDownFrom S) x :=
  halfMarginals_countLe (rowsDownFrom S) x hx

def dCount : Nat → Nat → Nat
  | 0, _ => 0
  | S + 1, x => 1 + countLe (rowOf (S + 1)) (x / 2) + dCount S x

theorem dCount_one (x : Nat) : dCount 1 x = 1 := rfl

theorem predictedCount_rowsDownFrom (S x : Nat) :
    predictedCount (rowsDownFrom S) x = dCount S x := by
  induction S with
  | zero => rfl
  | succ S ih =>
      show 1 + countLe (rowOf (S + 1)) (x / 2)
          + predictedCount (rowsDownFrom S) x
        = 1 + countLe (rowOf (S + 1)) (x / 2) + dCount S x
      rw [ih]

theorem countLe_halfMarginals_eq_dCount (S x : Nat) (hx : 1 ≤ x) :
    countLe (halfMarginals (rowsDownFrom S)) x = dCount S x := by
  rw [countLe_halfMarginals S x hx, predictedCount_rowsDownFrom]

set_option maxRecDepth 8000 in

example : (List.range' 1 10).map (dCount 5)
    = [5, 15, 15, 25, 25, 28, 28, 30, 30, 31] := by decide

theorem Smin_eq_iff {n S : Nat} (hn : 1 ≤ n) (hS : 1 ≤ S) :
    Smin n = S ↔ 2 ^ (S - 1) ≤ n ∧ n ≤ 2 ^ S - 1 := by
  obtain ⟨hup, hmin⟩ := Smin_spec hn
  constructor
  · rintro rfl
    refine ⟨?_, hup⟩
    rcases Nat.lt_or_ge n (2 ^ (Smin n - 1)) with hlt | hge
    ·                                                                  
      obtain ⟨j, hj⟩ : ∃ j, Smin n = j + 1 := ⟨Smin n - 1, by omega⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      ·                                                             
        have : (2 : Nat) ^ (Smin n - 1) = 1 := by rw [hj]; rfl
        omega
      · have hle : n ≤ 2 ^ j - 1 := by
          have : Smin n - 1 = j := by omega
          rw [this] at hlt
          omega
        have := hmin j hj1 hle
        omega
    · exact hge
  · rintro ⟨hlo, hhi⟩
    have hle : Smin n ≤ S := hmin S hS hhi
    by_contra hne

    have hlt : Smin n ≤ S - 1 := by omega
    have hpow : (2 : Nat) ^ Smin n ≤ 2 ^ (S - 1) :=
      Nat.pow_le_pow_right (by omega) hlt
    have hone : (1 : Nat) ≤ 2 ^ (S - 1) := Nat.one_le_two_pow
    omega

theorem gameH_Smin (n : Nat) (hn : 1 ≤ n) :
    gameH n (Smin n) = halfCost (Smin n) n :=
  gameH_eq_halfCost (Smin n) n (Smin_spec hn).1

theorem gameT_Smin (n : Nat) (hn : 1 ≤ n) :
    gameT n (Smin n) = 2 * halfCost (Smin n) n :=
  gameT_eq_two_mul_halfCost (Smin n) n hn (Smin_spec hn).1

theorem gameT_of_interval {n S : Nat} (hn : 1 ≤ n) (hS : 1 ≤ S)
    (hlo : 2 ^ (S - 1) ≤ n) (hhi : n ≤ 2 ^ S - 1) :
    Smin n = S ∧ gameT n S = 2 * halfCost S n := by
  have hEq : Smin n = S := (Smin_eq_iff hn hS).mpr ⟨hlo, hhi⟩
  exact ⟨hEq, gameT_eq_two_mul_halfCost S n hn hhi⟩

set_option maxRecDepth 8000 in
unseal RevPebbling.DifferenceMergeProperty.smerge in

example : (List.range' 4 4).map (halfCost 3) = [5, 7, 9, 13] := by decide

example : Smin 5 = 3 ∧ gameT 5 3 = 2 * halfCost 3 5 :=
  gameT_of_interval (n := 5) (S := 3) (by omega) (by omega) (by omega) (by omega)

example (S : Nat) : gameH (2 ^ S - 1) S = sumF S := by
  rw [gameH_eq_halfCost S (2 ^ S - 1) (Nat.le_refl _), halfCost_full]

example (S : Nat) : gameH (2 ^ S - 1) S = sumF S := gameH_full S

unseal RevPebbling.DifferenceMergeProperty.smerge in

example : gameH 4 3 = 5 := by
  rw [gameH_eq_halfCost 3 4 (by omega)]
  decide

unseal RevPebbling.DifferenceMergeProperty.smerge in

example : gameT 4 3 = 10 := by
  rw [gameT_eq_two_mul_halfCost 3 4 (by omega) (by omega)]
  decide

#print axioms gameF_eq_Fcost
#print axioms halfCost_full
#print axioms halfCost_le_split
#print axioms halfCost_split_exists
#print axioms halfReachIn_halfCost
#print axioms halfCost_le_of_halfReachIn
#print axioms gameH_eq_halfCost
#print axioms gameT_eq_two_mul_halfCost
#print axioms Smin_eq_iff
#print axioms gameH_Smin
#print axioms gameT_Smin
#print axioms gameT_of_interval
#print axioms countLe_halfMarginals
#print axioms countLe_halfMarginals_eq_dCount

end RevPebbling.HalfReachQuantile
