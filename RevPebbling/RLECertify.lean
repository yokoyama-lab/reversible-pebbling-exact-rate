import RevPebbling.RLEFix
import RevPebbling.RLEPebble
import RevPebbling.RowMax

namespace RevPebbling.RLECertify

open RevPebbling.RLEFix RevPebbling.RLEPebble RevPebbling.MergeFixUnique
open RevPebbling.CountRecursion RevPebbling.RowMax

def halve (A : Runs) : Runs := A.map (fun vc => (vc.1 / 2, vc.2))

def rowRuns (rows : Array RLERow) (S : Nat) : Runs :=
  halve (rows[S - 1]!).toList

def checkChainOpt (rows : Array RLERow) : Nat → Option Runs
  | 0 => if rowRuns rows 2 == [(1, 1)] then some (rowRuns rows 2) else none
  | k + 1 =>
      match checkChainOpt rows k with
      | none => none
      | some prev =>
          let cur := rowRuns rows (k + 3)
          if checkFix prev cur then some cur else none

theorem chain_sound (rows : Array RLERow) :
    ∀ k r, checkChainOpt rows k = some r → expand r = rowIter k
  | 0, r, h => by
      rw [checkChainOpt] at h
      by_cases hb : rowRuns rows 2 == [(1, 1)]
      · rw [if_pos hb] at h
        rw [← Option.some.inj h, beq_iff_eq.mp hb]
        rfl
      · rw [if_neg hb] at h; exact absurd h (by simp)
  | k + 1, r, h => by
      rw [checkChainOpt] at h
      rcases hprev : checkChainOpt rows k with _ | prev
      · rw [hprev] at h; exact absurd h (by simp)
      · rw [hprev] at h
        simp only at h
        by_cases hc : checkFix prev (rowRuns rows (k + 3))
        · rw [if_pos hc] at h
          have ih := chain_sound rows k prev hprev
          have hfix := mergeFix_of_checkFix hc
          rw [ih] at hfix
          rw [← Option.some.inj h]
          exact eq_rowIter_of_mergeFix hfix
        · rw [if_neg hc] at h; exact absurd h (by simp)

def runsSumSpec : Runs → Nat
  | [] => 0
  | (v, c) :: A => v * c + runsSumSpec A

def runsSum (A : Runs) : Nat := A.foldl (fun acc vc => acc + vc.1 * vc.2) 0

theorem runsSum_foldl : ∀ (A : Runs) (acc : Nat),
    A.foldl (fun acc vc => acc + vc.1 * vc.2) acc = acc + runsSumSpec A
  | [], acc => by simp [runsSumSpec]
  | (v, c) :: A, acc => by
      rw [List.foldl_cons, runsSum_foldl A (acc + v * c), runsSumSpec]
      omega

theorem runsSum_eq_spec (A : Runs) : runsSum A = runsSumSpec A := by
  rw [runsSum, runsSum_foldl]
  omega

theorem sum_replicate (c v : Nat) : (List.replicate c v).sum = v * c := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [List.replicate_succ, List.sum_cons, ih, Nat.mul_succ]
      omega

theorem expand_sum : ∀ (A : Runs), (expand A).sum = runsSum A
  | [] => rfl
  | (v, c) :: A => by
      rw [expand_cons, List.sum_append, sum_replicate, expand_sum A,
        runsSum_eq_spec, runsSum_eq_spec, runsSumSpec]

theorem fRow_eq_of_chain {rows : Array RLERow} {k : Nat} {r : Runs}
    (h : checkChainOpt rows k = some r) :
    fRow (k + 2) = 1 + 2 * runsSum r := by
  show 1 + 2 * (rowIter k).sum = _
  rw [← chain_sound rows k r h, expand_sum]

def checkValue (rows : Array RLERow) (k target : Nat) : Bool :=
  match checkChainOpt rows k with
  | none => false
  | some r => (1 + 2 * runsSum r == target) && (rleF rows.back! == target)

theorem fRow_of_checkValue {rows : Array RLERow} {k target : Nat}
    (h : checkValue rows k target = true) : fRow (k + 2) = target := by
  rw [checkValue] at h
  rcases hc : checkChainOpt rows k with _ | r
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [fRow_eq_of_chain hc, h.1]

theorem rleF_of_checkValue {rows : Array RLERow} {k target : Nat}
    (h : checkValue rows k target = true) : rleF rows.back! = target := by
  rw [checkValue] at h
  rcases hc : checkChainOpt rows k with _ | r
  · rw [hc] at h; exact absurd h (by simp)
  · rw [hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2

example : (checkChainOpt (rleRows 6) 4).isSome = true := by native_decide

theorem check_5 : checkValue (rleRows 5) 3 71 = true := by native_decide

theorem fRow_5 : fRow 5 = 71 := fRow_of_checkValue check_5

theorem check_6 : checkValue (rleRows 6) 4 193 = true := by native_decide

theorem fRow_6 : fRow 6 = 193 := fRow_of_checkValue check_6

theorem check_10 : checkValue (rleRows 10) 8 10279 = true := by native_decide

theorem fRow_10 : fRow 10 = 10279 := fRow_of_checkValue check_10

theorem check_20 : checkValue (rleRows 20) 18 160198215 = true := by
  native_decide

theorem fRow_20 : fRow 20 = 160198215 := fRow_of_checkValue check_20

theorem check_30 : checkValue (rleRows 30) 28 2156511484051 = true := by
  native_decide

theorem fRow_30 : fRow 30 = 2156511484051 := fRow_of_checkValue check_30

theorem check_40 : checkValue (rleRows 40) 38 27135538226996513 = true := by
  native_decide

theorem fRow_40 : fRow 40 = 27135538226996513 := fRow_of_checkValue check_40

theorem check_50 : checkValue (rleRows 50) 48 328129268250340571627 = true := by
  native_decide

theorem fRow_50 : fRow 50 = 328129268250340571627 := fRow_of_checkValue check_50

set_option maxHeartbeats 0 in

theorem check_60 :
    checkValue (rleRows 60) 58 3864271883997196147394945 = true := by
  native_decide

theorem fRow_60 : fRow 60 = 3864271883997196147394945 :=
  fRow_of_checkValue check_60

theorem fRLE_10 : fRLE 10 = 10279 := rleF_of_checkValue check_10

theorem fRLE_20 : fRLE 20 = 160198215 := rleF_of_checkValue check_20

theorem fRLE_30 : fRLE 30 = 2156511484051 := rleF_of_checkValue check_30

theorem fRLE_40 : fRLE 40 = 27135538226996513 := rleF_of_checkValue check_40

theorem fRLE_50 : fRLE 50 = 328129268250340571627 :=
  rleF_of_checkValue check_50

theorem fRLE_60 : fRLE 60 = 3864271883997196147394945 :=
  rleF_of_checkValue check_60

theorem fRLE_eq_fRow_10 : fRLE 10 = fRow 10 := by rw [fRLE_10, fRow_10]

theorem fRLE_eq_fRow_20 : fRLE 20 = fRow 20 := by rw [fRLE_20, fRow_20]

theorem fRLE_eq_fRow_30 : fRLE 30 = fRow 30 := by rw [fRLE_30, fRow_30]

theorem fRLE_eq_fRow_40 : fRLE 40 = fRow 40 := by rw [fRLE_40, fRow_40]

theorem fRLE_eq_fRow_50 : fRLE 50 = fRow 50 := by rw [fRLE_50, fRow_50]

theorem fRLE_eq_fRow_60 : fRLE 60 = fRow 60 := by rw [fRLE_60, fRow_60]

end RevPebbling.RLECertify
