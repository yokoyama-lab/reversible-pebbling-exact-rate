import RevPebbling.PebblingTheory
import Std

namespace RevPebbling.RLEPebble

open RevPebbling.PebblingTheory (deltaRowA)

abbrev RLERow := Array (Nat × Nat)

abbrev Ptr := Nat × Nat

def ptrVal (row : RLERow) (p : Ptr) : Option Nat :=
  if h : p.1 < row.size then some row[p.1].1 else none

def ptrRunLeft (row : RLERow) (p : Ptr) (big : Nat) : Nat :=
  if h : p.1 < row.size then row[p.1].2 - p.2 else big

def ptrAdvance (row : RLERow) (p : Ptr) (len : Nat) : Ptr := Id.run do
  let mut idx := p.1
  let mut off := p.2
  let mut rem := len
  for _ in [0:row.size + 1] do
    if rem == 0 then break
    if h : idx < row.size then
      let cnt := row[idx].2
      let step := min rem (cnt - off)
      off := off + step
      rem := rem - step
      if off == cnt then
        idx := idx + 1
        off := 0
    else break
  return (idx, off)

def rleAppend (row : RLERow) (v c : Nat) : RLERow :=
  if c == 0 then row
  else if h : 0 < row.size then
    let last := row[row.size - 1]
    if last.1 == v then row.set! (row.size - 1) (v, last.2 + c)
    else row.push (v, c)
  else row.push (v, c)

def nextRow (prev : RLERow) (s : Nat) : RLERow := Id.run do
  let nMax := 2 ^ (s - 1)
  let mut cur : RLERow := #[(2, 1)]                       
  let mut n := 2
  let mut pa : Ptr := (0, 0)                          
  let mut pb : Ptr := (0, 0)                                        
  let mut pc : Ptr := (0, 0)                        
  for _ in [0:nMax] do
    if n ≥ nMax then break
    let a := ptrVal prev pa
    let bc := match ptrVal cur pb, ptrVal prev pc with
      | some x, some y => some (x + y)
      | _, _ => none
    let caseA := match a, bc with
      | some av, some bv => decide (av ≤ bv)
      | some _, none => true
      | none, _ => false
    if caseA then
      let len := min (ptrRunLeft prev pa nMax) (nMax - n)
      cur := rleAppend cur (a.getD 0) len
      pa := ptrAdvance prev pa len
      n := n + len
    else
      match bc with
      | some bv =>

        let len := min (ptrRunLeft cur pb nMax)
                     (min (ptrRunLeft prev pc nMax) (nMax - n))
        cur := rleAppend cur bv len
        pb := ptrAdvance cur pb len
        pc := ptrAdvance prev pc len
        n := n + len
      | none => break                                
  return cur

def rleRows (sMax : Nat) : Array RLERow := Id.run do
  let mut rows : Array RLERow := #[#[]]
  for s in [2:sMax + 1] do
    rows := rows.push (nextRow rows.back! s)
  return rows

def rleF (row : RLERow) : Nat :=
  1 + row.foldl (fun acc vc => acc + vc.1 * vc.2) 0

def fRLE (S : Nat) : Nat := rleF ((rleRows S).back!)

def rleExpand (row : RLERow) : List Nat :=
  row.foldl (fun acc vc => acc ++ List.replicate vc.2 vc.1) []

theorem rle_agrees_with_dp :
    ((List.range 7).all fun s2 =>
      let S := s2 + 2
      rleExpand ((rleRows 8)[S - 1]!)
        == (deltaRowA 128 S).map (2 * ·)) = true := by
  native_decide

theorem rle_f_small :
    fRLE 2 = 3 ∧ fRLE 3 = 9 ∧ fRLE 4 = 25 ∧
    fRLE 5 = 71 ∧ fRLE 6 = 193 ∧ fRLE 7 = 531 := by
  native_decide

theorem c_le_2_6106_witness :
    3864271883997196147394945 * 10000 ^ 59 ≤ 26106 ^ 59 := by
  decide

def rleFpre (row : RLERow) (t : Nat) : Nat := Id.run do
  let mut left := t
  let mut acc := 1
  for h : i in [0:row.size] do
    let (v, c) := row[i]
    if left ≤ c then
      acc := acc + v * left
      left := 0
      break
    acc := acc + v * c
    left := left - c
  return acc

def gRLE (rows : Array RLERow) (p : Nat) : Nat :=
  rleFpre rows[p - 1]! (2 ^ (p - 2) - 1)

theorem g_rle_small :
    (let rows := rleRows 7
     [gRLE rows 3, gRLE rows 4, gRLE rows 5, gRLE rows 6, gRLE rows 7])
      = [3, 7, 21, 51, 145] := by native_decide

theorem f_logconcave_15_40 :
    (let rows := rleRows 40
     (List.range 24).all fun i =>
       let p := i + 15
       decide ((rleF rows[p + 1]!) * (rleF rows[p - 1]!) ≤
         (rleF rows[p]!) * (rleF rows[p]!))) = true := by
  native_decide

theorem g_reduction_inequality_15_40 :
    (let rows := rleRows 40
     (List.range 25).all fun i =>
       let p := i + 15
       decide ((gRLE rows (p + 1)) * (rleF rows[p - 2]!) ≤
         (gRLE rows p) * (rleF rows[p - 1]!))) = true := by
  native_decide

end RevPebbling.RLEPebble
