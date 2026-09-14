import RevPebbling.HpkResolved
import RevPebbling.AttainSplit
import RevPebbling.ReachLimit
import RevPebbling.GameLinearLower

namespace RevPebbling.RowExact

open RevPebbling.PebblingFoundations RevPebbling.GameReach RevPebbling.GameCost
open RevPebbling.LiftAbove RevPebbling.CutOptimal RevPebbling.CutLower
open RevPebbling.CutFull RevPebbling.CutTime RevPebbling.CutUpperFix
open RevPebbling.UpperPeak RevPebbling.HpkResolved
open RevPebbling.CountRecursion RevPebbling.DifferenceMergeProperty
open RevPebbling.KnillUnique RevPebbling.KnillObs RevPebbling.ReachLimit
open RevPebbling.GameLinearLower RevPebbling.AttainSplit
open RevPebbling.GameDecomposition RevPebbling.GameGap RevPebbling.RowMax
open RevPebbling.GameKnill RevPebbling.CutUpper

theorem reachIn_lower_suffix {n S a x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hfirst : firstOn (execB (emptyBoard n) (s.take a)) = some x)
    (hpk : maxOnes (doneBoard (x + 1)) (keepBelow (x + 1) (s.drop a)) ≤ S) :
    ∃ t, ReachIn (x + 1) S t := by
  set b₀ := execB (emptyBoard n) (s.take a) with hb₀
  set t := keepBelow (x + 1) (s.drop a) with ht
  have hlow : b₀.take (x + 1) = doneBoard (x + 1) :=
    lower_cfg_eq_doneBoard (by omega) hfirst
  have hsuf : legalB b₀ (s.drop a) = true := by
    have h := hleg
    rw [← List.take_append_drop a s, legal_append, Bool.and_eq_true] at h
    exact h.2
  have hlegT : legalB (doneBoard (x + 1)) t = true := by
    have h := legalB_keepBelow (x + 1) (s.drop a) b₀ hsuf
    rwa [hlow] at h
  have hexT : execB (doneBoard (x + 1)) t = emptyBoard (x + 1) := by
    have h := execB_keepBelow (x + 1) (s.drop a) b₀
    rw [hlow] at h
    rw [← h]
    have hfull : execB b₀ (s.drop a) = doneBoard n := by
      rw [hb₀, ← exec_append, List.take_append_drop]
      exact hex
    rw [hfull, doneBoard_take hx]
  have hlegR : legalB (emptyBoard (x + 1)) t.reverse = true := by
    have h := legal_reverse (doneBoard (x + 1)) t hlegT
    rwa [hexT] at h
  have hexR : execB (emptyBoard (x + 1)) t.reverse = doneBoard (x + 1) := by
    have h := exec_reverse_cancel (doneBoard (x + 1)) t
    rwa [hexT] at h
  have hpkR : maxOnes (emptyBoard (x + 1)) t.reverse ≤ S := by
    have h := maxOnes_reverse (doneBoard (x + 1)) t
    rw [hexT] at h
    omega
  refine ⟨t.reverse.length, t.reverse, Nat.le_refl _, ?_, hlegR, hexR, hpkR⟩
  intro i hi
  have hi' : i ∈ t := by simpa using hi
  have := List.of_mem_filter hi'
  simpa using this

theorem reachIn_upper {n S x : Nat} {s : List Nat}
    (hx : x + 1 < n)
    (hr : ∀ i ∈ s, i < n)
    (hleg : legalB (emptyBoard n) s = true)
    (hex : execB (emptyBoard n) s = doneBoard n)
    (hupk : maxOnes (List.replicate (n - (x + 1)) false) (shiftAbove x s) ≤ S) :
    ∃ t, ReachIn (n - (x + 1)) S t := by
  have hdrop : (emptyBoard n).drop (x + 1) = emptyBoard (n - (x + 1)) := by
    show (List.replicate n false).drop (x + 1) = List.replicate (n - (x + 1)) false
    exact drop_replicate n (x + 1) false
  refine ⟨(shiftAbove x s).length, shiftAbove x s, Nat.le_refl _, ?_, ?_, ?_, hupk⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have hif := List.mem_filter.mp hi
    have h1 := hr i hif.1
    have h2 : x < i := by simpa using hif.2
    omega
  · have h := legalB_shiftAbove x s (emptyBoard n) hleg
    rwa [hdrop] at h
  · have h := execB_shiftAbove x s (emptyBoard n)
    rw [hex, hdrop] at h
    rw [← h, doneBoard_drop hx]

theorem lowerRowExact_zero : LowerRowExact 0 := by
  intro m h1 h2
  have hp : (2:Nat) ^ (0 + 1) = 2 := rfl
  rw [hp] at h2
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · rw [gameF_one 2 (by omega), Fpre_one]
  · have hle : gameF 2 2 ≤ Fpre (rowIter 0) 2 := gameF_le_Fpre 0 2 (by omega) (by omega)
    have hge := three_le_gameF_two
    have hf : Fpre (rowIter 0) 2 = 3 := rfl
    show gameF 2 2 = Fpre (rowIter 0) 2
    omega

theorem ge_row_of_lower {s : Nat} (hs : LowerRowExact s) :
    ∀ m, 1 ≤ m → m ≤ 2 ^ (s + 2) →
      Fpre (rowIter (s + 1)) m ≤ gameF m (s + 3) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro h1 h2
    rcases Nat.lt_or_ge m 2 with hlt2 | hge2
    ·            
      have hm : m = 1 := by omega
      subst hm
      rw [Fpre_one, gameF_one (s + 3) (by omega)]
    rcases Nat.lt_or_ge m (s + 4) with hlin | hbig
    ·                                              
      rw [Fpre_linear (s + 1) m h1 (by omega), gameF_linear h1 (by omega)]

    have hne : ∃ t, ReachIn m (s + 3) t := (reachIn_iff m (s + 1) h1).mpr h2
    obtain ⟨p, hlen, hr, hleg, hex, hpk⟩ := reachIn_gameF hne
    by_cases hsmall : maxOnes (emptyBoard m) p ≤ s + 2
    ·                                                             
      have hr2 : ReachIn m (s + 2) p.length := ⟨p, Nat.le_refl _, hr, hleg, hex, hsmall⟩
      have hmle : m ≤ 2 ^ (s + 1) := (reachIn_iff m s h1).mp ⟨_, hr2⟩
      have heq := hs m h1 hmle
      have hg := gameF_le hr2
      have hmono := Fpre_antitone_space s m hmle
      omega
    ·                                                         
      have hpeak : maxOnes (emptyBoard m) p = (s + 2) + 1 := by omega
      have hrec0 := gameF_recursion_ge_final (S := s + 2) (n := m) (s := p)
        (by omega) (by omega) hr hleg hex hpeak hlen

      have hrec : gameF (cutFull m (s + 2) p + 1) (s + 3)
          + gameF (cutFull m (s + 2) p + 1) (s + 2)
          + gameF (m - (cutFull m (s + 2) p + 1)) (s + 2)
          ≤ gameF m (s + 3) := hrec0
      have hxlt : cutFull m (s + 2) p + 1 < m := cutFull_lt (by omega) (by omega)
      obtain ⟨a, hafull, ha⟩ := cutFull_attained (exists_full_time hpeak)
      have hpkl := hpk_at_full_cut (x := cutFull m (s + 2) p) (a := a)
        (by omega) (by omega) hr hleg hex (Nat.le_of_eq hpeak) hlen hafull ha
      have hxle : cutFull m (s + 2) p + 1 ≤ 2 ^ (s + 1) :=
        (reachIn_iff _ s (by omega)).mp
          (reachIn_lower_suffix hxlt hleg hex ha hpkl)
      have hkle : m - (cutFull m (s + 2) p + 1) ≤ 2 ^ (s + 1) :=
        (reachIn_iff _ s (by omega)).mp
          (reachIn_upper hxlt hr hleg hex
            (upper_peak_le (Nat.le_of_eq hpeak) hfull_cutFull))

      have e1 : Fpre (rowIter (s + 1)) (cutFull m (s + 2) p + 1)
          ≤ gameF (cutFull m (s + 2) p + 1) (s + 3) :=
        ih _ (by omega) (by omega) (by omega)
      have e2 := hs (cutFull m (s + 2) p + 1) (by omega) hxle
      have e3 := hs (m - (cutFull m (s + 2) p + 1)) (by omega) hkle

      obtain ⟨hsort, hpos⟩ := rowIter_invariant s
      have hgen : (gen (rowIter s) (2 * (rowIter s).length)).1 = rowIter (s + 1) := rfl
      have hlenr := rowIter_length s
      have hsplit := (gen_solvesKnill (rowIter s) hsort hpos).le
        (m - (cutFull m (s + 2) p + 1) - 1) (cutFull m (s + 2) p)
        (by omega) (by omega)
      rw [hgen, show m - (cutFull m (s + 2) p + 1) - 1 + cutFull m (s + 2) p + 2 = m
            from by omega,
          show m - (cutFull m (s + 2) p + 1) - 1 + 1
            = m - (cutFull m (s + 2) p + 1) from by omega] at hsplit
      omega

theorem lowerRowExact_succ {s : Nat} (hs : LowerRowExact s) :
    LowerRowExact (s + 1) := by
  intro m h1 h2
  refine Nat.le_antisymm (gameF_le_Fpre (s + 1) m h1 h2) ?_
  exact ge_row_of_lower hs m h1 h2

theorem lowerRowExact_all : ∀ s, LowerRowExact s
  | 0 => lowerRowExact_zero
  | s + 1 => lowerRowExact_succ (lowerRowExact_all s)

theorem gameF_eq_row (s m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 2 ^ (s + 1)) :
    gameF m (s + 2) = Fpre (rowIter s) m :=
  lowerRowExact_all s m h1 h2

theorem gameOptimal_holds : GameOptimal := by
  intro s
  have h := gameF_eq_row s (2 ^ (s + 1)) (two_pow_ge_one (s + 1)) (Nat.le_refl _)
  rw [h, Fpre_reach_limit s]

theorem gameAttain_holds : GameAttain := by
  intro s n h2 hN
  have hlenr := rowIter_length s
  have hpow := two_pow_ge_one (s + 1)
  obtain ⟨hsort, hpos⟩ := rowIter_invariant s
  have hgen : (gen (rowIter s) (2 * (rowIter s).length)).1 = rowIter (s + 1) := rfl
  obtain ⟨k, l, hkl, hk, hl, hval⟩ :=
    (gen_solvesKnill (rowIter s) hsort hpos).attain n h2 hN
  rw [hgen] at hval
  refine ⟨k, l, hkl, hk, hl, ?_⟩
  rw [gameF_eq_row (s + 1) n (by omega) (by omega),
      gameF_eq_row (s + 1) (l + 1) (by omega) (by omega)]
  exact hval

theorem gameF_eq_fRow_all (s : Nat) : gameF (2 ^ (s + 1)) (s + 2) = fRow (s + 2) := by
  rw [gameF_eq_row s (2 ^ (s + 1)) (two_pow_ge_one (s + 1)) (Nat.le_refl _)]
  exact Fpre_reach_limit s

theorem gameF_eq_row_sum_all (s : Nat) :
    gameF (2 ^ (s + 1)) (s + 2) = 1 + 2 * (rowIter s).sum :=
  gameF_eq_fRow_all s

example : gameF 4 3 = 9 := by
  have h : gameF 4 3 = Fpre (rowIter 1) 4 := gameF_eq_row 1 4 (by omega) (by omega)
  have v : Fpre (rowIter 1) 4 = 9 := by decide
  omega

example : gameF 8 4 = 25 := by
  have h : gameF 8 4 = Fpre (rowIter 2) 8 := gameF_eq_row 2 8 (by omega) (by omega)
  have v : Fpre (rowIter 2) 8 = 25 := by decide
  omega

example : gameF 16 5 = 71 := by
  have h : gameF 16 5 = Fpre (rowIter 3) 16 := gameF_eq_row 3 16 (by omega) (by omega)
  have v : Fpre (rowIter 3) 16 = 71 := by decide
  omega

example : gameF 5 5 = 9 := by
  have h : gameF 5 5 = Fpre (rowIter 3) 5 := gameF_eq_row 3 5 (by omega) (by omega)
  have v : Fpre (rowIter 3) 5 = 9 := by decide
  omega

example : gameF 12 5 = 39 := by
  have h : gameF 12 5 = Fpre (rowIter 3) 12 := gameF_eq_row 3 12 (by omega) (by omega)
  have v : Fpre (rowIter 3) 12 = 39 := by decide
  omega

end RevPebbling.RowExact
