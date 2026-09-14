import RevPebbling.GameCompleteCost
import RevPebbling.HalfReachRecurrence

namespace RevPebbling.HalfReachBridge

open RevPebbling.PebblingFoundations
open RevPebbling.HalfReachRecurrence
open RevPebbling.GameCompleteCost

noncomputable def gameH (n p : Nat) : Nat := sInf {t | HalfReachIn n p t}

theorem gameH_le {n p t : Nat} (h : HalfReachIn n p t) : gameH n p ≤ t :=
  Nat.sInf_le h

theorem halfReachIn_gameH {n p : Nat} (h : ∃ t, HalfReachIn n p t) :
    HalfReachIn n p (gameH n p) :=
  Nat.sInf_mem h

theorem completeInAt_two_mul_of_halfReachIn {n p t : Nat} (hn : 1 ≤ n)
    (h : HalfReachIn n p t) : CompleteInAt n p (2 * t) := by
  rcases h with hzero | ⟨s, hlen, hr, hleg, hend, hpk⟩
  · omega
  · obtain ⟨hlegal, hexec, hpeak, hcover⟩ :=
      roundtrip_complete n s (n - 1) hleg hend
    refine ⟨s ++ s.reverse, ?_, ?_, hlegal, hexec, ?_, ?_⟩
    · simp only [List.length_append, List.length_reverse]
      omega
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hr i hi
      · exact hr i (by simpa using hi)
    · simpa [RevPebbling.GameReach.emptyBoard] using hpeak.trans_le hpk
    · simpa [RevPebbling.GameReach.emptyBoard] using
        hcover (n - 1) (Nat.le_refl _)

theorem gameT_le_two_mul_gameH {n p : Nat} (hn : 1 ≤ n)
    (h : ∃ t, HalfReachIn n p t) : gameT n p ≤ 2 * gameH n p := by
  exact gameT_le (completeInAt_two_mul_of_halfReachIn hn (halfReachIn_gameH h))

end RevPebbling.HalfReachBridge
