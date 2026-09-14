import RevPebbling

open Filter Topology

-- Explicit statement checks for the two asymptotic conclusions.
example : RevPebbling.BlockSim.c =
    (2 : ℝ) ^ (1 + RevPebbling.Final.kappaStar) :=
  RevPebbling.Final.c_eq_two_rpow_kappaStar

example : Tendsto (fun n : ℕ =>
    Real.log (RevPebbling.GameCompleteCost.gameT n (RevPebbling.RateTransfer.Smin n)) /
      Real.log n) atTop
    (𝓝 (Real.log RevPebbling.BlockSim.c / Real.log 2)) :=
  RevPebbling.RateTransferLow.tendsto_log_gameT_Smin

#print RevPebbling.BlockSim.c
#print RevPebbling.Final.kappaStar
#print RevPebbling.GameCompleteCost.gameT
#print RevPebbling.RateTransfer.Smin
#check @RevPebbling.Final.c_eq_two_rpow_kappaStar
#check @RevPebbling.KappaAttainment.exists_max
#check @RevPebbling.KappaEnclosure.kappaStar_enclosure
#check @RevPebbling.KappaEnclosure.c_decimal_bracket
#check @RevPebbling.RateTransferLow.tendsto_log_gameT_Smin
#check @RevPebbling.HalfReachQuantile.gameT_Smin
#check @RevPebbling.HalfReachDispersion.gameH_left_ge_of_dispersion
#print axioms RevPebbling.Final.c_eq_two_rpow_kappaStar
#print axioms RevPebbling.KappaAttainment.exists_max
#print axioms RevPebbling.KappaEnclosure.kappaStar_enclosure
#print axioms RevPebbling.KappaEnclosure.c_decimal_bracket
#print axioms RevPebbling.RateTransferLow.tendsto_log_gameT_Smin
#print axioms RevPebbling.HalfReachQuantile.gameT_Smin
#print axioms RevPebbling.HalfReachDispersion.gameH_left_ge_of_dispersion
