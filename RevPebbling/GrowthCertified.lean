import RevPebbling.GrowthClosedForm
import RevPebbling.RLECertify

namespace RevPebbling.GrowthCertified

open RevPebbling.GrowthRate RevPebbling.RowMax RevPebbling.RLECertify
open RevPebbling.GrowthClosedForm

theorem growth_le_2_6224 (hsub : Submult fRow) :
    growth hsub pos_fRow ≤ 26224 / 10000 := by
  refine growth_le_ratio hsub pos_fRow (m := 49) (p := 26224) (q := 10000)
    (by omega) (by omega) ?_
  have h : fRow (49 + 1) = 328129268250340571627 := fRow_50
  rw [h]
  decide

theorem growth_le_2_6106 (hsub : Submult fRow) :
    growth hsub pos_fRow ≤ 26106 / 10000 := by
  refine growth_le_ratio hsub pos_fRow (m := 59) (p := 26106) (q := 10000)
    (by omega) (by omega) ?_
  have h : fRow (59 + 1) = 3864271883997196147394945 := fRow_60
  rw [h]
  exact RLEPebble.c_le_2_6106_witness

end RevPebbling.GrowthCertified
