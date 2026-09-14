import RevPebbling.CapAndSelfClosing
import RevPebbling.BalanceIdentity
import RevPebbling.Subsolution

namespace RevPebbling.Shape

open Real

def cap (S : ℕ) : ℕ := 2 ^ (S - 1) - 1

noncomputable def Psi (I : ℝ → ℝ) (X : ℕ → ℝ) (S v : ℕ) : ℕ :=
  ⌊(cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log v / Real.log 2))))⌋₊

theorem Psi_eq_cap {I : ℝ → ℝ} {X : ℕ → ℝ} {S v : ℕ}
    (hI : I (X S - (Real.log v / Real.log 2)) = 0) :
    Psi I X S v = cap S := by
  unfold Psi
  rw [hI, neg_zero, Real.rpow_zero, mul_one, Nat.floor_natCast]

theorem cap_step_Psi {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ}
    (hv : I (X (S + 1) - (Real.log v / Real.log 2)) = 0)
    (hvp : I (X S - (Real.log v / Real.log 2)) = 0)
    (hu : I (X S - (Real.log u / Real.log 2)) = 0)
    (hw : I (X (S + 1) - (Real.log w / Real.log 2)) = 0) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  rw [Psi_eq_cap hv, Psi_eq_cap hvp, Psi_eq_cap hu, Psi_eq_cap hw]
  rcases S with _ | n
  ·                                                           
    simp [cap]
  ·                                                               

    have hmono : cap (n + 1) ≤ cap (n + 2) := by
      unfold cap
      have : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using Nat.sub_le_sub_right this 1
    have h : cap (n + 2) ≤ 1 + cap (n + 1) + cap (n + 1) := by
      unfold cap
      simpa using RevPebbling.CapAndSelfClosing.cap_step_le n
    rw [Nat.min_eq_left hmono]
    exact h

theorem self_closing_step_Psi {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ}
    (hle : (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))
        ≤ (cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log v / Real.log 2))))) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  have h : Psi I X (S + 1) v ≤ Psi I X S v := Nat.floor_le_floor hle
  omega

theorem nat_floor_absorb {x y₁ y_m μ : ℝ} (hx : 0 ≤ x) (hy₁ : 0 ≤ y₁) (hym : 0 ≤ y_m)
    (hμx : 1 ≤ μ * x) (hreal : x * (1 + μ) ≤ y₁ + y_m) :
    ⌊x⌋₊ ≤ 1 + ⌊y₁⌋₊ + ⌊y_m⌋₊ := by
  have hint := RevPebbling.FloorAbsorb.floor_absorb hμx hreal
  have e1 : (⌊x⌋₊ : ℤ) = ⌊x⌋ := Int.natCast_floor_eq_floor hx
  have e2 : (⌊y₁⌋₊ : ℤ) = ⌊y₁⌋ := Int.natCast_floor_eq_floor hy₁
  have e3 : (⌊y_m⌋₊ : ℤ) = ⌊y_m⌋ := Int.natCast_floor_eq_floor hym
  have : (⌊x⌋₊ : ℤ) ≤ 1 + (⌊y₁⌋₊ : ℤ) + (⌊y_m⌋₊ : ℤ) := by
    rw [e1, e2, e3]; exact hint
  exact_mod_cast this

theorem margin_step_Psi {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ} {μ : ℝ}
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
            * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))))
    (hreal : ((cap (S + 1) : ℝ)
              * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))) * (1 + μ)
        ≤ (cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log v / Real.log 2))))
          + min ((cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log u / Real.log 2)))))
              ((cap (S + 1) : ℝ)
                * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log w / Real.log 2)))))) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  have hpos : ∀ (T z : ℕ), (0 : ℝ) ≤ (cap T : ℝ)
      * (2 : ℝ) ^ (-(I (X T - (Real.log z / Real.log 2)))) := by
    intro T z
    exact mul_nonneg (Nat.cast_nonneg _)
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hmin0 : (0 : ℝ) ≤ min ((cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log u / Real.log 2)))))
      ((cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log w / Real.log 2))))) :=
    le_min (hpos S u) (hpos (S + 1) w)
  have h := nat_floor_absorb (hpos (S + 1) v) (hpos S v) hmin0 hμx hreal
  have hfm : ⌊min ((cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log u / Real.log 2)))))
      ((cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log w / Real.log 2)))))⌋₊
      = min (Psi I X S u) (Psi I X (S + 1) w) := by
    unfold Psi
    rcases le_total ((cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log u / Real.log 2)))))
        ((cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log w / Real.log 2))))) with hle | hle
    · rw [min_eq_left hle, min_eq_left (Nat.floor_le_floor hle)]
    · rw [min_eq_right hle, min_eq_right (Nat.floor_le_floor hle)]
  rw [hfm] at h
  exact h

theorem self_closing_hyp {I : ℝ → ℝ} {X : ℕ → ℝ} {S v : ℕ}
    (hcapS : 0 < (cap S : ℝ)) (hcapS1 : 0 < (cap (S + 1) : ℝ))
    (hΘ : Real.log ((cap (S + 1) : ℝ) / (cap S : ℝ)) / Real.log 2
        ≤ I (X (S + 1) - (Real.log v / Real.log 2))
          - I (X S - (Real.log v / Real.log 2))) :
    (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))
      ≤ (cap S : ℝ) * (2 : ℝ) ^ (-(I (X S - (Real.log v / Real.log 2)))) := by
  set a := I (X (S + 1) - (Real.log v / Real.log 2)) with ha
  set b := I (X S - (Real.log v / Real.log 2)) with hb

  have hkey : (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(a - b)) ≤ (cap S : ℝ) :=
    RevPebbling.CapAndSelfClosing.self_closing hcapS1 hcapS hΘ

  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-b) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hkey (le_of_lt hpos)

  have hsplit : (2 : ℝ) ^ (-(a - b)) * (2 : ℝ) ^ (-b) = (2 : ℝ) ^ (-a) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  calc (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-a)
      = (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(a - b)) * (2 : ℝ) ^ (-b) := by
        rw [mul_assoc, hsplit]
    _ ≤ (cap S : ℝ) * (2 : ℝ) ^ (-b) := hmul

theorem self_closing_step_of_transfer {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ}
    (hcapS : 0 < (cap S : ℝ)) (hcapS1 : 0 < (cap (S + 1) : ℝ))
    (hΘ : Real.log ((cap (S + 1) : ℝ) / (cap S : ℝ)) / Real.log 2
        ≤ I (X (S + 1) - (Real.log v / Real.log 2))
          - I (X S - (Real.log v / Real.log 2))) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) :=
  self_closing_step_Psi (self_closing_hyp hcapS hcapS1 hΘ)

noncomputable def Ihead (q_h H : ℝ) (ζ : ℝ) : ℝ :=
  if ζ ≤ 0 then 0 else if ζ ≤ H then q_h * ζ else q_h * H

@[simp] theorem Ihead_of_nonpos {q_h H ζ : ℝ} (h : ζ ≤ 0) : Ihead q_h H ζ = 0 := by
  unfold Ihead; simp [h]

theorem Ihead_of_mem {q_h H ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ ≤ H) :
    Ihead q_h H ζ = q_h * ζ := by
  unfold Ihead; simp [not_le.mpr h0, h1]

theorem cap_ratio_lt_half {S : ℕ} (hS : 2 ≤ S) :
    (cap S : ℝ) / (cap (S + 1) : ℝ) < 1 / 2 := by
  have h1 : (1 : ℕ) ≤ 2 ^ (S - 1) := Nat.one_le_two_pow
  have hpow : (2 : ℕ) ^ (S - 1) * 2 = 2 ^ S := by
    rw [← pow_succ]
    congr 1
    omega
  have hden : (0 : ℝ) < (cap (S + 1) : ℝ) := by
    have : 1 < 2 ^ S := by
      have : (2:ℕ) ^ 1 ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    unfold cap
    simp only [Nat.add_sub_cancel]
    exact_mod_cast Nat.sub_pos_of_lt this
  rw [div_lt_div_iff₀ hden (by norm_num)]
  unfold cap
  simp only [Nat.add_sub_cancel]
  have hnat : (2 ^ (S - 1) - 1) * 2 < 2 ^ S - 1 + (2 ^ S - 1) - (2 ^ S - 1) + (2 ^ S - 1) := by
    omega
  have : ((2 ^ (S - 1) - 1 : ℕ) : ℝ) * 2 < ((2 ^ S - 1 : ℕ) : ℝ) := by
    have hlt : (2 ^ (S - 1) - 1) * 2 < 2 ^ S - 1 := by omega
    exact_mod_cast hlt
  linarith

theorem band_real_margin {c0 μ ζ q_h : ℝ} (hc0 : 0 < c0)
    (hμ : (1 + μ) * (1 + 1 / (2 * c0)) ≤ (2 : ℝ) ^ (q_h * ζ)) :
    (2 * c0 + 1) * (2 : ℝ) ^ (-(q_h * ζ)) * (1 + μ) ≤ c0 + c0 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (q_h * ζ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2c0 : (0 : ℝ) < 2 * c0 := by linarith

  have key : (2 * c0 + 1) * (1 + μ) ≤ 2 * c0 * (2 : ℝ) ^ (q_h * ζ) := by
    have h := mul_le_mul_of_nonneg_left hμ (le_of_lt h2c0)
    have hid : 2 * c0 * ((1 + μ) * (1 + 1 / (2 * c0))) = (2 * c0 + 1) * (1 + μ) := by
      field_simp; try ring
    linarith [hid ▸ h]
  have hneg : (2 : ℝ) ^ (-(q_h * ζ)) = ((2 : ℝ) ^ (q_h * ζ))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  calc (2 * c0 + 1) * (2 : ℝ) ^ (-(q_h * ζ)) * (1 + μ)
      = ((2 * c0 + 1) * (1 + μ)) / (2 : ℝ) ^ (q_h * ζ) := by
        rw [hneg]; field_simp; try ring
    _ ≤ (2 * c0 * (2 : ℝ) ^ (q_h * ζ)) / (2 : ℝ) ^ (q_h * ζ) := by gcongr
    _ = c0 + c0 := by field_simp; try ring

theorem band_real_margin_of_linear {c0 μ ζ q_h : ℝ} (hc0 : 0 < c0)
    (hlin : (1 + μ) * (1 + 1 / (2 * c0)) ≤ 1 + q_h * ζ * Real.log 2) :
    (2 * c0 + 1) * (2 : ℝ) ^ (-(q_h * ζ)) * (1 + μ) ≤ c0 + c0 := by
  refine band_real_margin hc0 (le_trans hlin ?_)
  have := RevPebbling.BalanceIdentity.two_rpow_sub_one_ge (q_h * ζ)
  linarith

theorem cap_succ (S : ℕ) (hS : 1 ≤ S) : cap (S + 1) = 2 * cap S + 1 := by
  unfold cap
  have h1 : (1 : ℕ) ≤ 2 ^ (S - 1) := Nat.one_le_two_pow
  have hpow : (2 : ℕ) ^ (S - 1) * 2 = 2 ^ S := by
    rw [← pow_succ]; congr 1; omega
  simp only [Nat.add_sub_cancel]
  omega

noncomputable def idealMargin (a b c d : ℝ) : ℝ :=
  (2 : ℝ) ^ (a - (b + 1)) + min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d)) - 1

theorem step_of_idealMargin {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ} {μ : ℝ}
    (hS : 2 ≤ S)
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
            * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))))
    (hμ : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ)))
        ≤ 1 + idealMargin (I (X (S + 1) - (Real.log v / Real.log 2)))
              (I (X S - (Real.log v / Real.log 2)))
              (I (X S - (Real.log u / Real.log 2)))
              (I (X (S + 1) - (Real.log w / Real.log 2)))) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  set a := I (X (S + 1) - (Real.log v / Real.log 2)) with ha
  set b := I (X S - (Real.log v / Real.log 2)) with hb
  set c := I (X S - (Real.log u / Real.log 2)) with hc
  set d := I (X (S + 1) - (Real.log w / Real.log 2)) with hd
  have h1 : 1 ≤ cap S := by
    unfold cap
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc0 : (0 : ℝ) < (cap S : ℝ) := by exact_mod_cast h1
  have hsucc : (cap (S + 1) : ℝ) = 2 * (cap S : ℝ) + 1 := by
    have := cap_succ S (by omega)
    exact_mod_cast this

  set c0 := (cap S : ℝ) with hc0def
  have hP : (0 : ℝ) < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _

  have hmul : ∀ y : ℝ, (2 : ℝ) ^ (-a) * (2 : ℝ) ^ (a - y) = (2 : ℝ) ^ (-y) := by
    intro y
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hhalf : ∀ y : ℝ, (2 : ℝ) ^ (-(y + 1)) = (2 : ℝ) ^ (-y) / 2 := by
    intro y
    have hone : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    rw [show -(y + 1) = -y + (-1 : ℝ) by ring,
      Real.rpow_add (by norm_num : (0:ℝ) < 2), hone]
    ring

  have hμ' : (1 + μ) * (1 + 1 / (2 * c0))
      ≤ (2 : ℝ) ^ (a - (b + 1))
        + min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d)) := by
    unfold idealMargin at hμ; linarith
  refine margin_step_Psi hμx ?_
  rw [hsucc]

  have hid : 2 * c0 + 1 = 2 * c0 * (1 + 1 / (2 * c0)) := by field_simp
  have hbound : (2 * c0 + 1) * (2 : ℝ) ^ (-a) * (1 + μ)
      ≤ 2 * c0 * (2 : ℝ) ^ (-a)
        * ((2 : ℝ) ^ (a - (b + 1))
            + min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d))) := by
    have hnn : (0 : ℝ) ≤ 2 * c0 * (2 : ℝ) ^ (-a) := by positivity
    have := mul_le_mul_of_nonneg_left hμ' hnn
    calc (2 * c0 + 1) * (2 : ℝ) ^ (-a) * (1 + μ)
        = 2 * c0 * (2 : ℝ) ^ (-a) * ((1 + μ) * (1 + 1 / (2 * c0))) := by
          rw [hid]; ring
      _ ≤ _ := this

  have e1 : 2 * c0 * (2 : ℝ) ^ (-a) * (2 : ℝ) ^ (a - (b + 1)) = c0 * (2 : ℝ) ^ (-b) := by
    rw [mul_assoc, hmul (b + 1), hhalf b]; ring
  have e2 : 2 * c0 * (2 : ℝ) ^ (-a) * (2 : ℝ) ^ (a - (c + 1)) = c0 * (2 : ℝ) ^ (-c) := by
    rw [mul_assoc, hmul (c + 1), hhalf c]; ring
  have e3 : 2 * c0 * (2 : ℝ) ^ (-a) * (2 : ℝ) ^ (a - d) = 2 * c0 * (2 : ℝ) ^ (-d) := by
    rw [mul_assoc, hmul d]

  have hmnn : (0 : ℝ) ≤ 2 * c0 * (2 : ℝ) ^ (-a) := by positivity
  have hm1 : 2 * c0 * (2 : ℝ) ^ (-a)
        * min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d))
      ≤ c0 * (2 : ℝ) ^ (-c) := by
    rw [← e2]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hmnn
  have hm2 : 2 * c0 * (2 : ℝ) ^ (-a)
        * min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d))
      ≤ (2 * c0 + 1) * (2 : ℝ) ^ (-d) := by
    have hle : 2 * c0 * (2 : ℝ) ^ (-a)
          * min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d))
        ≤ 2 * c0 * (2 : ℝ) ^ (-d) := by
      rw [← e3]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hmnn
    have hd0 : (0 : ℝ) < (2 : ℝ) ^ (-d) := Real.rpow_pos_of_pos (by norm_num) _
    nlinarith
  have hmin : 2 * c0 * (2 : ℝ) ^ (-a)
        * min ((2 : ℝ) ^ (a - (c + 1))) ((2 : ℝ) ^ (a - d))
      ≤ min (c0 * (2 : ℝ) ^ (-c)) ((2 * c0 + 1) * (2 : ℝ) ^ (-d)) := le_min hm1 hm2
  nlinarith [hbound, e1, hmin]

theorem step_of_margin_lower {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ} {μ m : ℝ}
    (hS : 2 ≤ S)
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
            * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))))
    (hdef : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ))) ≤ 1 + m)
    (hm : m ≤ idealMargin (I (X (S + 1) - (Real.log v / Real.log 2)))
            (I (X S - (Real.log v / Real.log 2)))
            (I (X S - (Real.log u / Real.log 2)))
            (I (X (S + 1) - (Real.log w / Real.log 2)))) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) :=
  step_of_idealMargin hS hμx (le_trans hdef (by linarith))

theorem capped_children_step_Psi {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ} (hS : 1 ≤ S)
    (hv0 : 0 ≤ I (X (S + 1) - (Real.log v / Real.log 2)))
    (hvp : I (X S - (Real.log v / Real.log 2)) = 0)
    (hu : I (X S - (Real.log u / Real.log 2)) = 0)
    (hw : I (X (S + 1) - (Real.log w / Real.log 2)) ≤ 1) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  rw [Psi_eq_cap hvp, Psi_eq_cap hu]
  have hsucc : cap (S + 1) = 2 * cap S + 1 := cap_succ S hS

  have hvle : Psi I X (S + 1) v ≤ cap (S + 1) := by
    unfold Psi
    have hle1 : (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2)))) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ)) (by norm_num)
        (show -(I (X (S + 1) - (Real.log v / Real.log 2))) ≤ 0 by linarith)
      simpa using h
    have hcap : (0 : ℝ) ≤ (cap (S + 1) : ℝ) := Nat.cast_nonneg _
    have hmul : (cap (S + 1) : ℝ)
        * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))
        ≤ (cap (S + 1) : ℝ) := by nlinarith
    calc ⌊(cap (S + 1) : ℝ)
          * (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log v / Real.log 2))))⌋₊
        ≤ ⌊((cap (S + 1) : ℕ) : ℝ)⌋₊ := Nat.floor_le_floor hmul
      _ = cap (S + 1) := Nat.floor_natCast _

  have hwge : cap S ≤ Psi I X (S + 1) w := by
    unfold Psi
    refine Nat.le_floor ?_
    have hhalf : (2 : ℝ) ^ (-(1 : ℝ))
        ≤ (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log w / Real.log 2)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hval : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have hcap1 : (0 : ℝ) ≤ (cap (S + 1) : ℝ) := Nat.cast_nonneg _
    have hsucc' : (cap (S + 1) : ℝ) = 2 * (cap S : ℝ) + 1 := by exact_mod_cast hsucc
    calc (cap S : ℝ) ≤ (cap (S + 1) : ℝ) * (1 / 2) := by rw [hsucc']; linarith
      _ ≤ _ := by rw [← hval]; exact mul_le_mul_of_nonneg_left hhalf hcap1
  omega

theorem cap_step_half_Psi {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ} (hS : 1 ≤ S)
    (hv : I (X (S + 1) - (Real.log v / Real.log 2)) = 0)
    (hvp : I (X S - (Real.log v / Real.log 2)) = 0)
    (hu : I (X S - (Real.log u / Real.log 2)) = 0)
    (hw : I (X (S + 1) - (Real.log w / Real.log 2)) ≤ 1) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  rw [Psi_eq_cap hv, Psi_eq_cap hvp, Psi_eq_cap hu]
  have hsucc : cap (S + 1) = 2 * cap S + 1 := cap_succ S hS

  have hwge : cap S ≤ Psi I X (S + 1) w := by
    unfold Psi
    refine Nat.le_floor ?_
    have hhalf : (2 : ℝ) ^ (-(1 : ℝ))
        ≤ (2 : ℝ) ^ (-(I (X (S + 1) - (Real.log w / Real.log 2)))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hval : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have hcap1 : (0 : ℝ) ≤ (cap (S + 1) : ℝ) := Nat.cast_nonneg _
    have hsucc' : (cap (S + 1) : ℝ) = 2 * (cap S : ℝ) + 1 := by exact_mod_cast hsucc
    calc (cap S : ℝ) ≤ (cap (S + 1) : ℝ) * (1 / 2) := by rw [hsucc']; linarith
      _ ≤ _ := by rw [← hval]; exact mul_le_mul_of_nonneg_left hhalf hcap1
  omega

theorem band_step_Psi {I : ℝ → ℝ} {X : ℕ → ℝ} {S u w v : ℕ} {μ q_h ζ : ℝ}
    (hS : 2 ≤ S)
    (hIv : I (X (S + 1) - Real.log v / Real.log 2) = q_h * ζ)
    (hIvp : I (X S - Real.log v / Real.log 2) = 0)
    (hIu : I (X S - Real.log u / Real.log 2) = 0)
    (hIw : I (X (S + 1) - Real.log w / Real.log 2) ≤ 1)
    (hμ : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ))) ≤ (2 : ℝ) ^ (q_h * ζ))
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(q_h * ζ)))) :
    Psi I X (S + 1) v
      ≤ 1 + Psi I X S v + min (Psi I X S u) (Psi I X (S + 1) w) := by
  have h1 : 1 ≤ cap S := by
    unfold cap
    have h2 : (2 : ℕ) ^ 1 ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc0 : (0 : ℝ) < (cap S : ℝ) := by exact_mod_cast h1
  have hsucc : (cap (S + 1) : ℝ) = 2 * (cap S : ℝ) + 1 := by
    have := cap_succ S (by omega)
    exact_mod_cast this

  have hmain : (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(q_h * ζ)) * (1 + μ)
      ≤ (cap S : ℝ) + (cap S : ℝ) := by
    rw [hsucc]; exact band_real_margin hc0 hμ

  have hy3 : (cap S : ℝ)
      ≤ (cap (S + 1) : ℝ) * (2 : ℝ) ^ (-(I (X (S + 1) - Real.log w / Real.log 2))) := by
    have hhalf : (2 : ℝ) ^ (-(1 : ℝ))
        ≤ (2 : ℝ) ^ (-(I (X (S + 1) - Real.log w / Real.log 2))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hval : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    have hcap1 : (0 : ℝ) ≤ (cap (S + 1) : ℝ) := Nat.cast_nonneg _
    calc (cap S : ℝ) ≤ (cap (S + 1) : ℝ) * (1 / 2) := by rw [hsucc]; linarith
      _ ≤ _ := by rw [← hval]; exact mul_le_mul_of_nonneg_left hhalf hcap1
  refine margin_step_Psi (μ := μ) ?_ ?_
  · rw [hIv]; exact hμx
  · rw [hIv, hIvp, hIu]
    simp only [neg_zero, Real.rpow_zero, mul_one]
    rw [min_eq_left hy3]
    linarith [hmain]

theorem band_step_Ihead {X : ℕ → ℝ} {S u w v : ℕ} {μ q_h H lam : ℝ}
    (hS : 2 ≤ S) (hq : 0 < q_h) (hqH : 1 ≤ q_h * H)
    (hX : X (S + 1) = X S + lam)
    (hζpos : 0 < X (S + 1) - Real.log v / Real.log 2)
    (hζlam : X (S + 1) - Real.log v / Real.log 2 ≤ lam)
    (hlamH : lam ≤ H)
    (hu : X S ≤ Real.log u / Real.log 2)
    (hw : X (S + 1) - Real.log w / Real.log 2 ≤ 1 / q_h)
    (hμ : (1 + μ) * (1 + 1 / (2 * (cap S : ℝ)))
        ≤ (2 : ℝ) ^ (q_h * (X (S + 1) - Real.log v / Real.log 2)))
    (hμx : 1 ≤ μ * ((cap (S + 1) : ℝ)
        * (2 : ℝ) ^ (-(q_h * (X (S + 1) - Real.log v / Real.log 2))))) :
    Psi (Ihead q_h H) X (S + 1) v
      ≤ 1 + Psi (Ihead q_h H) X S v
        + min (Psi (Ihead q_h H) X S u) (Psi (Ihead q_h H) X (S + 1) w) := by

  have hIv : Ihead q_h H (X (S + 1) - Real.log v / Real.log 2)
      = q_h * (X (S + 1) - Real.log v / Real.log 2) :=
    Ihead_of_mem hζpos (le_trans hζlam hlamH)

  have hIvp : Ihead q_h H (X S - Real.log v / Real.log 2) = 0 := by
    apply Ihead_of_nonpos
    have : X S = X (S + 1) - lam := by rw [hX]; ring
    rw [this]; linarith

  have hIu : Ihead q_h H (X S - Real.log u / Real.log 2) = 0 :=
    Ihead_of_nonpos (by linarith)

  have hIw : Ihead q_h H (X (S + 1) - Real.log w / Real.log 2) ≤ 1 := by
    have hqζw : q_h * (X (S + 1) - Real.log w / Real.log 2) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hw (le_of_lt hq)
      rwa [mul_one_div, div_self (ne_of_gt hq)] at h
    have hζwH : X (S + 1) - Real.log w / Real.log 2 ≤ H := by
      have h2 : q_h * (X (S + 1) - Real.log w / Real.log 2) ≤ q_h * H :=
        le_trans hqζw hqH
      exact le_of_mul_le_mul_left h2 hq

    unfold Ihead
    split_ifs
    · norm_num
    · exact hqζw
  exact band_step_Psi hS hIv hIvp hIu hIw hμ hμx

theorem cap_eq_rowIter_length (s : ℕ) :
    cap (s + 2) = (RevPebbling.CountRecursion.rowIter s).length := by
  rw [RevPebbling.CountRecursion.rowIter_length]
  unfold cap
  simp

end RevPebbling.Shape
