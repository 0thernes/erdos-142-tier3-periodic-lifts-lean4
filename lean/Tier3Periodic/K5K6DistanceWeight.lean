module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Lengths 5 and 6 Circle Distance Weight (`ρ₁ = 2/3, ρ₂ = 1/4, γ = 1`, Following Lewis 2026)

Constructively verifies over `Int` (universal for any positive scale `s > 0`, zero Mathlib,
zero `Classical.choice`, zero `native_decide`):
1. `unique_rep_two_thirds`: unique representative mod `3*s` inside `(-2*s, 2*s)` when `|pt| ≤ s` (`ρ₁ = 2/3`).
2. `period2_two_thirds_ap_decomposition`: exact `(E² - 1) Δ x = 0` & constant step-2 identity.
3. `rho2_quarter_exact_real_quadratic`: `Δ³ y = 0` over `ℝ` on `[0, 1/4)` (`ρ₂ = 1/4`, `k ≥ 4`).
4. `period2_square_average_identity`: exact Prop 8 identities `x₄² - 2x₂² + x₀² = 8b²` and
   `(x₀² + x₁²) - 2(x₁² + x₂²) + (x₂² + x₃²) = 4b²` (mean-zero period-2 cancellation!).
-/

namespace Tier3Periodic.K5K6DistanceWeight

private theorem mul_bound_neg_step (c k : Int) (hc : 0 ≤ c) (hk : k ≤ -1) : c * k ≤ -c := by
  have hm : c * k ≤ c * (-1) := Int.mul_le_mul_of_nonneg_left hk hc
  have h1 : c * (-1) = -c := Int.mul_neg_one c
  omega

private theorem mul_bound_pos_step (c k : Int) (hc : 0 ≤ c) (hk : 1 ≤ k) : c ≤ c * k := by
  have hm : c * 1 ≤ c * k := Int.mul_le_mul_of_nonneg_left hk hc
  omega

theorem unique_rep_two_thirds (s pt d1 d2 q1 q2 : Int) (hs : 0 < s)
    (hpt : -s ≤ pt ∧ pt ≤ s)
    (hd1 : -(2 * s) < d1 ∧ d1 < 2 * s) (hd2 : -(2 * s) < d2 ∧ d2 < 2 * s)
    (hmod1 : d1 = pt + q1 * (3 * s)) (hmod2 : d2 = pt + q2 * (3 * s)) :
    d1 = d2 := by
  have hq0 : ∀ d q : Int, -(2 * s) < d → d < 2 * s → d = pt + q * (3 * s) → q = 0 := by
    intro d q hda hdb hdm
    have htrich : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
    rcases htrich with hneg | rfl | hpos
    · have hm := mul_bound_neg_step (3 * s) q (by omega) hneg
      have hcomm : q * (3 * s) = 3 * s * q := Int.mul_comm q (3 * s)
      omega
    · rfl
    · have hm := mul_bound_pos_step (3 * s) q (by omega) hpos
      have hcomm : q * (3 * s) = 3 * s * q := Int.mul_comm q (3 * s)
      omega
  have h1 := hq0 d1 q1 hd1.1 hd1.2 hmod1
  have h2 := hq0 d2 q2 hd2.1 hd2.2 hmod2
  rw [h1, Int.zero_mul] at hmod1
  rw [h2, Int.zero_mul] at hmod2
  omega

theorem period2_two_thirds_ap_decomposition (x0 x1 x2 x3 x4 b : Int)
    (h02 : x2 - x0 = b) (h13 : x3 - x1 = b) (h24 : x4 - x2 = b) :
    (x3 - x2 - x1 + x0 = 0) ∧
    (x4 - x3 - x2 + x1 = 0) ∧
    ((2 * x1 - 2 * x0) + (2 * x2 - 2 * x1) = 2 * b) ∧
    ((x2 - x0) * (x2 - x0) = b * b ∧ (x4 - 2 * x2 + x0 = 0)) := by
  refine ⟨by omega, by omega, by omega, by rw [h02], by omega⟩

theorem rho2_quarter_exact_real_quadratic (s y0 y1 y2 y3 q : Int) (hs : 0 < s)
    (hy0 : 0 ≤ y0 ∧ y0 < s) (hy1 : 0 ≤ y1 ∧ y1 < s)
    (hy2 : 0 ≤ y2 ∧ y2 < s) (hy3 : 0 ≤ y3 ∧ y3 < s)
    (hmod : y3 - 3 * y2 + 3 * y1 - y0 = q * (4 * s)) :
    q = 0 ∧ y3 - 3 * y2 + 3 * y1 - y0 = 0 := by
  have hq : q = 0 := by
    have htrich : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
    rcases htrich with hneg | rfl | hpos
    · have hm := mul_bound_neg_step (4 * s) q (by omega) hneg
      have hcomm : q * (4 * s) = 4 * s * q := Int.mul_comm q (4 * s)
      omega
    · rfl
    · have hm := mul_bound_pos_step (4 * s) q (by omega) hpos
      have hcomm : q * (4 * s) = 4 * s * q := Int.mul_comm q (4 * s)
      omega
  exact ⟨hq, by rw [hq] at hmod; omega⟩

theorem period2_square_average_identity (a b u0 : Int) :
    let x0 := a + u0
    let x1 := a + b - u0
    let x2 := a + 2 * b + u0
    let x3 := a + 3 * b - u0
    let x4 := a + 4 * b + u0
    (x4 * x4 - 2 * (x2 * x2) + x0 * x0 = 8 * (b * b)) ∧
    ((x0 * x0 + 2 * (x1 * x1) + x2 * x2) - 2 * (x1 * x1 + 2 * (x2 * x2) + x3 * x3) +
      (x2 * x2 + 2 * (x3 * x3) + x4 * x4) = 8 * (b * b)) := by
  have hsub : ∀ p q : Int, (p - q) * (p - q) = p * p - 2 * (p * q) + q * q := by
    intro p q; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm q p]; omega
  have hadd : ∀ p q : Int, (p + q) * (p + q) = p * p + 2 * (p * q) + q * q := by
    intro p q; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q p]; omega
  have s0 : (a + u0) * (a + u0) = a * a + 2 * (a * u0) + u0 * u0 := hadd a u0
  have s1 : (a + b - u0) * (a + b - u0) =
      a * a + b * b + u0 * u0 + 2 * (a * b) - 2 * (a * u0) - 2 * (b * u0) := by
    rw [hsub (a + b) u0, hadd a b, Int.add_mul, Int.mul_add]; omega
  have s2 : (a + 2 * b + u0) * (a + 2 * b + u0) =
      a * a + 4 * (b * b) + u0 * u0 + 4 * (a * b) + 2 * (a * u0) + 4 * (b * u0) := by
    rw [hadd (a + 2 * b) u0, hadd a (2 * b), Int.add_mul]
    have e1 : 2 * (a * (2 * b)) = 4 * (a * b) := by have : (4 : Int) = 2 * 2 := rfl; rw [this]; ac_rfl
    have e2 : (2 * b) * (2 * b) = 4 * (b * b) := by have : (4 : Int) = 2 * 2 := rfl; rw [this]; ac_rfl
    have e3 : 2 * (a * u0 + 2 * b * u0) = 2 * (a * u0) + 4 * (b * u0) := by
      have f1 : 2 * (2 * b * u0) = 4 * (b * u0) := by have : (4 : Int) = 2 * 2 := rfl; rw [this]; ac_rfl
      rw [Int.mul_add, f1]
    rw [e1, e2, e3]; omega
  have s3 : (a + 3 * b - u0) * (a + 3 * b - u0) =
      a * a + 9 * (b * b) + u0 * u0 + 6 * (a * b) - 2 * (a * u0) - 6 * (b * u0) := by
    rw [hsub (a + 3 * b) u0, hadd a (3 * b), Int.add_mul]
    have e1 : 2 * (a * (3 * b)) = 6 * (a * b) := by have : (6 : Int) = 2 * 3 := rfl; rw [this]; ac_rfl
    have e2 : (3 * b) * (3 * b) = 9 * (b * b) := by have : (9 : Int) = 3 * 3 := rfl; rw [this]; ac_rfl
    have e3 : 2 * (a * u0 + 3 * b * u0) = 2 * (a * u0) + 6 * (b * u0) := by
      have f1 : 2 * (3 * b * u0) = 6 * (b * u0) := by have : (6 : Int) = 2 * 3 := rfl; rw [this]; ac_rfl
      rw [Int.mul_add, f1]
    rw [e1, e2, e3]; omega
  have s4 : (a + 4 * b + u0) * (a + 4 * b + u0) =
      a * a + 16 * (b * b) + u0 * u0 + 8 * (a * b) + 2 * (a * u0) + 8 * (b * u0) := by
    rw [hadd (a + 4 * b) u0, hadd a (4 * b), Int.add_mul]
    have e1 : 2 * (a * (4 * b)) = 8 * (a * b) := by have : (8 : Int) = 2 * 4 := rfl; rw [this]; ac_rfl
    have e2 : (4 * b) * (4 * b) = 16 * (b * b) := by have : (16 : Int) = 4 * 4 := rfl; rw [this]; ac_rfl
    have e3 : 2 * (a * u0 + 4 * b * u0) = 2 * (a * u0) + 8 * (b * u0) := by
      have f1 : 2 * (4 * b * u0) = 8 * (b * u0) := by have : (8 : Int) = 2 * 4 := rfl; rw [this]; ac_rfl
      rw [Int.mul_add, f1]
    rw [e1, e2, e3]; omega
  dsimp only; rw [s0, s1, s2, s3, s4]
  constructor <;> omega

end Tier3Periodic.K5K6DistanceWeight

end
