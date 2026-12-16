module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Length-7 Quadratic Lift (`ρ₂ = 23/90`), `(7, 4)` Sparse Thinning (`γ = 2/3`), & Curvature Exclusion
-/

namespace Tier3Periodic.K7QuadAndThin

theorem k7_m4_measure_23_90 :
    (60 + 40 + 44 + 40 : Int) * 90 = 23 * (4 * 180) := by decide

theorem k7_alternating_third_diff_bound (s y0 y1 y3 y4 q : Int) (hs : 0 < s)
    (h0 : 0 ≤ y0 ∧ y0 < s) (h1 : 0 ≤ y1 ∧ y1 < s) (h3 : 0 ≤ y3 ∧ y3 < s) (h4 : 0 ≤ y4 ∧ y4 < s)
    (hmod : -y0 + 2 * y1 - 2 * y3 + y4 = q * (3 * s)) :
    q = 0 := by
  have htrich : q ≤ -1 ∨ q = 0 ∨ 1 ≤ q := by omega
  rcases htrich with hneg | rfl | hpos
  · have hm : 3 * s * q ≤ 3 * s * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega)
    have hneg1 : 3 * s * (-1) = -(3 * s) := Int.mul_neg_one (3 * s)
    have hcomm : q * (3 * s) = 3 * s * q := Int.mul_comm q (3 * s)
    omega
  · rfl
  · have hm : 3 * s * 1 ≤ 3 * s * q := Int.mul_le_mul_of_nonneg_left hpos (by omega)
    have hcomm : q * (3 * s) = 3 * s * q := Int.mul_comm q (3 * s)
    omega

def checkK7Mod4Congruence : Bool :=
  (List.range 4).all fun p0 =>
    (List.range 4).all fun p1 =>
      (List.range 4).all fun p2 =>
        let p3 := (p0 + p1 + 3 * p2 + 3) % 4
        let p4 := (p1 + p2 + 3 * p3 + 1) % 4
        let p5 := (p2 + p3 + 3 * p4 + 3) % 4
        (((p1 + 2 * p3 + p5) % 4) == 2) &&
        (p1 != 0 || p3 != 0 || p5 != 0)

theorem k7_mod4_congruence_all64 : checkK7Mod4Congruence = true := by decide

theorem quad_curvature_growth (a b c t : Int)
    (h1 : 0 ≤ a + b + c) (h2 : 0 ≤ a - b + c) (ht : 1 ≤ t * t) :
    (t * t - 1) * (-a) ≤ a + b * t + c * (t * t) := by
  have hid : a + b * t + c * (t * t) - (t * t - 1) * (-a) = (a + c) * (t * t) + b * t := by
    have h1a : (t * t - 1) * (-a) = -(a * (t * t)) + a := by
      rw [Int.sub_mul, Int.one_mul, Int.mul_neg, Int.mul_comm (t * t) a]
      omega
    have h2a : (a + c) * (t * t) = a * (t * t) + c * (t * t) := Int.add_mul a c (t * t)
    omega
  have hmul_sub_ge : 0 ≤ (a + c) * (t * t) + b * t := by
    have htrich : t ≤ -1 ∨ t = 0 ∨ 1 ≤ t := by omega
    rcases htrich with hneg | rfl | hpos
    · have hnt : 0 ≤ -t := by omega
      have hm1 : (-(a + c)) * (-t) ≤ (-b) * (-t) := Int.mul_le_mul_of_nonneg_right (by omega) hnt
      have hneg1 : (-(a + c)) * (-t) = -((a + c) * (-t)) := Int.neg_mul (a + c) (-t)
      have hbb : (-b) * (-t) = b * t := Int.neg_mul_neg b t
      have htt : 0 ≤ (-t) * ((-t) - 1) := Int.mul_nonneg hnt (by omega)
      have hid2 : (-t) * ((-t) - 1) = t * t - (-t) := by
        rw [Int.mul_sub, Int.mul_one, Int.neg_mul_neg]
      have hs : 0 ≤ (a + c) * (t * t - (-t)) := by rw [← hid2]; exact Int.mul_nonneg (by omega) htt
      have hmul : (a + c) * (t * t - (-t)) = (a + c) * (t * t) - (a + c) * (-t) := Int.mul_sub _ _ _
      omega
    · rw [Int.zero_mul] at ht
      omega
    · have ht0 : 0 ≤ t := by omega
      have hm1 : (-(a + c)) * t ≤ b * t := Int.mul_le_mul_of_nonneg_right (by omega) ht0
      have hneg1 : (-(a + c)) * t = -((a + c) * t) := Int.neg_mul (a + c) t
      have htt : 0 ≤ t * (t - 1) := Int.mul_nonneg ht0 (by omega)
      have hid2 : t * (t - 1) = t * t - t := by rw [Int.mul_sub, Int.mul_one]
      have hs : 0 ≤ (a + c) * (t * t - t) := by rw [← hid2]; exact Int.mul_nonneg (by omega) htt
      have hmul : (a + c) * (t * t - t) = (a + c) * (t * t) - (a + c) * t := Int.mul_sub _ _ _
      omega
  omega

theorem k7_odd_curvature_exceeds_one_twelfth (v : Int) :
    (180 < 36 * v → 15 * 1 < 3 * (3 * v)) ∧
    (180 < 180 * v → 180 < 12 * (15 * v)) := by
  constructor <;> intro h <;> omega

def checkK7ThinRank : Bool :=
  (List.range 2).all fun tm1 =>
    let t := tm1 + 1
    let b := (3 + t) / (t + 1)
    let rMax := t + 1 + 4 / b
    (List.range (rMax + 1)).all fun r =>
      if r < t + 2 then true
      else 3 * (r - t - 1) ≤ 2 * (r - 1)

theorem k7_thin_rank_gamma_two_thirds : checkK7ThinRank = true := by decide

end Tier3Periodic.K7QuadAndThin

end
