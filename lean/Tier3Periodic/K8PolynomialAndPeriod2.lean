module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Length-8 Period-2 Quadratic Lift (`ρ₂ = 1/3`) & Quartic Polynomial Graph (`γ = 1/2`)
-/

namespace Tier3Periodic.K8PolynomialAndPeriod2

private theorem mul_bound_neg_step (c k : Int) (hc : 0 ≤ c) (hk : k ≤ -1) : c * k ≤ -c := by
  have hm : c * k ≤ c * (-1) := Int.mul_le_mul_of_nonneg_left hk hc
  have h1 : c * (-1) = -c := Int.mul_neg_one c
  omega

private theorem mul_bound_pos_step (c k : Int) (hc : 0 ≤ c) (hk : 1 ≤ k) : c ≤ c * k := by
  have hm : c * 1 ≤ c * k := Int.mul_le_mul_of_nonneg_left hk hc
  omega

theorem unique_rep_one_third_quad (s pt d1 d2 q1 q2 : Int) (hs : 0 < s)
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

def polyS (z : Int) : Int :=
  z * (z * (z * (z - 14) + 63) - 98)

def polyG (z : Int) : Int :=
  z * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7)

def polyR (z : Int) : Int :=
  z * (z * (z * (-56 * z + 784) - 3464) + 5040)

theorem prop10_quartic_degree_reduction (z : Int) :
    polyS z * polyS z - polyG z = polyR z := by
  let u : Int := z * (z - 7)
  have hu1 : (z - 1) * (z - 6) = u + 6 := by
    show (z - 1) * (z - 6) = z * (z - 7) + 6
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm z 6, Int.mul_comm z 7]; omega
  have hu2 : (z - 2) * (z - 5) = u + 10 := by
    show (z - 2) * (z - 5) = z * (z - 7) + 10
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm z 5, Int.mul_comm z 7]; omega
  have hu3 : (z - 3) * (z - 4) = u + 12 := by
    show (z - 3) * (z - 4) = z * (z - 7) + 12
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    rw [Int.mul_comm z 4, Int.mul_comm z 7]; omega
  have hG : polyG z = u * (u + 6) * (u + 10) * (u + 12) := by
    unfold polyG
    have rG : z * (z - 1) * (z - 2) * (z - 3) * (z - 4) * (z - 5) * (z - 6) * (z - 7) =
        (z * (z - 7)) * ((z - 1) * (z - 6)) * ((z - 2) * (z - 5)) * ((z - 3) * (z - 4)) := by ac_rfl
    rw [rG, hu1, hu2, hu3]
  have hu_exp : u = z * z - 7 * z := by
    show z * (z - 7) = z * z - 7 * z
    rw [Int.mul_sub, Int.mul_comm z 7]
  have e_uu : u * u = z * z * z * z - 14 * (z * z * z) + 49 * (z * z) := by
    rw [hu_exp, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : z * z * (z * z) = z * z * z * z := by ac_rfl
    have a2 : z * z * (7 * z) = 7 * (z * z * z) := by ac_rfl
    have a3 : 7 * z * (z * z) = 7 * (z * z * z) := by ac_rfl
    have a4 : 7 * z * (7 * z) = 49 * (z * z) := by have : (49 : Int) = 7 * 7 := rfl; rw [this]; ac_rfl
    rw [a1, a2, a3, a4]; omega
  have hS : polyS z = u * u + 14 * u := by
    unfold polyS
    have s_1 : z * (z - 14) = z * z - 14 * z := by rw [Int.mul_sub, Int.mul_comm z 14]
    have s_2 : z * (z * (z - 14) + 63) = z * (z * z) - 14 * (z * z) + 63 * z := by
      rw [s_1, Int.mul_add, Int.mul_sub]
      have a2 : z * (14 * z) = 14 * (z * z) := by ac_rfl
      have a3 : z * 63 = 63 * z := Int.mul_comm z 63
      rw [a2, a3]
    have eS : z * (z * (z * (z - 14) + 63) - 98) =
        z * z * z * z - 14 * (z * z * z) + 63 * (z * z) - 98 * z := by
      rw [s_2, Int.mul_sub, Int.mul_add, Int.mul_sub]
      have b1 : z * (z * (z * z)) = z * z * z * z := by ac_rfl
      have b2 : z * (14 * (z * z)) = 14 * (z * z * z) := by ac_rfl
      have b3 : z * (63 * z) = 63 * (z * z) := by ac_rfl
      have b4 : z * 98 = 98 * z := Int.mul_comm z 98
      rw [b1, b2, b3, b4]
    have e14 : 14 * u = 14 * (z * z) - 98 * z := by
      rw [hu_exp, Int.mul_sub, ← Int.mul_assoc 14 7 z]
      have : (14 : Int) * 7 = 98 := rfl
      rw [this]
    rw [eS, e_uu, e14]; omega
  have hR : polyR z = -56 * (u * u) - 720 * u := by
    unfold polyR
    have r_1 : z * (-56 * z + 784) = -56 * (z * z) + 784 * z := by
      rw [Int.mul_add]
      have a1 : z * (-56 * z) = -56 * (z * z) := by ac_rfl
      have a2 : z * 784 = 784 * z := Int.mul_comm z 784
      rw [a1, a2]
    have r_2 : z * (z * (-56 * z + 784) - 3464) =
        -56 * (z * z * z) + 784 * (z * z) - 3464 * z := by
      rw [r_1, Int.mul_sub, Int.mul_add]
      have b1 : z * (-56 * (z * z)) = -56 * (z * z * z) := by ac_rfl
      have b2 : z * (784 * z) = 784 * (z * z) := by ac_rfl
      have b3 : z * 3464 = 3464 * z := Int.mul_comm z 3464
      rw [b1, b2, b3]
    have eR : z * (z * (z * (-56 * z + 784) - 3464) + 5040) =
        -56 * (z * z * z * z) + 784 * (z * z * z) - 3464 * (z * z) + 5040 * z := by
      rw [r_2, Int.mul_add, Int.mul_sub, Int.mul_add]
      have d1 : z * (-56 * (z * z * z)) = -56 * (z * z * z * z) := by ac_rfl
      have d2 : z * (784 * (z * z)) = 784 * (z * z * z) := by ac_rfl
      have d3 : z * (3464 * z) = 3464 * (z * z) := by ac_rfl
      have d4 : z * 5040 = 5040 * z := Int.mul_comm z 5040
      rw [d1, d2, d3, d4]
    have e1 : -56 * (u * u) = -56 * (z * z * z * z) + 784 * (z * z * z) - 2744 * (z * z) := by
      rw [e_uu, Int.mul_add, Int.mul_sub]
      rw [← Int.mul_assoc (-56) 14 (z * z * z), ← Int.mul_assoc (-56) 49 (z * z)]
      have k1 : (-56 : Int) * 14 = -784 := rfl
      have k2 : (-56 : Int) * 49 = -2744 := rfl
      rw [k1, k2]; omega
    have e2 : 720 * u = 720 * (z * z) - 5040 * z := by
      rw [hu_exp, Int.mul_sub, ← Int.mul_assoc 720 7 z]
      have k3 : (720 : Int) * 7 = 5040 := rfl
      rw [k3]
    rw [eR, e1, e2]; omega
  rw [hS, hG, hR]
  have lhs1 : (u * u + 14 * u) * (u * u + 14 * u) =
      u * u * u * u + 28 * (u * u * u) + 196 * (u * u) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have q0 : u * u * (u * u) = u * u * u * u := by ac_rfl
    have q1 : u * u * (14 * u) = 14 * (u * u * u) := by ac_rfl
    have q2 : 14 * u * (u * u) = 14 * (u * u * u) := by ac_rfl
    have q3 : 14 * u * (14 * u) = 196 * (u * u) := by have : (196 : Int) = 14 * 14 := rfl; rw [this]; ac_rfl
    rw [q0, q1, q2, q3]; omega
  have lhs2a : (u + 10) * (u + 12) = u * u + 22 * u + 120 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm u 12]; omega
  have lhs2b : (u + 6) * (u * u + 22 * u + 120) =
      u * u * u + 28 * (u * u) + 252 * u + 720 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have r0 : u * (u * u) = u * u * u := by ac_rfl
    have r1 : u * (22 * u) = 22 * (u * u) := by ac_rfl
    have r2 : u * 120 = 120 * u := Int.mul_comm u 120
    have r3 : 6 * (22 * u) = 132 * u := by
      rw [← Int.mul_assoc 6 22 u]; have : (6 : Int) * 22 = 132 := rfl; rw [this]
    have r4 : (6 : Int) * 120 = 720 := rfl
    rw [r0, r1, r2, r3, r4]; omega
  have lhs2 : u * (u + 6) * (u + 10) * (u + 12) =
      u * u * u * u + 28 * (u * u * u) + 252 * (u * u) + 720 * u := by
    have rass : u * (u + 6) * (u + 10) * (u + 12) = u * ((u + 6) * ((u + 10) * (u + 12))) := by ac_rfl
    rw [rass, lhs2a, lhs2b, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : u * (u * u * u) = u * u * u * u := by ac_rfl
    have t2 : u * (28 * (u * u)) = 28 * (u * u * u) := by ac_rfl
    have t3 : u * (252 * u) = 252 * (u * u) := by ac_rfl
    have t4 : u * 720 = 720 * u := Int.mul_comm u 720
    rw [t1, t2, t3, t4]
  rw [lhs1, lhs2]; omega

theorem prop10_weighted_triple_witness :
    polyS 0 = 0 ∧ polyS 1 = -48 ∧ polyS 2 = -40 ∧ polyS 3 = -24 ∧
    polyS 4 = -24 ∧ polyS 5 = -40 ∧ polyS 6 = -48 ∧ polyS 7 = 0 ∧
    (polyS 1 < polyS 2 ∧ polyS 2 < polyS 0) ∧
    (5 * polyS 1 + 1 * polyS 0 = 6 * polyS 2) := by
  decide

end Tier3Periodic.K8PolynomialAndPeriod2

end
