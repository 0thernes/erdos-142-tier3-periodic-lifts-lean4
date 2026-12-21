module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Finite identities and two fixed horizontal bands

Use integer coordinates scaled by 8s horizontally and 8m vertically.
The two widths are 1/8 and 1/4. Orbit exclusion follows from the
horizontal projection alone. It places no constraint on strip heights.
-/

namespace Tier3Periodic.StructuralBarriers

/-- Six quartic samples and the fifth difference of a two-value vector. -/
theorem k6_d4_any_two_elements_form_deg4 (u v : Int) :
    let q := fun i : Int => (i * i - 5 * i + 5) * (i * i - 5 * i + 5)
    (q 0 = 25 ∧ q 1 = 1 ∧ q 2 = 1 ∧ q 3 = 1 ∧ q 4 = 1 ∧ q 5 = 25) ∧
    -- Fifth difference of (v, u, u, u, u, v) vanishes identically for ALL u, v:
    (v - 5 * u + 10 * u - 10 * u + 5 * u - v = 0) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  omega

/-- For d = 64 delta the first expression equals 1024 times the strip
area if 0 ≤ d ≤ 8. As an algebraic identity it holds for every integer d.
The last three congruences concern square residues modulo eight. -/
theorem area_conservation_2d_disjoint_slices (delta : Int) :
    (2 * (4 * delta) + 4 * (16 - 2 * delta) = 64) ∧
    -- Third differences of (0, 1, 4, 1, 0, 1) are multiples of 8 (circle quadratic orbit in Z/8Z!):
    (((1 - 3 * 4 + 3 * 1 - 0) : Int) % 8 = 0) ∧
    (((0 - 3 * 1 + 3 * 4 - 1) : Int) % 8 = 0) ∧
    (((1 - 3 * 0 + 3 * 1 - 4) : Int) % 8 = 0) := by
  exact ⟨by omega, by decide, by decide, by decide⟩

/-- Horizontal support in units of 1/(8s). -/
def InBands (s x : Int) : Prop :=
  (0 ≤ x ∧ x < s) ∨ (2 * s ≤ x ∧ x < 4 * s)

/-- Entries zero and two of a translated square orbit differ by a half turn. -/
theorem translated_orbit_excluded (s x : Int) (hs : 0 < s) (hx : InBands s x) :
    ¬ InBands s ((x + 4 * s) % (8 * s)) := by
  unfold InBands at *
  have h : (x + 4 * s) % (8 * s) = x + 4 * s :=
    Int.emod_eq_of_lt (by omega) (by omega)
  rw [h]
  omega

/-- For delta = d/(8m), the vertical intervals are ordinary subintervals
of the unit interval precisely in the stated parameter range. -/
theorem valid_strip_parameters (m d : Int) (hm : 0 < m) :
    (0 ≤ 4 * d ∧ 4 * d ≤ 8 * m ∧
     0 ≤ 2 * m - 2 * d ∧ 2 * m - 2 * d ≤ 8 * m) ↔ (0 ≤ d ∧ d ≤ m) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- At positive scale m the two heights have denominator 8m.
The area numerator over denominator 64m is a + 2b. -/
theorem equal_area_grid (m a b : Int) :
    (0 ≤ a ∧ a ≤ 8 * m ∧ 0 ≤ b ∧ b ≤ 8 * m ∧ a + 2 * b = 4 * m) ↔
    ∃ e : Int, 0 ≤ e ∧ e ≤ 2 * m ∧ a = 2 * e ∧ b = 2 * m - e := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨2 * m - b, by omega, by omega, by omega, by omega⟩
  · rintro ⟨e, h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Among independent heights the sharp numerator is 24m.
Equality occurs only for two full-height strips. -/
theorem full_height_maximum (m a b : Int) (hm : 0 < m)
    (ha : 0 ≤ a ∧ a ≤ 8 * m) (hb : 0 ≤ b ∧ b ≤ 8 * m) :
    a + 2 * b ≤ 24 * m ∧
    (a + 2 * b = 24 * m ↔ (a = 8 * m ∧ b = 8 * m)) ∧
    4 * m < 24 * m := by
  refine ⟨by omega, ?_, by omega⟩
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    omega

/-- Three cyclic sums of six entries cancel when all column sums vanish. -/
theorem period3_cyclic_shift_zero_sum_k6
    (f : Nat → Nat → Int)
    (h0 : f 0 0 + f 1 0 + f 2 0 + f 3 0 + f 4 0 + f 5 0 = 0)
    (h1 : f 0 1 + f 1 1 + f 2 1 + f 3 1 + f 4 1 + f 5 1 = 0)
    (h2 : f 0 2 + f 1 2 + f 2 2 + f 3 2 + f 4 2 + f 5 2 = 0) :
    (f 0 0 + f 1 1 + f 2 2 + f 3 0 + f 4 1 + f 5 2) +
    (f 0 1 + f 1 2 + f 2 0 + f 3 1 + f 4 2 + f 5 0) +
    (f 0 2 + f 1 0 + f 2 1 + f 3 2 + f 4 0 + f 5 1) = 0 := by
  omega

/-- Numerical length calculation at three fixed weights. -/
theorem lewis_convex_length_barrier_r3 :
    let phi1 := 1; let phi2 := 1; let phi3 := 2
    2 * (phi1 + phi2 + phi3) + 1 = 9 := rfl

end Tier3Periodic.StructuralBarriers

end
