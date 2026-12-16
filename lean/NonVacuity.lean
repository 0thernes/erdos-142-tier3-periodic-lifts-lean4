module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Tier3Periodic

@[expose] public section

namespace Tier3Periodic.NonVacuity

open Tier3Periodic.K5K6DistanceWeight
open Tier3Periodic.K7QuadAndThin
open Tier3Periodic.K8PolynomialAndPeriod2

/-- Explicit concrete `D=1, r=2` period-2 sequence in `[0, 2/3)` (`s = 3, 1 = 9`). -/
theorem nonvac_period2_two_thirds :
    unique_rep_two_thirds 3 2 2 2 0 0 (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ rfl rfl = rfl := by rfl

/-- Explicit witness for curvature growth (`a = -2, b = 1, c = 3, t = 4`). -/
theorem nonvac_curvature_growth :
    (4 * 4 - 1) * (-(-2 : Int)) ≤ -2 + 1 * 4 + 3 * (4 * 4) :=
  quad_curvature_growth (-2) 1 3 4 (by decide) (by decide) (by decide)

/-- Explicit witness for `k = 8` Prop 10 polynomial `S(1) < S(2) < S(0)` and `5*S(1)+S(0)=6*S(2)`. -/
theorem nonvac_prop10_k8 :
    polyS 1 < polyS 2 ∧ polyS 2 < polyS 0 ∧ 5 * polyS 1 + 1 * polyS 0 = 6 * polyS 2 := by
  decide

end Tier3Periodic.NonVacuity

end
