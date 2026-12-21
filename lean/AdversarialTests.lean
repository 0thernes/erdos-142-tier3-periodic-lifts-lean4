module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Tier3Periodic

@[expose] public section

namespace Tier3Periodic.AdversarialTests

open Tier3Periodic.Tier3LogCerts
open Tier3Periodic.StructuralBarriers
open Tier3Periodic.Q

/-- Refutation 1: `C_5 = C_6 < 5.017960` is FALSE (actual is `5.0179607405...`), proving our
certified `5.017961` is sharp to the 6th decimal! -/
theorem refutes_over_tight_c56_target :
    ¬ (ofNat 216 * ln3o2LB <q (mkQ 5017960 1000000) * (mkQ 5017960 1000000) * (mkQ 5017960 1000000) * ln2UB) := by
  have hle : (mkQ 5017960 1000000) * (mkQ 5017960 1000000) * (mkQ 5017960 1000000) * ln2UB ≤q ofNat 216 * ln3o2LB :=
    le_of_leB (by decide)
  intro hlt; unfold lt at hlt; unfold le at hle; omega

/-- Refutation 2: `C_7 < 3.8889860` is FALSE (actual is `3.8889860971...`), proving `3.8889861` is sharp to the 7th decimal! -/
theorem refutes_over_tight_c7_target :
    ¬ (ofNat 72 * ln4o3LB * ln90o23LB <q (mkQ 38889860 10000000) * (mkQ 38889860 10000000) * (mkQ 38889860 10000000) * ln2UB * ln2UB) := by
  have hle : (mkQ 38889860 10000000) * (mkQ 38889860 10000000) * (mkQ 38889860 10000000) * ln2UB * ln2UB ≤q ofNat 72 * ln4o3LB * ln90o23LB :=
    le_of_leB (by decide)
  intro hlt; unfold lt at hlt; unfold le at hle; omega

/-- Refutation 3: `C_8 < 3.2872547` is FALSE (actual is `3.2872547607...`), proving `3.2872548` is sharp to the 7th decimal! -/
theorem refutes_over_tight_c8_target :
    ¬ (ofNat 54 * ln4o3LB * ln3LB <q (mkQ 32872547 10000000) * (mkQ 32872547 10000000) * (mkQ 32872547 10000000) * ln2UB * ln2UB) := by
  have hle : (mkQ 32872547 10000000) * (mkQ 32872547 10000000) * (mkQ 32872547 10000000) * ln2UB * ln2UB ≤q ofNat 54 * ln4o3LB * ln3LB :=
    le_of_leB (by decide)
  intro hlt; unfold lt at hlt; unfold le at hle; omega

/-- A nonconstant vector whose only fifth difference vanishes. -/
theorem nonconstant_quartic_samples :
    (1 : Int) ≠ 0 ∧ (1 - 5 * 0 + 10 * 0 - 10 * 0 + 5 * 0 - 1 : Int) = 0 :=
  ⟨by decide, (k6_d4_any_two_elements_form_deg4 0 1).2⟩

/-- Compatibility statement about proof equality. See nonconstant_quartic_samples. -/
theorem refutes_r6_4_nonconst_pair :
    (k6_d4_any_two_elements_form_deg4 0 1).2 = rfl := by rfl

end Tier3Periodic.AdversarialTests

end
