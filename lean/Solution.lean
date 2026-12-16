module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge

@[expose] public section

namespace Solution

open Tier3Periodic.K5K6DistanceWeight
open Tier3Periodic.K7PolygonCert
open Tier3Periodic.K7QuadAndThin
open Tier3Periodic.K8PolynomialAndPeriod2
open Tier3Periodic.StructuralBarriers
open Tier3Periodic.Tier3LogCerts

theorem t1_k5_k6_distance_weight_and_period2 : Challenge.stmt_t1_k5_k6_distance_weight_and_period2 :=
  ⟨unique_rep_two_thirds, rho2_quarter_exact_real_quadratic, period2_square_average_identity⟩

theorem t2_k7_all_626_polygons_and_quad_cert : Challenge.stmt_t2_k7_all_626_polygons_and_quad_cert :=
  ⟨seven_row_neutrality, seven_critical_complete, seven_all_626_polygons_certified,
   k7_m4_measure_23_90, k7_mod4_congruence_all64, k7_thin_rank_gamma_two_thirds⟩

theorem t3_k7_curvature_and_third_diff_exclusion : Challenge.stmt_t3_k7_curvature_and_third_diff_exclusion :=
  ⟨quad_curvature_growth, k7_odd_curvature_exceeds_one_twelfth⟩

theorem t4_k8_period2_and_quartic_prop10 : Challenge.stmt_t4_k8_period2_and_quartic_prop10 :=
  have hw := prop10_weighted_triple_witness
  ⟨unique_rep_one_third_quad, prop10_quartic_degree_reduction,
   ⟨hw.2.2.2.2.2.2.2.2.1.1, hw.2.2.2.2.2.2.2.2.1.2, hw.2.2.2.2.2.2.2.2.2⟩⟩

theorem t5_structural_barriers_exact : Challenge.stmt_t5_structural_barriers_exact :=
  ⟨k6_d4_any_two_elements_form_deg4,
   fun delta => (area_conservation_2d_disjoint_slices delta).1,
   period3_cyclic_shift_zero_sum_k6⟩

theorem t6_tier3_log_cert_C5_to_C8 : Challenge.stmt_t6_tier3_log_cert_C5_to_C8 := by
  have hc := tier3_log_conversions_verified
  exact ⟨hc.1, hc.2.1, hc.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
         Tier3Periodic.Q.lt_of_ltB (by decide)⟩

end Solution

end
