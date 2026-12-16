module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Tier3Periodic

@[expose] public section

namespace Challenge

open Tier3Periodic.K5K6DistanceWeight
open Tier3Periodic.K7PolygonCert
open Tier3Periodic.K7QuadAndThin
open Tier3Periodic.K8PolynomialAndPeriod2
open Tier3Periodic.StructuralBarriers
open Tier3Periodic.Tier3LogCerts
open Tier3Periodic.Q

def stmt_t1_k5_k6_distance_weight_and_period2 : Prop :=
  (∀ s pt d1 d2 q1 q2 : Int, 0 < s → (-s ≤ pt ∧ pt ≤ s) →
    (-(2 * s) < d1 ∧ d1 < 2 * s) → (-(2 * s) < d2 ∧ d2 < 2 * s) →
    d1 = pt + q1 * (3 * s) → d2 = pt + q2 * (3 * s) → d1 = d2) ∧
  (∀ s y0 y1 y2 y3 q : Int, 0 < s → (0 ≤ y0 ∧ y0 < s) → (0 ≤ y1 ∧ y1 < s) →
    (0 ≤ y2 ∧ y2 < s) → (0 ≤ y3 ∧ y3 < s) → y3 - 3 * y2 + 3 * y1 - y0 = q * (4 * s) →
    q = 0 ∧ y3 - 3 * y2 + 3 * y1 - y0 = 0) ∧
  (∀ a b u0 : Int,
    let x0 := a + u0; let x1 := a + b - u0; let x2 := a + 2 * b + u0;
    let x3 := a + 3 * b - u0; let x4 := a + 4 * b + u0
    (x4 * x4 - 2 * (x2 * x2) + x0 * x0 = 8 * (b * b)) ∧
    ((x0 * x0 + 2 * (x1 * x1) + x2 * x2) - 2 * (x1 * x1 + 2 * (x2 * x2) + x3 * x3) +
      (x2 * x2 + 2 * (x3 * x3) + x4 * x4) = 8 * (b * b)))

def stmt_t2_k7_all_626_polygons_and_quad_cert : Prop :=
  (checkRowNeutrality = true) ∧
  (checkCriticalComplete = true) ∧
  (checkAllSevenPolygons = true) ∧
  ((60 + 40 + 44 + 40 : Int) * 90 = 23 * (4 * 180)) ∧
  (checkK7Mod4Congruence = true) ∧
  (checkK7ThinRank = true)

def stmt_t3_k7_curvature_and_third_diff_exclusion : Prop :=
  (∀ a b c t : Int, 0 ≤ a + b + c → 0 ≤ a - b + c → 1 ≤ t * t →
    (t * t - 1) * (-a) ≤ a + b * t + c * (t * t)) ∧
  (∀ v : Int, (180 < 36 * v → 15 * 1 < 3 * (3 * v)) ∧ (180 < 180 * v → 180 < 12 * (15 * v)))

def stmt_t4_k8_period2_and_quartic_prop10 : Prop :=
  (∀ s pt d1 d2 q1 q2 : Int, 0 < s → (-s ≤ pt ∧ pt ≤ s) →
    (-(2 * s) < d1 ∧ d1 < 2 * s) → (-(2 * s) < d2 ∧ d2 < 2 * s) →
    d1 = pt + q1 * (3 * s) → d2 = pt + q2 * (3 * s) → d1 = d2) ∧
  (∀ z : Int, polyS z * polyS z - polyG z = polyR z) ∧
  (polyS 1 < polyS 2 ∧ polyS 2 < polyS 0 ∧ 5 * polyS 1 + 1 * polyS 0 = 6 * polyS 2)

def stmt_t5_structural_barriers_exact : Prop :=
  (∀ u v : Int,
    let q := fun i : Int => (i * i - 5 * i + 5) * (i * i - 5 * i + 5)
    (q 0 = 25 ∧ q 1 = 1 ∧ q 2 = 1 ∧ q 3 = 1 ∧ q 4 = 1 ∧ q 5 = 25) ∧
    (v - 5 * u + 10 * u - 10 * u + 5 * u - v = 0)) ∧
  (∀ delta : Int, 2 * (4 * delta) + 4 * (16 - 2 * delta) = 64) ∧
  (∀ f : Nat → Nat → Int,
    (f 0 0 + f 1 0 + f 2 0 + f 3 0 + f 4 0 + f 5 0 = 0) →
    (f 0 1 + f 1 1 + f 2 1 + f 3 1 + f 4 1 + f 5 1 = 0) →
    (f 0 2 + f 1 2 + f 2 2 + f 3 2 + f 4 2 + f 5 2 = 0) →
    (f 0 0 + f 1 1 + f 2 2 + f 3 0 + f 4 1 + f 5 2) +
    (f 0 1 + f 1 2 + f 2 0 + f 3 1 + f 4 2 + f 5 0) +
    (f 0 2 + f 1 0 + f 2 1 + f 3 2 + f 4 0 + f 5 1) = 0)

def stmt_t6_tier3_log_cert_C5_to_C8 : Prop :=
  (ofNat 216 * ln3o2UB <q qC56Target * qC56Target * qC56Target * ln2LB) ∧
  (ofNat 72 * ln4o3UB * ln90o23UB <q qC7SharpTarget * qC7SharpTarget * qC7SharpTarget * ln2LB * ln2LB) ∧
  (ofNat 54 * ln4o3UB * ln3UB <q qC8SharpTarget * qC8SharpTarget * qC8SharpTarget * ln2LB * ln2LB) ∧
  (qC56Target <q qPriorLeanC56) ∧
  (qC7Target <q qPriorLeanC78) ∧
  (qC8Target <q qPriorLeanC78)

end Challenge

end
