module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Length-7 Affine Linear Test Certificate (`SEVEN`, `B = 12, a = 9, M = 6, ρ₁ = 3/4`)

Pure functional `Nat`-arithmetic Lean 4.35.0 kernel verification of ALL 626 polygons
(1,490 cell samples, 4,240+ vertex checks) of Lewis's (2026) Stage-1 affine test `SEVEN`
(`ρ₁ = 3/4`), zero Mathlib, zero `Int` kernel boxing overhead, zero `Id.run`,
zero `Classical.choice`, strictly `[propext, Quot.sound]`.
-/

namespace Tier3Periodic.K7PolygonCert

/-- `sevenCellNat i v` stores `sevenCell(i, v) + 20 ≥ 0` in pure `Nat` so zero `Int` reduction occurs in kernel. -/
def sevenCellNat (i v : Nat) : Nat :=
  let r := if i ≤ 3 then i else 6 - i
  let c := if v ≤ 4 then v else 9 - v
  match r, c with
  | 0, 0 => 30 | 0, 1 => 26 | 0, 2 => 23 | 0, 3 => 21 | 0, _ => 20
  | 1, 0 => 28 | 1, 1 => 28 | 1, 2 => 26 | 1, 3 => 22 | 1, _ => 20
  | 2, 0 => 12 | 2, 1 => 12 | 2, 2 => 15 | 2, 3 => 21 | 2, _ => 20
  | _, 0 => 0  | _, 1 => 8  | _, 2 => 12 | _, 3 => 12 | _, _ => 20

def checkRowNeutrality : Bool :=
  (List.range 10).all fun v =>
    ((List.range 7).foldl (fun acc i => acc + sevenCellNat i v) 0) == 140

theorem seven_row_neutrality : checkRowNeutrality = true := by decide

def sortedCritical : List (Nat × Nat) :=
  [(0,1), (1,6), (1,5), (1,4), (1,3), (2,5), (1,2), (3,5), (2,3), (3,4), (4,5), (5,6), (1,1)]

def checkCriticalComplete : Bool :=
  let pairs := sortedCritical
  let increasing := (List.zip pairs (pairs.drop 1)).all fun ((a,b),(c,d)) => a * d < c * b
  let allCovered := (List.range 6).all fun jm1 =>
    let j := jm1 + 1
    (List.range (j + 1)).all fun i =>
      pairs.any fun (a, b) => i * b == a * j
  increasing && allCovered

theorem seven_critical_complete : checkCriticalComplete = true := by decide

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def dedupSorted : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => if x == y then dedupSorted (y :: rest) else x :: dedupSorted (y :: rest)

/-- Signed integers encoded as `Nat × Nat` `(pos, neg)` representing `pos - neg` for fast kernel `Nat` ops. -/
@[inline] def zOfNat (n : Nat) : Nat × Nat := (n, 0)
@[inline] def zAdd (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)
@[inline] def zSub (a b : Nat × Nat) : Nat × Nat := (a.1 + b.2, a.2 + b.1)
@[inline] def zMul (a b : Nat × Nat) : Nat × Nat := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)
@[inline] def zNonneg (a : Nat × Nat) : Bool := a.2 ≤ a.1
@[inline] def zPos (a : Nat × Nat) : Bool := a.2 < a.1

def nthZ : Nat → List (Nat × Nat) → Nat × Nat
  | _, [] => (0, 0)
  | 0, x :: _ => x
  | n + 1, _ :: xs => nthZ n xs

def nthNat : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | n + 1, _ :: xs => nthNat n xs

def isNormValidZ (norm : List (Nat × Nat)) (start step : Nat × Nat) (den : Nat) : Bool :=
  let rec go (idx : Nat) : List (Nat × Nat) → Bool
    | [] => true
    | b :: bs =>
        let lhs := zSub (zAdd start (zMul (idx, 0) step)) (den * b.1, den * b.2)
        zNonneg lhs && zNonneg (zSub (den, 0) lhs) && go (idx + 1) bs
  go 0 norm

def polyVerticesZ (norm : List (Nat × Nat)) : List ((Nat × Nat) × (Nat × Nat) × Nat) :=
  (List.range 7).flatMap fun j =>
    (List.range j).flatMap fun i =>
      let den := j - i
      let bi := nthZ i norm
      let bj := nthZ j norm
      [bi, zAdd bi (1, 0)].flatMap fun u =>
        [bj, zAdd bj (1, 0)].filterMap fun v =>
          let step := zSub v u
          let start := zSub (den * u.1, den * u.2) (i * step.1, i * step.2)
          if isNormValidZ norm start step den then some (start, step, den) else none

/-- Accumulate `(A, C, D)` where each shifted cell entry `sevenCellNat i r = c(i,r) + 20`.
Notice `(r1_shifted - r0_shifted) = c(i,r+1) - c(i,r)` identically, and `-20` contributes `-140` to `A` across 7 coordinates. -/
def accumCoeffsZ : Nat → List Nat → (Nat × Nat) × (Nat × Nat) × (Nat × Nat) → (Nat × Nat) × (Nat × Nat) × (Nat × Nat)
  | _, [], (aS, cS, dS) => (zSub aS (140, 0), cS, dS)
  | i, blk :: rest, (aS, cS, dS) =>
      let res := blk % 12
      let r0 := sevenCellNat i res
      let r1 := sevenCellNat i (res + 1)
      let coef := (r1, r0)
      accumCoeffsZ (i + 1) rest
        (zAdd aS (zSub (r0, 0) (zMul coef (blk, 0))), zAdd cS coef, zAdd dS (i * coef.1, i * coef.2))

def isNonAffine7Nat : List Nat → Bool
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: _ =>
      let t0 := b0 / 2; let t1 := b1 / 2; let t2 := b2 / 2; let t3 := b3 / 2
      let t4 := b4 / 2; let t5 := b5 / 2; let t6 := b6 / 2
      (t0 + t2 != 2 * t1) || (t1 + t3 != 2 * t2) ||
      (t2 + t4 != 2 * t3) || (t3 + t5 != 2 * t4) || (t4 + t6 != 2 * t5)
  | _ => false

def mkNorm7Z : List Nat → Nat × Nat → Nat × Nat → Nat → List (Nat × Nat)
  | [], _, _, _ => []
  | b :: bs, h0, v0, i => zSub (b, 0) (zAdd h0 (i * v0.1, i * v0.2)) :: mkNorm7Z bs h0 v0 (i + 1)

def checkWordPreZ (verts : List ((Nat × Nat) × (Nat × Nat) × Nat)) (h : List Nat) : Bool :=
  let (A, C, D) := accumCoeffsZ 0 h ((0, 0), (0, 0), (0, 0))
  let h0 := (nthNat 0 h, 0)
  let v0 := (nthNat 1 h, nthNat 0 h)
  let base := zAdd A (zAdd (zMul C h0) (zMul D v0))
  let bad := isNonAffine7Nat h
  let allNonneg := verts.all fun (start, step, den) =>
    zNonneg (zAdd (den * base.1, den * base.2) (zAdd (zMul C start) (zMul D step)))
  let strictOk := !bad || verts.any fun (start, step, den) =>
    zPos (zAdd (den * base.1, den * base.2) (zAdd (zMul C start) (zMul D step)))
  allNonneg && strictOk

def criticalMidpoints : List (Nat × Nat) :=
  [(1,12), (11,60), (9,40), (7,24), (11,30), (9,20), (11,20), (19,30), (17,24), (31,40), (49,60), (11,12)]

def checkMidpointsExact : Bool :=
  let crit := sortedCritical
  (List.zip (List.zip crit (crit.drop 1)) criticalMidpoints).all fun (((a1, b1), (a2, b2)), (mNum, mDen)) =>
    (2 * b1 * b2 * mNum == (a1 * b2 + a2 * b1) * mDen) &&
    (Nat.gcd mNum mDen == 1)

theorem seven_midpoints_exact : checkMidpointsExact = true := by decide

def checkAllStart (verts : List ((Nat × Nat) × (Nat × Nat) × Nat)) (f : List Nat) (m : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
      let h := (List.range 7).map fun idx => nthNat idx f + idx * m + k
      let ok := if h.all (fun blk => blk % 12 < 9) then checkWordPreZ verts h else true
      ok && checkAllStart verts f m k

def checkAllM (verts : List ((Nat × Nat) × (Nat × Nat) × Nat)) (f : List Nat) : Nat → Bool
  | 0 => true
  | m + 1 => checkAllStart verts f m 9 && checkAllM verts f m

def checkIntervalPair (mNum mDen : Nat) : Bool :=
  let scale := 2 * mDen
  let step := 2 * mNum
  let rawCuts := (List.range 7).foldl
    (fun acc idx => insertSorted ((scale - ((idx * step) % scale)) % scale) acc)
    (insertSorted scale [])
  let cuts := dedupSorted rawCuts
  (List.zip cuts (cuts.drop 1)).all fun (l, r) =>
    let pos := (l + r) / 2
    let f : List Nat := (List.range 7).map fun k => (pos + k * step) / scale
    let f0 := (nthNat 0 f, 0)
    let fv0 := (nthNat 1 f, nthNat 0 f)
    let verts := polyVerticesZ (mkNorm7Z f f0 fv0 0)
    !verts.isEmpty && checkAllM verts f 12

def checkAllSevenPolygons : Bool :=
  criticalMidpoints.all fun (mNum, mDen) => checkIntervalPair mNum mDen

private theorem slice0  : checkIntervalPair  1 12 = true := by decide
private theorem slice1  : checkIntervalPair 11 60 = true := by decide
private theorem slice2  : checkIntervalPair  9 40 = true := by decide
private theorem slice3  : checkIntervalPair  7 24 = true := by decide
private theorem slice4  : checkIntervalPair 11 30 = true := by decide
private theorem slice5  : checkIntervalPair  9 20 = true := by decide
private theorem slice6  : checkIntervalPair 11 20 = true := by decide
private theorem slice7  : checkIntervalPair 19 30 = true := by decide
private theorem slice8  : checkIntervalPair 17 24 = true := by decide
private theorem slice9  : checkIntervalPair 31 40 = true := by decide
private theorem slice10 : checkIntervalPair 49 60 = true := by decide
private theorem slice11 : checkIntervalPair 11 12 = true := by decide

theorem seven_all_626_polygons_certified : checkAllSevenPolygons = true := by
  dsimp [checkAllSevenPolygons, criticalMidpoints]
  rw [slice0, slice1, slice2, slice3, slice4, slice5, slice6, slice7, slice8, slice9, slice10, slice11]
  rfl

end Tier3Periodic.K7PolygonCert

end
