module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

@[expose] public section

/-!
# Exact Zero-Mathlib Constructive Rational Arithmetic (`Q`)
-/

namespace Tier3Periodic

structure Q where
  num : Int
  den : Nat
  pos : 0 < den

namespace Q

def ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mkQ (n : Int) (d : Nat) (hd : 0 < d := by decide) : Q := ⟨n, d, hd⟩

def add (x y : Q) : Q :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def neg (x : Q) : Q := ⟨-x.num, x.den, x.pos⟩

def sub (x y : Q) : Q :=
  ⟨x.num * y.den - y.num * x.den, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.pos y.pos⟩

def eqv (x y : Q) : Prop := x.num * y.den = y.num * x.den
def le (x y : Q) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : Q) : Prop := x.num * y.den < y.num * x.den

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩

infix:50 " ≈ " => eqv
infix:50 " ≤q " => le
infix:50 " <q " => lt

def leB (x y : Q) : Bool := decide (x.num * (y.den : Int) ≤ y.num * (x.den : Int))
def ltB (x y : Q) : Bool := decide (x.num * (y.den : Int) < y.num * (x.den : Int))
def eqvB (x y : Q) : Bool := decide (x.num * (y.den : Int) = y.num * (x.den : Int))

theorem le_of_leB {x y : Q} (h : leB x y = true) : x ≤q y := by
  unfold le; exact of_decide_eq_true h

theorem lt_of_ltB {x y : Q} (h : ltB x y = true) : x <q y := by
  unfold lt; exact of_decide_eq_true h

theorem eqv_of_eqvB {x y : Q} (h : eqvB x y = true) : x ≈ y := by
  unfold eqv; exact of_decide_eq_true h

theorem eqv_refl (x : Q) : x ≈ x := rfl
theorem eqv_symm {x y : Q} (h : x ≈ y) : y ≈ x := h.symm
theorem le_of_lt {x y : Q} (h : x <q y) : x ≤q y := Int.le_of_lt h

end Q
end Tier3Periodic

end
