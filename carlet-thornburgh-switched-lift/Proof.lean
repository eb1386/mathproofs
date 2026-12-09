module
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic

@[expose] public section

namespace SwitchedCubeFactors

/-- Factorization in every commutative ring of characteristic two. -/
theorem factorization {R : Type*} [CommRing R] [CharP R 2] (w : R) :
    (w ^ 10 + w ^ 7 + 1) *
      (w ^ 35 + w ^ 32 + w ^ 29 + w ^ 26 + w ^ 25 + w ^ 23 + w ^ 20 + w ^ 19 + w ^ 17 + w ^ 15 + w ^ 14 + w ^ 13 + w ^ 12 + w ^ 7 + w ^ 5 + w ^ 3 + 1) =
    w ^ 45 + w ^ 21 + w ^ 5 + w ^ 3 + 1 := by
  linear_combination (w ^ 7 + w ^ 10 + w ^ 12 + w ^ 13 + w ^ 14 + w ^ 15 + w ^ 17 + w ^ 19 + w ^ 20 + w ^ 22 + w ^ 23 + w ^ 24 + w ^ 25 + w ^ 26 + w ^ 27 + w ^ 29 + w ^ 30 + w ^ 32 + w ^ 33 + w ^ 35 + w ^ 36 + w ^ 39 + w ^ 42) * CharP.cast_eq_zero R 2

/-- Natural-number bit i stores the coefficient of X^i over the binary field. -/
def timesBits (a b : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (timesBits a b k) ^^^ (if b.testBit k then a <<< k else 0)

/-- Descending polynomial long division, from shift k-1 to shift zero. -/
def remainderBits (f degree : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a =>
    remainderBits f degree k (if a.testBit (degree+k) then a ^^^ (f <<< k) else a)

def multiplyMod (f d a b : Nat) : Nat :=
  remainderBits f d d (timesBits a b d)

def powerAux (f d : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k+1, exponent, a, acc =>
    powerAux f d k (exponent/2) (multiplyMod f d a a)
      (if exponent.testBit 0 then multiplyMod f d acc a else acc)

def xPower (f d exponent : Nat) := powerAux f d (exponent.log2+1) exponent 2 1

def gcdBits : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k+1, a, b =>
    if b = 0 then a else
      gcdBits k b (remainderBits b b.log2 (a.log2 - b.log2 + 1) a)

def factor10 : Nat := 1153
def factor35 : Nat := 39302394025

/-- The Frobenius and coprimality residues in Rabin's irreducibility criterion. -/
theorem rabinResidues :
    xPower factor10 10 (2^10) = 2 ∧
    gcdBits 12 factor10 (xPower factor10 10 (2^5) ^^^ 2) = 1 ∧
    gcdBits 12 factor10 (xPower factor10 10 (2^2) ^^^ 2) = 1 ∧
    xPower factor35 35 (2^35) = 2 ∧
    gcdBits 37 factor35 (xPower factor35 35 (2^7) ^^^ 2) = 1 ∧
    gcdBits 37 factor35 (xPower factor35 35 (2^5) ^^^ 2) = 1 := by
  decide +kernel

/-- Multiplicative-order residues for the degree-ten root. -/
theorem degreeTenOrderResidues :
    xPower factor10 10 1023 = 1 ∧
    xPower factor10 10 (1023/3) ≠ 1 ∧
    xPower factor10 10 (1023/11) ≠ 1 ∧
    xPower factor10 10 (1023/31) ≠ 1 := by
  decide +kernel

#print axioms factorization
#print axioms rabinResidues
#print axioms degreeTenOrderResidues

end SwitchedCubeFactors
