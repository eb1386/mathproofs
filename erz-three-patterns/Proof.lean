import Mathlib

/-! Polynomial identity certificates for the canonical direct/skew grammar.
The profiles are sorted by split sign, pair mask, triple mask, then the two
endpoint flags (first is maximum, last is minimum). See verify.py for the
independent construction and the proof for the combinatorial interpretation. -/
namespace ERZ.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {A : Type*} [CommRing A]

def denominator (x t : A) := (1-x)^2*(1-x-x^2)*(1-x-t*x^2+t*(1-t)*x^3)

def numerator (x t : A) (state : ℕ) : A :=
  match state with
  | 0 => x^2*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 1 => -x^3*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 2 => t*x^3*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 3 => -t*x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 4 => t*x^3*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 5 => -t*x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 6 => t*x^4*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 7 => -t*x^5*(x - 2)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 8 => -t*x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 9 => t*x^5*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 10 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 11 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 12 => -t*x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 13 => t*x^5*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 14 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 15 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 16 => -t^2*x^5*(x - 1)^2*(x^2 + x - 1)*(t*x^2 - x^2 + x + 1)
  | 17 => t^2*x^5*(x - 1)*(x^2 + x - 1)*(t*x - x + 1)
  | 18 => t^2*x^5*(x - 1)*(x^2 + x - 1)*(t*x - x + 1)
  | 19 => t^2*x^4*(x - 1)*(x^2 + x - 1)
  | 20 => x*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 21 => x^2*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 22 => -x^3*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 23 => x^3*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 24 => -x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 25 => x^3*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 26 => -x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 27 => x^4*(x - 1)^2*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 28 => -x^4*(x - 1)*(x^3 - 3*x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 29 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 30 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 31 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 32 => t*x^4*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 33 => -x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 34 => x^5*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 35 => -x^4*(x - 1)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 36 => x^5*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | 37 => -x^5*(x - 2)*(x^2 + x - 1)*(t^2*x^3 - t*x^3 + t*x^2 + x - 1)
  | _ => 0

/-- Right side of the profile equations after clearing the common denominator. -/
def transitionSum (x t D : A) (f : ℕ → A) (state : ℕ) : A :=
  match state with
  | 0 => f 20*f 20
  | 1 => f 20*f 0 + f 20*f 1
  | 2 => t*f 21*f 20
  | 3 => t*f 22*f 20
  | 4 => t*f 20*f 21
  | 5 => t*f 20*f 22
  | 6 => t*f 21*f 21
  | 7 => t*f 21*f 22 + t*f 22*f 21 + t*f 22*f 22
  | 8 => t*f 21*f 0 + t*f 21*f 1
  | 9 => t*f 22*f 0 + t*f 22*f 1
  | 10 => t*f 23*f 0 + t*f 23*f 1 + t*f 23*f 20 + t*f 33*f 0 + t*f 33*f 1 + t*f 33*f 20
  | 11 => t*f 25*f 0 + t*f 25*f 1 + t*f 25*f 20 + t*f 35*f 0 + t*f 35*f 1 + t*f 35*f 20
  | 12 => f 20*f 4 + f 20*f 12
  | 13 => f 20*f 5 + f 20*f 13
  | 14 => f 20*f 14 + t*f 20*f 23 + t*f 20*f 33
  | 15 => f 20*f 15 + t*f 20*f 25 + t*f 20*f 35
  | 16 => t*f 21*f 4 + t*f 21*f 6 + t*f 21*f 12 + t*f 21*f 16 + t*f 21*f 18
  | 17 => t*f 21*f 2 + t*f 21*f 8 + t*f 21*f 17 + t*f 21*f 19
  | 18 => t*f 20*f 6 + t*f 20*f 16 + f 20*f 18
  | 19 => t*f 20*f 2 + t*f 20*f 8 + t*f 20*f 17 + f 20*f 19
  | 20 => x*D^2
  | 21 => f 20*f 20
  | 22 => f 20*f 21 + f 20*f 22
  | 23 => f 20*f 0
  | 24 => f 20*f 23 + f 20*f 24
  | 25 => f 0*f 20
  | 26 => f 0*f 21 + f 0*f 22
  | 27 => f 0*f 0
  | 28 => f 0*f 23 + f 0*f 24 + f 0*f 25 + f 0*f 26 + f 0*f 27 + f 0*f 28 + f 20*f 25 + f 20*f 26 + f 20*f 27 + f 20*f 28
  | 29 => f 20*f 2 + f 20*f 3 + f 20*f 29
  | 30 => f 2*f 20 + f 2*f 21 + f 2*f 22 + f 3*f 20 + f 3*f 21 + f 3*f 22
  | 31 => f 20*f 4 + f 20*f 5 + f 20*f 31
  | 32 => f 4*f 20 + f 4*f 21 + f 4*f 22 + f 5*f 20 + f 5*f 21 + f 5*f 22
  | 33 => f 20*f 1
  | 34 => f 20*f 33 + f 20*f 34
  | 35 => f 1*f 20
  | 36 => f 1*f 21 + f 1*f 22
  | 37 => f 0*f 1 + f 1*f 0 + f 1*f 1
  | _ => 0

set_option maxHeartbeats 0 in
theorem state_identities (x t : A) (state : Fin 38) :
    denominator x t * numerator x t state =
    transitionSum x t (denominator x t) (numerator x t) state := by
  fin_cases state <;> norm_num [transitionSum, denominator, numerator] <;> ring

/-- Complete forbidden-mask table. The two columns are numerator and denominator. -/
def answer (x t : A) (mask : ℕ) : A × A :=
  match mask with
  | 7 => (-t^2*x^3 + 2*t*x^3 - t*x^2 - x^3 + x^2 + 1, -t^2*x^3 + t*x^3 - t*x^2 - x + 1)
  | 11 | 13 | 14 | 19 | 21 | 22 | 42 | 44 | 50 | 52 => (t*x^3 - x^3 + x^2 - x + 1, (x - 1)^2)
  | 15 | 23 | 46 | 54 => (-(x - 1)*(t*x^3 - x^3 + x^2 + 1), (x - 1)^2)
  | 25 | 26 | 28 => (x^2 - x + 1, (x - 1)^2)
  | 27 | 29 | 30 | 58 | 60 => (-(x - 1)*(x^2 + 1), (x - 1)^2)
  | 31 | 62 => ((x - 1)*(x^3 - x^2 - 1), (x - 1)^2)
  | 35 | 37 => (t*x^4 + 2*t*x^3 + x^3 + 2*x^2 + x + 1, 1)
  | 38 => (-t*x^4 + 2*t*x^3 + x^4 - 2*x^3 + x^2 - x + 1, (x - 1)^2)
  | 39 => (t*x^4 + 2*t*x^3 + 2*x^2 + x + 1, 1)
  | 41 | 49 => (t*x^3 + x^4 + 2*x^3 + 2*x^2 + x + 1, 1)
  | 43 | 45 | 51 | 53 => (t*x^3 + x^3 + 2*x^2 + x + 1, 1)
  | 47 | 55 => (t*x^3 + 2*x^2 + x + 1, 1)
  | 56 => (1, -x^2 - x + 1)
  | 57 => (x^4 + 2*x^3 + 2*x^2 + x + 1, 1)
  | 59 | 61 => (x^3 + 2*x^2 + x + 1, 1)
  | 63 => (2*x^2 + x + 1, 1)
  | _ => (0, 1)

def selected (D : A) (f : ℕ → A) (mask : ℕ) : A :=
  match mask with
  | 7 => D + f 0 + f 1 + f 2 + f 4 + f 6 + f 8 + f 12 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21
  | 11 => D + f 0 + f 1 + f 4 + f 12 + f 15 + f 20 + f 21 + f 25 + f 35
  | 13 => D + f 0 + f 1 + f 4 + f 12 + f 14 + f 20 + f 21 + f 23 + f 33
  | 14 => D + f 0 + f 1 + f 4 + f 5 + f 12 + f 13 + f 20 + f 21 + f 22
  | 19 => D + f 0 + f 1 + f 2 + f 8 + f 11 + f 20 + f 21 + f 25 + f 35
  | 21 => D + f 0 + f 1 + f 2 + f 8 + f 10 + f 20 + f 21 + f 23 + f 33
  | 22 => D + f 0 + f 1 + f 2 + f 3 + f 8 + f 9 + f 20 + f 21 + f 22
  | 42 => D + f 0 + f 4 + f 5 + f 20 + f 21 + f 22 + f 25 + f 26 + f 32
  | 44 => D + f 0 + f 4 + f 5 + f 20 + f 21 + f 22 + f 23 + f 24 + f 31
  | 50 => D + f 0 + f 2 + f 3 + f 20 + f 21 + f 22 + f 25 + f 26 + f 30
  | 52 => D + f 0 + f 2 + f 3 + f 20 + f 21 + f 22 + f 23 + f 24 + f 29
  | 15 => D + f 0 + f 1 + f 4 + f 12 + f 20 + f 21
  | 23 => D + f 0 + f 1 + f 2 + f 8 + f 20 + f 21
  | 46 => D + f 0 + f 4 + f 5 + f 20 + f 21 + f 22
  | 54 => D + f 0 + f 2 + f 3 + f 20 + f 21 + f 22
  | 25 => D + f 0 + f 1 + f 20 + f 21 + f 23 + f 25 + f 27 + f 33 + f 35 + f 37
  | 26 => D + f 0 + f 1 + f 20 + f 21 + f 22 + f 25 + f 26 + f 35 + f 36
  | 28 => D + f 0 + f 1 + f 20 + f 21 + f 22 + f 23 + f 24 + f 33 + f 34
  | 27 => D + f 0 + f 1 + f 20 + f 21 + f 25 + f 35
  | 29 => D + f 0 + f 1 + f 20 + f 21 + f 23 + f 33
  | 30 => D + f 0 + f 1 + f 20 + f 21 + f 22
  | 58 => D + f 0 + f 20 + f 21 + f 22 + f 25 + f 26
  | 60 => D + f 0 + f 20 + f 21 + f 22 + f 23 + f 24
  | 31 => D + f 0 + f 1 + f 20 + f 21
  | 62 => D + f 0 + f 20 + f 21 + f 22
  | 35 => D + f 0 + f 2 + f 4 + f 6 + f 20 + f 21 + f 25
  | 37 => D + f 0 + f 2 + f 4 + f 6 + f 20 + f 21 + f 23
  | 38 => D + f 0 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 20 + f 21 + f 22
  | 39 => D + f 0 + f 2 + f 4 + f 6 + f 20 + f 21
  | 41 => D + f 0 + f 4 + f 20 + f 21 + f 23 + f 25 + f 27
  | 49 => D + f 0 + f 2 + f 20 + f 21 + f 23 + f 25 + f 27
  | 43 => D + f 0 + f 4 + f 20 + f 21 + f 25
  | 45 => D + f 0 + f 4 + f 20 + f 21 + f 23
  | 51 => D + f 0 + f 2 + f 20 + f 21 + f 25
  | 53 => D + f 0 + f 2 + f 20 + f 21 + f 23
  | 47 => D + f 0 + f 4 + f 20 + f 21
  | 55 => D + f 0 + f 2 + f 20 + f 21
  | 56 => D + f 0 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 + f 27 + f 28
  | 57 => D + f 0 + f 20 + f 21 + f 23 + f 25 + f 27
  | 59 => D + f 0 + f 20 + f 21 + f 25
  | 61 => D + f 0 + f 20 + f 21 + f 23
  | 63 => D + f 0 + f 20 + f 21
  | _ => 0

/-- These are all the masks of cardinality at least three in the six-bit encoding. -/
def masks : Fin 42 → ℕ := ![7, 11, 13, 14, 15, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]

set_option maxHeartbeats 0 in
theorem all_table_identities (x t : A) (i : Fin 42) :
    selected (denominator x t) (numerator x t) (masks i) * (answer x t (masks i)).2 =
      (answer x t (masks i)).1 * denominator x t := by
  fin_cases i <;> norm_num [masks, selected, answer, denominator, numerator] <;> ring

#print axioms state_identities
#print axioms all_table_identities
end ERZ.Certificate


namespace ERZ
open PowerSeries

/-- In a binary grammar with nonempty children, the state equations determine
every coefficient from lower degrees. The coefficients may themselves be
polynomials in a descent marker. -/
theorem unique_grammar_solution {R I E : Type*} [CommSemiring R]
    (edges : I → Finset E) (left right : E → I) (weight : E → R)
    (base F G : I → PowerSeries R)
    (hF0 : ∀ i, coeff 0 (F i) = 0) (hG0 : ∀ i, coeff 0 (G i) = 0)
    (hF : ∀ i, F i = base i + ∑ e ∈ edges i,
      C (weight e) * (F (left e) * F (right e)))
    (hG : ∀ i, G i = base i + ∑ e ∈ edges i,
      C (weight e) * (G (left e) * G (right e))) : F = G := by
  have same (n : ℕ) : ∀ i, coeff n (F i) = coeff n (G i) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i
      conv_lhs => rw [hF i]
      conv_rhs => rw [hG i]
      simp only [map_add, map_sum, coeff_C_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      congr 1
      rw [coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hl : p.1 = 0
      · simp [hl, hF0, hG0]
      by_cases hr : p.2 = 0
      · simp [hr, hF0, hG0]
      rw [ih p.1 (by omega), ih p.2 (by omega)]
  funext i
  exact PowerSeries.ext (fun n => same n i)

#print axioms unique_grammar_solution
end ERZ
