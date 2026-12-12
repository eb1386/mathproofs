import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

namespace BinomialCensus

variable {K : Type*} [Field K] [CharP K 2]

/-- The solutions of each derivative equation lie in one pair {y,y+x}. -/
def IsAPN (F : K → K) : Prop :=
  ∀ x : K, x ≠ 0 → ∀ y z : K,
    F (y+x) + F y = F (z+x) + F z → z = y ∨ z = y+x

def term (u v : ℕ) (x : K) : K := x ^ (2^u) * x ^ (2^v)

def binomial (u v a b : ℕ) (c x : K) : K :=
  term u v x + c * term a b x

lemma frobeniusSum (x y : K) (n : ℕ) :
    (x+y)^(2^n) = x^(2^n) + y^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, pow_mul, pow_mul]

lemma expand (x t : K) (u v : ℕ) :
    term u v (x*t+x) = term u v (x*t) + term u v x +
      term u v x * (t^(2^u)+t^(2^v)) := by
  simp only [term, frobeniusSum, mul_pow]
  ring

omit [CharP K 2] in
lemma zero_term (u v : ℕ) : term u v (0 : K) = 0 := by
  simp [term]

/-- A witnessed collision excludes a full APN claim at this coefficient. -/
theorem badSlope (u v a b : ℕ) (x c t : K)
    (hx : x ≠ 0) (ht : t ≠ 0) (ht' : t ≠ 1)
    (hit : term u v x * (t^(2^u) + t^(2^v)) =
      c * (term a b x * (t^(2^a) + t^(2^b)))) :
    ¬ IsAPN (binomial u v a b c) := by
  intro apn
  have h : binomial u v a b c (x*t+x) =
      binomial u v a b c x + binomial u v a b c (x*t) := by
    unfold binomial
    rw [expand, expand x t a b, hit, mul_add c (_ + _) _]
    generalize c * (term a b x * (t^(2^a) + t^(2^b))) = w
    rw [show ∀ p q : K, p+w+(q+w) = p+q from by
      intro p q
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]]
    ring
  have h0 : binomial u v a b c 0 = 0 := by simp [binomial, zero_term]
  have pair := apn x hx 0 (x*t) (by
    rw [zero_add, h0, add_zero, h, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  rcases pair with eq | eq
  · exact mul_ne_zero hx ht eq
  · rw [zero_add] at eq
    exact ht' (mul_left_cancel₀ hx (eq.trans (mul_one x).symm))

#print axioms badSlope
end BinomialCensus
