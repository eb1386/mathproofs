import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The coefficient orbit calculation following the formula for the parity adjoint.
The parity-count derivation of the coefficient formula is in the written proof. -/

namespace BclAdjoint

abbrev Exponent := Fin 7

/-- The logarithm base t of 1 + t^j in F₈, for j ≠ 0 and t³ = t + 1. -/
def zech (j : Exponent) : Exponent :=
  match j.val with
  | 1 => 3 | 2 => 6 | 3 => 1 | 4 => 5 | 5 => 4 | 6 => 2 | _ => 0

def logA (j : Exponent) : Exponent := 0 - zech j
def logB (j : Exponent) : Exponent := j - zech j

/-- With invert=false the two input coefficients are multiplied by t^a and t^b.
With invert=true their inverses are multiplied by these powers. -/
structure Coefficients where
  coset : Exponent
  invert : Bool
  a : Exponent
  b : Exponent
  deriving DecidableEq

def initial (j : Exponent) : Coefficients := ⟨j, false, 0, 0⟩

def step (f : Exponent) (s : Coefficients) : Coefficients :=
  ⟨f * s.coset, !s.invert, logA s.coset - s.a, logB s.coset - s.b⟩

def advance (f : Exponent) : ℕ → Coefficients → Coefficients
  | 0, s => s
  | n + 1, s => advance f n (step f s)

theorem periods :
    (∀ j : Exponent, j ≠ 0 → advance 1 2 (initial j) = initial j) ∧
    (∀ f j : Exponent, 2 ≤ f.val → f.val ≤ 5 → j ≠ 0 →
      advance f 6 (initial j) = initial j) ∧
    (∀ j : Exponent, j ≠ 0 →
      advance 6 2 (initial j) = ⟨j, false, j, -j⟩ ∧
      advance 6 14 (initial j) = initial j) ∧
    (∀ j : Exponent, (step 0 (initial j)).coset = 0) := by decide +kernel

/-- In the -1 coset case odd iterates change coset; nontrivial even iterates
before step 14 multiply the first coefficient by a nonidentity seventh root. -/
theorem noEarlyReturn :
    ∀ j : Exponent, j ≠ 0 → ∀ r : Fin 14, r.val ≠ 0 →
      let s := advance 6 r.val (initial j)
      s.coset ≠ j ∨ (s.invert = false ∧ s.a ≠ 0) := by decide +kernel

section Evaluation

variable {G : Type*} [CommGroup G]

def evaluate (p : Exponent → G) (s : Coefficients) (a b : G) : G × G :=
  (p s.a * (if s.invert then a⁻¹ else a), p s.b * (if s.invert then b⁻¹ else b))

/-- Symbolic iteration applies to arbitrary nonzero input coefficients,
including those outside the order-seven group used for the offsets. -/
theorem evaluate_step (p : Exponent → G)
    (hsub : ∀ i j : Exponent, p (i - j) = p i / p j)
    (f : Exponent) (s : Coefficients) (a b : G) :
    evaluate p (step f s) a b =
      (p (logA s.coset) / (evaluate p s a b).1,
       p (logB s.coset) / (evaluate p s a b).2) := by
  obtain ⟨j, invert, i, k⟩ := s
  cases invert <;> simp [step, evaluate, hsub, div_eq_mul_inv,
    mul_comm, mul_left_comm]

theorem root_power_sub (t : G) (ht : t ^ 7 = 1) (i j : Exponent) :
    t ^ (i - j).val = t ^ i.val / t ^ j.val := by
  have powers : (i - j).val + j.val = i.val ∨
      (i - j).val + j.val = 7 + i.val := by
    exact (by decide +kernel : ∀ i j : Exponent, (i - j).val + j.val = i.val ∨
      (i - j).val + j.val = 7 + i.val) i j
  calc
    t ^ (i - j).val = (t ^ (i - j).val * t ^ j.val) / t ^ j.val := by simp
    _ = t ^ i.val / t ^ j.val := by
      rw [← pow_add]
      rcases powers with h | h
      · rw [h]
      · rw [h, pow_add, ht, one_mul]

end Evaluation

section Field

variable {K : Type*} [Field K] [CharP K 2]

/-- Check the logarithm table in an arbitrary characteristic-two field
containing the chosen root. -/
theorem zech_spec (t : K) (ht : t ^ 3 = t + 1) (h7 : t ^ 7 = 1) :
    ∀ j : Exponent, j ≠ 0 → 1 + t ^ j.val = t ^ (zech j).val := by
  have square (x : K) : (x + 1) ^ 2 = x ^ 2 + 1 := by
    simp [add_sq, (CharTwo.two_eq_zero : (2 : K) = 0)]
  have h6 : t ^ 6 = t ^ 2 + 1 := by
    rw [show 6 = 3 * 2 by decide, pow_mul, ht, square]
  have h5 : t ^ 5 = t ^ 4 + 1 := by
    have h12 : t ^ 12 = t ^ 4 + 1 := by
      rw [show 12 = 6 * 2 by decide, pow_mul, h6, square, ← pow_mul]
    rwa [show 12 = 7 + 5 by decide, pow_add, h7, one_mul] at h12
  have cancel (x : K) : 1 + (x + 1) = x := by
    rw [add_comm x 1, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · change 1 + t ^ 1 = t ^ 3
    rw [pow_one, ht, add_comm]
  · exact (add_comm (1 : K) (t ^ 2)).trans h6.symm
  · change 1 + t ^ 3 = t ^ 1
    rw [pow_one, ht, cancel]
  · exact (add_comm (1 : K) (t ^ 4)).trans h5.symm
  · exact (congrArg (1 + ·) h5).trans (cancel _)
  · exact (congrArg (1 + ·) h6).trans (cancel _)

/-- The exponents in the finite computation evaluate to the two rational
coefficient multipliers in the adjoint formula. -/
theorem coefficientValues (t : Kˣ) (ht : (t : K) ^ 3 = t + 1) (h7 : t ^ 7 = 1)
    (j : Exponent) (hj : j ≠ 0) :
    (t : K) ^ (logA j).val = (1 + (t : K) ^ j.val)⁻¹ ∧
    (t : K) ^ (logB j).val = (t : K) ^ j.val / (1 + (t : K) ^ j.val) := by
  have z := zech_spec (t : K) ht (by simpa using congrArg Units.val h7) j hj
  rw [z]
  constructor
  · simpa [logA] using congrArg Units.val (root_power_sub t h7 0 (zech j))
  · simpa [logB] using congrArg Units.val (root_power_sub t h7 j (zech j))

/-- A derivative equation has at most two distinct solutions. -/
def IsAPN (F : K → K) : Prop :=
  ∀ d : K, d ≠ 0 → ∀ x y z : K,
    F (x + d) + F x = F (y + d) + F y →
    F (x + d) + F x = F (z + d) + F z →
    x = y ∨ x = z ∨ y = z

/-- If the scalar class of a mixed binomial is trivial and E ≡ 3 (mod 7),
its derivative in direction u has at least three distinct zeroes. The class
condition is expressed by the witness a u³ = b u^E. -/
theorem zeroClassNotAPN (a b u t : K) (m : ℕ) (hu : u ≠ 0)
    (t0 : t ≠ 0) (t1 : t ≠ 1) (ht : t ^ 3 = t + 1) (h7 : t ^ 7 = 1)
    (hscale : a * u ^ 3 = b * u ^ (7 * m + 3)) :
    ¬ IsAPN (fun x : K => a * x ^ 3 + b * x ^ (7 * m + 3)) := by
  let F := fun x : K => a * x ^ 3 + b * x ^ (7 * m + 3)
  have vanishes (s : K) (hs : s ^ 7 = 1) : F (u * s) = 0 := by
    have reduce : s ^ (7 * m + 3) = s ^ 3 := by
      rw [pow_add, pow_mul, hs, one_pow, one_mul]
    dsimp [F]
    rw [mul_pow, mul_pow, reduce, ← mul_assoc, ← mul_assoc, hscale,
      CharTwo.add_self_eq_zero]
  have f0 : F 0 = 0 := by simp [F]
  have fu : F u = 0 := by simpa using vanishes 1 (by simp)
  have fut : F (u * t) = 0 := vanishes t h7
  have hsum : (t + 1) ^ 7 = 1 := by
    rw [← ht, ← pow_mul, Nat.mul_comm 3 7, pow_mul, h7, one_pow]
  have fsum : F (u * t + u) = 0 := by simpa [mul_add] using vanishes _ hsum
  intro apn
  change IsAPN F at apn
  have bad := apn u hu 0 u (u * t)
    (by simp [fu, f0, CharTwo.add_self_eq_zero])
    (by simp [fu, f0, fut, fsum])
  rcases bad with h | h | h
  · exact hu h.symm
  · exact (mul_ne_zero hu t0) h.symm
  · exact t1 (mul_left_cancel₀ hu (by simpa using h.symm : u * t = u * 1))

end Field

#print axioms zech_spec
#print axioms coefficientValues
#print axioms evaluate_step
#print axioms root_power_sub
#print axioms periods
#print axioms noEarlyReturn
#print axioms zeroClassNotAPN

end BclAdjoint
