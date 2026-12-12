import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Field.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

namespace TZFullDistance

variable {K : Type*} [Field K]

/-- Injectivity of the third Frobenius power reduces periods three and five
    to a quadratic-subfield condition. -/
theorem quadraticPeriodOfInjectivePower (q : ℕ) (c : K)
    (hinj : Function.Injective (fun z : K => z^(q^3)))
    (h : c^(q^3) = c^(q^5)) : c^(q^2) = c := by
  apply hinj
  change (c^(q^2))^(q^3) = c^(q^3)
  rw [← pow_mul, show q^2*q^3 = q^5 by ring, ← h]

/-- Eliminating a*c from the two coefficient identities produces a fixed element. -/
theorem twistFixed (q : ℕ) (hq : 2 ≤ q) (a c t : K)
    (hc : c^(q^2) = c)
    (left : a*c = t^(q-1)*c^q*c^(q^3))
    (right : a*c = c^(q^2)*c^(q^4)) : (t*c^2)^q = t*c^2 := by
  have hc3 : c^(q^3) = c^q := by
    rw [show q^3 = q^2*q by ring, pow_mul, hc]
  have hc4 : c^(q^4) = c := by
    rw [show q^4 = q^2*q^2 by ring, pow_mul, hc, hc]
  have heq : t^(q-1)*c^q*c^q = c^2 := calc
    t^(q-1)*c^q*c^q = a*c := by simpa only [hc3] using left.symm
    _ = c*c := by simpa only [hc4, hc] using right
    _ = c^2 := (pow_two c).symm
  have ht : t^q = t^(q-1)*t := calc
    t^q = t^((q-1)+1) := by congr 1; omega
    _ = t^(q-1)*t := pow_succ t (q-1)
  calc
    (t*c^2)^q = (t^(q-1)*t)*(c^q*c^q) := by rw [mul_pow, pow_two c, mul_pow, ht]
    _ = t*(t^(q-1)*c^q*c^q) := by ac_rfl
    _ = t*c^2 := by rw [heq]

/-- Instantiate K with the quadratic subfield: the witness to IsSquare t
    then lies in that very field. No nonzero hypothesis on a is needed. -/
theorem twistSquare (q : ℕ) (hq : 2 ≤ q) (a c t : K)
    (hc0 : c ≠ 0) (ht0 : t ≠ 0)
    (fixedSquare : ∀ u : K, u ≠ 0 → u^q = u → IsSquare u)
    (hc : c^(q^2) = c)
    (left : a*c = t^(q-1)*c^q*c^(q^3))
    (right : a*c = c^(q^2)*c^(q^4)) : IsSquare t := by
  obtain ⟨y, hy⟩ := fixedSquare (t*c^2) (mul_ne_zero ht0 (pow_ne_zero _ hc0))
    (twistFixed q hq a c t hc left right)
  refine ⟨y/c, ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hc0 hc0)).2
  simpa only [pow_two] using hy

/-- In a field of order q^2 every nonzero element fixed by the q-th power is a square. -/
theorem fixedSquareOfCardSquare [Fintype K] (q : ℕ) (card : Fintype.card K = q^2)
    (u : K) (hu : u ≠ 0) (fixed : u^q = u) : IsSquare u := by
  let d := q/2
  by_cases even : q % 2 = 0
  · have hq : q = d+d := by dsimp [d]; omega
    exact ⟨u^d, by simpa only [hq, pow_add] using fixed.symm⟩
  · by_cases hchar : ringChar K = 2
    · exact FiniteField.isSquare_of_char_two hchar u
    · have hq : q = 2*d+1 := by dsimp [d]; omega
      have root : u^(2*d) = 1 := by
        apply mul_right_cancel₀ hu
        rw [← pow_succ, ← hq, fixed, one_mul]
      have num : (2*d+1)^2 = 2*((2*d)*(d+1))+1 := by ring
      have half : Fintype.card K / 2 = (2*d)*(d+1) := by rw [card, hq, num]; omega
      apply (FiniteField.isSquare_iff hchar hu).2
      rw [half, pow_mul, root, one_pow]

/-- The finite-field endpoint, with no explicit assumption about squares of fixed elements. -/
theorem finiteTwistSquare [Fintype K] (q : ℕ) (hq : 2 ≤ q) (card : Fintype.card K = q^2)
    (a c t : K) (hc0 : c ≠ 0) (ht0 : t ≠ 0)
    (left : a*c = t^(q-1)*c^q*c^(q^3))
    (right : a*c = c^(q^2)*c^(q^4)) : IsSquare t := by
  have hc : c^(q^2) = c := by simpa only [card] using FiniteField.pow_card c
  exact twistSquare q hq a c t hc0 ht0 (fixedSquareOfCardSquare q card) hc left right

/-- The coefficient a can be in the ambient field. The square root of t is in L. -/
theorem subfieldTwistSquare (L : Subfield K) [Fintype L] (q : ℕ) (hq : 2 ≤ q)
    (card : Fintype.card L = q^2) (a : K) (c t : L) (hc0 : c ≠ 0) (ht0 : t ≠ 0)
    (left : a*(c : K) = (t : K)^(q-1)*(c : K)^q*(c : K)^(q^3))
    (right : a*(c : K) = (c : K)^(q^2)*(c : K)^(q^4)) : IsSquare t := by
  have hc2 : c^(q^2) = c := by simpa only [card] using FiniteField.pow_card c
  have hc4 : c^(q^4) = c := by rw [show q^4 = q^2*q^2 by ring, pow_mul, hc2, hc2]
  have ha : a = (c : K) := by
    apply mul_right_cancel₀ (show (c : K) ≠ 0 from fun h => hc0 (Subtype.ext h))
    simpa only [← SubmonoidClass.coe_pow, hc2, hc4] using right
  apply finiteTwistSquare q hq card c c t hc0 ht0
  · apply Subtype.ext
    simpa only [Subfield.coe_mul, SubmonoidClass.coe_pow, ha] using left
  · rw [hc2, hc4]

#print axioms quadraticPeriodOfInjectivePower
#print axioms twistFixed
#print axioms twistSquare
#print axioms fixedSquareOfCardSquare
#print axioms finiteTwistSquare
#print axioms subfieldTwistSquare

end TZFullDistance
