import Mathlib.Algebra.Group.Even
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace TZOrderEight

variable {K : Type*} [Field K]

/-- The three coefficient equations of a diagonal equivalence force a square multiplier. -/
theorem diagonalSquare (p : ℕ) (l a b t u v : K) (hl : l ≠ 0) (ha : a ≠ 0) (ht : t ≠ 0)
    (injective : Function.Injective (fun z : K => z^p))
    (fixedSquare : ∀ z : K, z ≠ 0 → z^p = z → IsSquare z)
    (hu : u = l*a^2/t) (hv : v = l*a*b/t)
    (cu : t*u^p = a*b) (cv : t*v^p = a*b) (cv2 : t*v^(p^2) = a*b) : IsSquare t := by
  have huv : u = v := injective (mul_left_cancel₀ ht (cu.trans cv.symm))
  have hvfix : v^p = v := by
    apply injective
    change (v^p)^p = v^p
    rw [← pow_mul, ← pow_two p]
    exact mul_left_cancel₀ ht (cv2.trans cv.symm)
  have hab : a = b := by
    apply mul_left_cancel₀ (mul_ne_zero hl ha)
    have h := congrArg (fun z : K => z*t) (hu.symm.trans (huv.trans hv))
    simpa only [div_mul_cancel₀ _ ht, pow_two, mul_assoc] using h
  have htv : t*v = a*a := by simpa only [hvfix, ← hab] using cv
  have hv0 : v ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at htv
    exact mul_ne_zero ha ha htv.symm
  obtain ⟨w, hw⟩ := fixedSquare v hv0 hvfix
  have hw0 : w ≠ 0 := by
    intro hz
    exact hv0 (by simpa only [hz, zero_mul] using hw)
  refine ⟨a/w, ?_⟩
  rw [div_mul_div_comm]
  apply (eq_div_iff (mul_ne_zero hw0 hw0)).2
  simpa only [← hw] using htv

/-- The diagonal change of basis scales the cross block and its q-power perturbation. -/
theorem positiveScalings (q : ℕ) (odd : q % 2 = 1) (m b t : K)
    (hb : b = m^((q-1)/2)) (character : m^((q^2-1)/2) = -1) (htm : t*m = -1) :
    b^2 = m^(q-1) ∧ t*(m*b)^q = b := by
  let h := (q-1)/2
  have qeq : q = 2*h+1 := by dsimp [h]; omega
  have sq : q^2 = 2*(2*h*(h+1))+1 := by rw [qeq]; ring
  have half : (q^2-1)/2 = 2*h*(h+1) := by omega
  have exponent : (1+h)*q = 1+(q^2-1)/2+h := by rw [half, qeq]; ring
  subst b
  constructor
  · rw [← pow_mul]
    congr 1
    omega
  · change t*(m*m^h)^q = m^h
    calc
      t*(m*m^h)^q = t*m^((1+h)*q) := by rw [pow_mul, pow_add, pow_one]
      _ = (t*m)*m^((q^2-1)/2)*m^h := by rw [exponent, pow_add, pow_add, pow_one]; ac_rfl
      _ = m^h := by simp only [htm, character, neg_mul_neg, one_mul]

#print axioms diagonalSquare
#print axioms positiveScalings

end TZOrderEight
