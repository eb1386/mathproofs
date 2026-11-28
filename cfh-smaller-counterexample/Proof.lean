import Mathlib

namespace SmallerDualChow

open Polynomial

/-- The rank-five gamma expansion of the dual Chow polynomial. -/
noncomputable def quartic (a b c : ℝ) : ℝ[X] :=
  C a * (1 + X)^4 + C b * X * (1 + X)^2 + C c * X^2

/-- The augmented expansion has one extra factor of 1 + X. -/
noncomputable def augmented (a b c : ℝ) : ℝ[X] :=
  (1 + X) * quartic a b c

theorem quartic_positive {a b c : ℝ} (ha : 0 < a) (hdisc : b^2 < 4*a*c) (x : ℝ) :
    0 < (quartic a b c).eval x := by
  simp only [quartic, eval_add, eval_mul, eval_C, eval_pow, eval_one, eval_X]
  by_cases hx : x = 0
  · simpa [hx] using ha
  · have hs : 0 < (4*a*c-b^2) * x^2 := mul_pos (sub_pos.mpr hdisc) (sq_pos_of_ne_zero hx)
    have hpos := add_pos_of_nonneg_of_pos (sq_nonneg (2*a*(1+x)^2+b*x)) hs
    have hid : (2*a*(1+x)^2+b*x)^2 + (4*a*c-b^2)*x^2 =
        (4*a) * (a*(1+x)^4 + b*x*(1+x)^2 + c*x^2) := by ring
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 4*a)).mp (hid ▸ hpos)

theorem augmented_root {a b c : ℝ} (ha : 0 < a) (hdisc : b^2 < 4*a*c) (x : ℝ) :
    (augmented a b c).eval x = 0 ↔ x = -1 := by
  have hpos := quartic_positive ha hdisc x
  simp only [augmented, eval_mul, eval_add, eval_one, eval_X, mul_eq_zero, hpos.ne', or_false]
  constructor <;> intro h <;> linarith

theorem quartic_not_split {a b c : ℝ} (ha : 0 < a) (hdisc : b^2 < 4*a*c) :
    ¬ (quartic a b c).Splits := by
  have hdegree : (quartic a b c).natDegree = 4 := by
    unfold quartic
    compute_degree <;> norm_num
    exact ha.ne'
  intro hs
  have hd0 : (quartic a b c).natDegree ≠ 0 := by rw [hdegree]; decide
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne hd0)
  exact (quartic_positive ha hdisc x).ne' hx

theorem witness_sizes :
    16 * 17^5 + 4199 = (22721911 : ℕ) ∧
    4199 * 17^9 = (497950493410903 : ℕ) ∧
    (17^8 - 1)/16 + 17^4 = (436068361 : ℕ) := by norm_num

def common : ℤ := 14166516583494412410840
def g1 : ℤ := 6239646023023984822814
def g2 : ℤ := 687066611775176582807
def h1 : ℤ := 6242464691631896594524
def h2 : ℤ := 687712371018773097411

theorem chow_discriminant : g1^2 - 4*common*g2 = -179706074395414528249490243868082832924 := by
  norm_num [g1, g2, common]

theorem augmented_discriminant : h1^2 - 4*common*h2 = -1589408575935039670638872072598222554384 := by
  norm_num [h1, h2, common]

theorem chow_no_real_root (x : ℝ) : (quartic common g1 g2).eval x ≠ 0 := by
  apply (quartic_positive (by norm_num [common]) ?_ x).ne'
  norm_num [g1, g2, common]

theorem augmented_unique_real_root (x : ℝ) :
    (augmented common h1 h2).eval x = 0 ↔ x = -1 := by
  apply augmented_root (by norm_num [common])
  norm_num [h1, h2, common]

theorem augmented_root_is_simple :
    (augmented common h1 h2).derivative.eval (-1) ≠ 0 := by
  simp [augmented, derivative_mul, quartic, h2]

theorem neither_polynomial_splits :
    ¬ (quartic common g1 g2).Splits ∧ ¬ (augmented common h1 h2).Splits := by
  constructor
  · exact quartic_not_split (by norm_num [common]) (by norm_num [common, g1, g2])
  · intro hs
    have hn : augmented common h1 h2 ≠ 0 := by
      intro hz
      have := congrArg (Polynomial.eval 0) hz
      norm_num [augmented, quartic, common] at this
    exact quartic_not_split (by norm_num [common]) (by norm_num [common, h1, h2])
      (hs.of_dvd hn (dvd_mul_left _ _))

#print axioms chow_discriminant
#print axioms augmented_discriminant
#print axioms quartic_positive
#print axioms augmented_root
#print axioms chow_no_real_root
#print axioms augmented_unique_real_root
#print axioms augmented_root_is_simple
#print axioms witness_sizes
#print axioms neither_polynomial_splits

end SmallerDualChow
