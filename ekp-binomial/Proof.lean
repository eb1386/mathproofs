import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

namespace EkpBinomial

variable {K : Type*} [Field K] [CharP K 2]

def IsAPN (F : K → K) : Prop :=
  ∀ v : K, v ≠ 0 → ∀ a b : K,
    F (a+v) + F a = F (b+v) + F b → b = a ∨ b = a+v

def ekp (m : ℕ) (c x : K) := x^2*x + c*(x^4*x^(2^m))

lemma frobeniusSum (x y : K) (n : ℕ) :
    (x+y)^(2^n) = x^(2^n) + y^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, pow_mul, pow_mul]

theorem polarExpansion (m : ℕ) (v y c : K) :
    ekp m c (v*y+v) = ekp m c (v*y) + ekp m c v +
      v^3*((y^2+y)+c*v^(2^m+1)*(y^4+y^(2^m))) := by
  have h4 : (v*y+v)^4 = (v*y)^4 + v^4 := frobeniusSum _ _ 2
  unfold ekp
  rw [CharTwo.add_sq, h4, frobeniusSum, pow_succ v (2^m)]
  simp only [mul_pow]
  ring

theorem badSlope (m : ℕ) (v y c : K) (hv : v ≠ 0) (hy : y ≠ 0) (hy' : y ≠ 1)
    (hit : y^2+y = c*v^(2^m+1)*(y^4+y^(2^m))) : ¬ IsAPN (ekp m c) := by
  intro apn
  have h0 : ekp m c 0 = 0 := by simp [ekp]
  have h := apn v hv 0 (v*y) (by
    rw [zero_add, h0, add_zero, polarExpansion, hit, CharTwo.add_self_eq_zero,
        mul_zero, add_zero, add_comm (ekp m c (v*y)), add_assoc,
        CharTwo.add_self_eq_zero, add_zero])
  rcases h with h | h
  · exact mul_ne_zero hv hy h
  · rw [zero_add] at h
    exact hy' (mul_left_cancel₀ hv (h.trans (mul_one v).symm))

def linearized (t y : K) := y^4 + t*(y^2+y)

theorem iterate (m : ℕ) (t y : K) (fieldEq : y^((2^m)*(2^m)) = y)
    (h : y^(2^m) = linearized t y) :
    linearized (t^(2^m)) (linearized t y) = y := by
  have hc : linearized (t^(2^m)) (y^(2^m)) = (linearized t y)^(2^m) := by
    unfold linearized
    rw [frobeniusSum (y^4), mul_pow, frobeniusSum (y^2)]
    rw [← pow_mul y 4, ← pow_mul y (2^m) 4, Nat.mul_comm 4 (2^m),
        ← pow_mul y 2, ← pow_mul y (2^m) 2, Nat.mul_comm 2 (2^m)]
  calc
    _ = linearized (t^(2^m)) (y^(2^m)) := congrArg (linearized (t^(2^m))) h.symm
    _ = (linearized t y)^(2^m) := hc
    _ = y := by rw [← h, ← pow_mul, fieldEq]

def curve (r x y : K) := (x^2+x)*(y^4+x) + r*((y^2+y)*(x^4+y))

theorem baseFactor (x y : K) :
    curve 1 x y = ((x+y)^2+(x+y))*(x*y+1)*(x*y+(x+y)) := by
  let w := x*y*(x^2*y^2 + 2*x^2*y + x^2 + 2*x*y^2 + 2*x*y + 2*x + y^2 + 2*y + 1)
  calc
    curve 1 x y = curve 1 x y + (w+w) := by rw [CharTwo.add_self_eq_zero, add_zero]
    _ = _ := by unfold curve w; ring

theorem tangent (a y : K) :
    curve (a^2) (a*y) y =
      a^2*(a+1)*y^3 + (a+a^6)*y^5 + (a^2+a^6)*y^6 := by
  calc
    _ = a^2*(a+1)*y^3 + (a+a^6)*y^5 + (a^2+a^6)*y^6 +
        (a^2*y^2+a^2*y^2) := by unfold curve; ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

#print axioms polarExpansion
#print axioms badSlope
#print axioms iterate
#print axioms baseFactor
#print axioms tangent
end EkpBinomial

namespace EkpBinomial

/-- Nonzero signed powers of two are units up to sign or even. -/
def SignedParity (a : ℤ) : Prop :=
  a ≠ 0 ∧ (a = 1 ∨ a = -1 ∨ ∃ j : ℤ, a = 2*j)

/-- After matching opposite lifts and dividing by two, exactly two
    configurations remain for the other two signed powers. -/
theorem foldedPair (q a b : ℤ) (hq : 0 < q)
    (ha : SignedParity a) (hb : SignedParity b)
    (ha' : -q ≤ 4*a ∧ 4*a ≤ q) (hb' : -q ≤ 4*b ∧ 4*b ≤ q)
    (hd : q+1 ∣ 1+a-b) :
    a = 1 ∧ b = 2 ∨ a = -2 ∧ b = -1 := by
  have h : 1+a-b = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  rcases ha with ⟨_, rfl | rfl | ⟨i, hi⟩⟩ <;>
    rcases hb with ⟨_, h1 | h1 | ⟨j, hj⟩⟩ <;> omega

#print axioms foldedPair
end EkpBinomial

namespace EkpBinomial

variable {K : Type*} [Field K]

def minor (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

theorem otherMatching (a b c d : K × K)
    (h : minor a b ≠ 0) (k : minor c d ≠ 0) :
    minor a c * minor b d ≠ 0 ∨ minor a d * minor b c ≠ 0 := by
  have pl : minor a b * minor c d =
      minor a c * minor b d - minor a d * minor b c := by
    unfold minor
    ring
  by_cases hz : minor a c * minor b d = 0
  · right
    intro hz'
    rw [hz, hz', sub_zero] at pl
    exact mul_ne_zero h k pl
  · exact Or.inl hz

#print axioms otherMatching
end EkpBinomial
