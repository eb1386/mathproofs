import Mathlib.Data.Int.ModEq

namespace SparseOrders

def low (n : Nat) := (7*n + 18) / 12
def high (n : Nat) := (3*n + 8) / 5

/-- The large-block estimates after projecting an odd-order symmetry. -/
theorem largeBlock (n k w : Nat) (hn : n ≥ 8) (hs : n = k+w)
    (hk : k > low n) :
    k ≥ 7 ∧ 7*w < 5*k ∧ k / 4 + k / 3 + 1 ≤ low n ∧
    (k % 2 = 0 → k/2 + 2 ≤ low n) := by
  unfold low at *
  omega

/-- The integer three-mark exponent is at most k/2 + 3/2.
    A surviving smallest constituent excludes all further constituents. -/
theorem singleConstituent (k w t j : Nat) (h : t ≤ w)
    (hj : 2*j ≤ k+3) (survives : low (k+w) < j+t) :
    5*t > k ∧ (3*t ≤ k → 2*w < k) := by
  unfold low at *
  omega

/-- When all summand dimensions divide k, one divisor above k/5
    and at most w must be one of k/2, k/3 and k/4. -/
theorem divisors (k w t : Nat) (h : t ≤ w) (hw : 7*w < 5*k)
    (ht : 5*t > k) (hd : t ∣ k) :
    k = 2*t ∨ k = 3*t ∨ k = 4*t := by
  obtain ⟨b, hb⟩ := hd
  have h5 : b < 5 := by
    by_contra! hge
    have := Nat.mul_le_mul_left t hge
    rw [Nat.mul_comm t 5] at this
    omega
  have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.mul_zero, Nat.mul_one,
    Nat.mul_comm t 2, Nat.mul_comm t 3, Nat.mul_comm t 4] at hb <;> omega

/-- Both signed lifts leave a full factor of two above the leading power. -/
theorem normCutoffs (k t : Nat) (hk : k ≥ 7) (hs : k = 2*t ∨ k = 4*t)
    (survives : k > low (k+t)) :
    t + (2*(k/2))/3 + 1 ≤ low (k+t) ∧
    k/2 + (2*t)/3 + 2 ≤ low (k+t) := by
  unfold low at *
  omega

theorem thirdCutoff (k t : Nat) (hs : k = 3*t) :
    k/2 + k/6 + 1 ≤ low (k+t) := by
  unfold low
  omega

/-- The three separate bounds for four gaps yield the exponent (3n+8)/5. -/
theorem cutMaximum (n a b c d bound : Nat) (sum : n = a+b+c+d)
    (hd : bound ≤ n+1-d) (hac : bound ≤ n+2-(a+c))
    (hb : bound ≤ n+2-2*b) :
    bound ≤ high n := by
  unfold high
  omega

/-- For the exceptional short gaps, the single leading rotation suffices. -/
theorem closeGaps (n a b c d : Nat) (sum : n = a+b+c+d)
    (hn : 8 ≤ n) (ha : a = 1) (hb : b ≤ 2) (hc : c ≤ d) :
    n+1-d ≤ high n := by
  unfold high
  omega

theorem thresholds (n : Nat) : low n ≤ high n ∧ low n ≤ (7*n+40)/12 := by
  unfold low high
  omega

/-- After clearing denominators, the four determinant estimates each
    imply the same fifth-grid upper bound. The use of positive common
    scales also accommodates rational upper estimates for logarithms. -/
theorem gridMaximum (n l s : Nat)
    (h : 26*l ≤ 15*n + 60*s ∨ 12*l ≤ 7*n + 40*s ∨
      105*l ≤ 61*n + 240*s ∨ 9*l ≤ 5*n + 24*s) :
    12*l ≤ 7*n + 40*s := by omega

/-- The overlap of the two pure images is forced by their ranks. -/
theorem rankOverlap (t u v : Nat) (ht : t ≥ 3)
    (hu : u ≥ t-1) (hv : v ≥ t-1) : t < u+v := by omega

/-- Distinct pairs can agree as residues, even at orders above the new bound. -/
theorem order315 : (2^0 + 2^2 : ℤ) ≡ 2^6 + 2^8 [ZMOD 315] ∧
    2^high 12 < 315 ∧ 315 ∣ (2^12 - 1 : Nat) := by decide

#print axioms largeBlock
#print axioms singleConstituent
#print axioms divisors
#print axioms normCutoffs
#print axioms thirdCutoff
#print axioms cutMaximum
#print axioms closeGaps
#print axioms thresholds
#print axioms gridMaximum
#print axioms rankOverlap
#print axioms order315

end SparseOrders
