import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace TZAlternating

/-- The exact slack in the singular case with r at most k. -/
theorem singularSmallIdentity (n k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hdim : 2*r ≤ n) :
    r*(r-1) + (n-r)*(k+1-r) + (r-1)*(n+k-2*r) = (n-1)*k := by
  have hrn : r ≤ n := by omega
  have hkn : r ≤ k+1 := by omega
  have hsum : 2*r ≤ n+k := by omega
  have hn : 1 ≤ n := by omega
  zify [hr, hrn, hkn, hsum, hn]
  ring

theorem singularSmallBound (n k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hdim : 2*r ≤ n) :
    r*(r-1) + (n-r)*(k+1-r) ≤ (n-1)*k := by
  have h := singularSmallIdentity n k r hr hrk hdim
  omega

/-- The case k = 1 needs the extra dimension indicated by the strict hypothesis. -/
theorem singularLargeBound (n k r : ℕ) (hk : 1 ≤ k) (hkr : k < r)
    (hdim : 2*r ≤ n) (hstrict : k = 1 → 2*r < n) :
    r*(k+1) ≤ (n-1)*k := by
  by_cases h : k = 1
  · have hs := hstrict h
    subst k
    omega
  · have hk2 : 2 ≤ k := by omega
    have hmulti : r ≤ (r-1)*k := calc
      r ≤ (r-1)*2 := by omega
      _ ≤ (r-1)*k := Nat.mul_le_mul_left (r-1) hk2
    have hsum : r+(r-1) ≤ n-1 := by omega
    calc
      r*(k+1) = r*k+r := by ring
      _ ≤ r*k+(r-1)*k := Nat.add_le_add_left hmulti _
      _ = (r+(r-1))*k := by ring
      _ ≤ (n-1)*k := Nat.mul_le_mul_right k hsum

/-- Twice the singular image-plus-kernel exponent in the two arithmetic cases. -/
def singularExponent (n k r : ℕ) : ℕ :=
  if r ≤ k then r*(r-1) + (n-r)*(k+1-r) else r*(k+1)

theorem singularBound (n k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hdim : 2*r ≤ n) (hstrict : k = 1 → 2*r < n) :
    singularExponent n k r ≤ (n-1)*k := by
  by_cases h : r ≤ k
  · simpa [singularExponent, h] using singularSmallBound n k r hr h hdim
  · simpa [singularExponent, h] using
      singularLargeBound n k r hk (Nat.lt_of_not_ge h) hdim hstrict

theorem singularOddBound (n k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hdim : 2*r ≤ n) (hodd : k = 1 → n % 2 = 1) :
    singularExponent n k r ≤ (n-1)*k := by
  apply singularBound n k r hk hr hdim
  intro h
  have hn := hodd h
  omega

theorem fieldProductBound (n k : ℕ) (hkn : k ≤ n) : n*(k-1) ≤ (n-1)*k := by
  by_cases h : k = 0
  · simp [h]
  · have hk : 1 ≤ k := by omega
    have hn : 1 ≤ n := by omega
    zify [hk, hn]
    have hid : (n : ℤ) * (k-1) + (n-k) = (n-1)*k := by ring
    omega

/-- The field branch, with the weaker sufficient condition n >= k. -/
theorem fieldBound (n k m : ℕ) (hkn : k ≤ n)
    (hpar : (3 ≤ k ∧ 2 ≤ m) ∨ (k = 2 ∧ 3 ≤ m)) :
    n*(k/m+1) ≤ (n-1)*k := by
  have hcoeff : k/m+1 ≤ k-1 := by
    rcases hpar with ⟨hk, hm⟩ | ⟨rfl, hm⟩
    · have hdiv : k/m ≤ k/2 := Nat.div_le_div_left hm (by decide)
      omega
    · have hdiv : 2/m = 0 := Nat.div_eq_of_lt (by omega)
      omega
  exact (Nat.mul_le_mul_left n hcoeff).trans (fieldProductBound n k hkn)

#print axioms singularSmallIdentity
#print axioms singularSmallBound
#print axioms singularLargeBound
#print axioms singularBound
#print axioms singularOddBound
#print axioms fieldProductBound
#print axioms fieldBound

end TZAlternating
