module

public import Mathlib

public section

namespace RankSeven

/-- Expanding the phases of a triple on the additive zero-sum plane. -/
theorem triple_phase {K : Type*} [Field K] [CharP K 3] (X a s : K) :
    (X+a)^7 + (X-a)^7 + X^7 + s*((X+a)^5 + (X-a)^5 + X^5) =
      (X^3-a^2*X)*a^2*(a^2-s) := by
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination (X^7 + 14 * X^5*a^2 + 23 * X^3*a^4 + 5 * X*a^6 +
    s*(X^5 + 7*X^3*a^2 + 3*X*a^4)) * h3

/-- Both coefficients of the twisted quadratic vanish at a nonzero period.
The cube root in the formula is encoded by its defining field equation. -/
theorem ree_parameter {K : Type*} [Field K] [CharP K 3] (s b r : K)
    (hb : b ≠ 0) (hr : r^3=b) (hA : -b*(b^2+s)=0)
    (hB : -b^5+s*b^3-r=0) : s^7 = -1 := by
  have hs : s = -b^2 := by
    have h := (mul_eq_zero.mp hA).resolve_left (neg_ne_zero.mpr hb)
    linear_combination h
  subst s
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h5 : r=b^5 := by linear_combination -hB - b^5 * h3
  rw [h5, ← pow_mul] at hr
  have hfactor : b * (b^14 - 1) = 0 := by
    calc b * (b^14 - 1) = b^(5*3) - b := by ring
         _ = 0 := sub_eq_zero.mpr hr
  have h14 := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left hb)
  calc
    (-(b^2))^7 = -(b^14) := by ring
    _ = -1 := by rw [h14]

#print axioms triple_phase
#print axioms ree_parameter
end RankSeven

namespace RankSevenGauge

variable {K : Type*} [Field K] [CharP K 3]

def t (u : K) := u-u^3
def pnum (u : K) := 1+(t u)^2*(1-u^2-t u*u-(t u)^2)
def c (u : K) := -u^7-u^6-u^4+u^3+u-1
def e (u : K) := u^5+u^4+u^3-u^2+u

set_option maxHeartbeats 8000000 in
/-- Cleared intertwining identities and determinant one for the map
    x ↦ c(u)x + e(u)x³ on the polar spaces at u and u+1. -/
theorem gauge_identities (u : K) :
    (t u)^6*((c u)^9-c u) - (pnum u)^3*(e u)^9 +
      pnum (u+1)*(e u)^3*(t u)^4 = 0 ∧
    pnum (u+1)*(c u)^3*(t u)^4 - pnum u*c u*(t u)^4 -
      (e u)^9+e u*(t u)^4 = 0 ∧
    (c u)^4*(t u)^2 - c u*(e u)^3*pnum u + (e u)^4 = (t u)^2 := by
  unfold c e pnum t
  constructor
  · ring_nf
    reduce_mod_char!
  constructor
  · ring_nf
    reduce_mod_char!
  · ring_nf
    reduce_mod_char!
    ring_nf
    reduce_mod_char!

def phase (u : K) := u^7-u^5
def linearTerm (v : K) := -(v^3)^5-(v^3)^3-v
def coboundary (v : K) := -v^6-v^4+v

theorem polar_numerator (v : K) :
    t (v^3)*pnum (v^3) = -(linearTerm v)^3 := by
  unfold t pnum linearTerm
  unfold t
  ring_nf
  reduce_mod_char!
  ring_nf
  reduce_mod_char!

set_option maxHeartbeats 8000000 in
/-- The rank-one Gaussian phases agree up to an Artin–Schreier coboundary
    under the same translation. -/
theorem gaussian_phase (v : K) :
    t (v^3)*(phase (v^3+1)-phase (v^3)-(coboundary v)^3+coboundary v) -
      (linearTerm (v+1))^2 + (linearTerm v)^2 = 0 := by
  unfold t phase linearTerm coboundary
  ring_nf
  reduce_mod_char!

#print axioms gauge_identities
#print axioms polar_numerator
#print axioms gaussian_phase
end RankSevenGauge
