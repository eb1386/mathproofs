import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

namespace LargeSymmetry

/-- If U,V,W are the three nonzero polar values, each allowed parameter v
    on the translated line supplies two nonzero coefficients and a collision. -/
theorem order43_polarLine {K : Type*} [Field K] [CharP K 2]
    {U V W p s v : K} (hU : U ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0)
    (hp : p = U / V) (hs : s = W / V) (hv : v ≠ 0) (h1 : v ≠ 1) :
    p * (1 + v) ≠ 0 ∧ (p / s) * v ≠ 0 ∧
      U + (p * (1 + v)) * V + ((p / s) * v) * W = 0 := by
  have hp0 : p ≠ 0 := hp ▸ div_ne_zero hU hV
  have hs0 : s ≠ 0 := hs ▸ div_ne_zero hW hV
  have hpV : p * V = U := (eq_div_iff hV).1 hp
  have hsV : s * V = W := (eq_div_iff hV).1 hs
  have hpW : p / s * W = U := by
    rw [← hsV, ← mul_assoc, div_mul_cancel₀ p hs0, hpV]
  refine ⟨mul_ne_zero hp0 (fun h => h1 (CharTwo.add_eq_zero.mp h).symm),
    mul_ne_zero (div_ne_zero hp0 hs0) hv, ?_⟩
  calc
    _ = (U + p * V) + ((p * V) * v + (p / s * W) * v) := by ring
    _ = 0 := by rw [hpV, hpW, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- The exponent multiplier used by the 43-row collision table. -/
theorem order43_multiplier : (119 * 7572 : ℤ) ≡ 3 [ZMOD 16383] := by decide

/-- Completeness of the scalar invariant for the two nonzero coefficient logs.
    The existential variable is the log of the input multiplier; the output is
    scaled to keep the coefficient at exponent three equal to one. -/
theorem order43_scalarOrbit (c d c' d' : ℤ) :
    (∃ a : ℤ, c + 129 * a ≡ c' [ZMOD 16383] ∧
      d + 5117 * a ≡ d' [ZMOD 16383]) ↔
    d ≡ d' [ZMOD 43] ∧ c - 7572 * d ≡ c' - 7572 * d' [ZMOD 16383] := by
  simp only [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨a, ⟨b, hb⟩, ⟨e, he⟩⟩
    exact ⟨⟨119 * a + 381 * e, by omega⟩, ⟨b - 7572 * e - 2365 * a, by omega⟩⟩
  · rintro ⟨⟨e, he⟩, ⟨b, hb⟩⟩
    exact ⟨-16 * e, ⟨b + 20 * e, by omega⟩, ⟨5 * e, by omega⟩⟩

/-- Translation used in the table. Here P,S,i,j denote the discrete logs of
    p,s,v,1+v respectively, taken as arbitrary integer representatives. -/
theorem order43_tableTranslate (P S i j : ℤ) :
    ((P - S + i) % 43, ((P + j) - 7572 * (P - S + i)) % 16383) =
      ((i + (P - S)) % 43, ((j - 7572 * i) + (P - 7572 * (P - S))) % 16383) := by
  have hrow : P - S + i = i + (P - S) := by ring
  have hcolumn : (P + j) - 7572 * (P - S + i) =
      (j - 7572 * i) + (P - 7572 * (P - S)) := by ring
  rw [hcolumn, hrow]

#print axioms order43_polarLine
#print axioms order43_multiplier
#print axioms order43_scalarOrbit
#print axioms order43_tableTranslate

def good3 (n a b : ℕ) : Prop :=
  a ≤ n / 3 ∧ a + b ≤ 2 * n / 3

def good4 (n a b c : ℕ) : Prop :=
  a ≤ n / 4 ∧ a + b ≤ n / 2 ∧ a + b + c ≤ 3 * n / 4

theorem rotateThree (n a b c : ℕ) (sum : a + b + c = n) :
    good3 n a b ∨ good3 n b c ∨ good3 n c a := by
  unfold good3
  omega

theorem rotateFour (n a b c d : ℕ) (sum : a + b + c + d = n) :
    good4 n a b c ∨ good4 n b c d ∨ good4 n c d a ∨ good4 n d a b := by
  unfold good4
  omega

theorem foldedZero (x y z r u v w : ℤ)
    (hx : -u ≤ x ∧ x ≤ u) (hy : -v ≤ y ∧ y ≤ v) (hz : -w ≤ z ∧ z ≤ w)
    (hr : 1 + u + v + w < r) (hd : r ∣ 1 + x + y + z) :
    1 + x + y + z = 0 := by
  obtain ⟨k, hk⟩ := hd
  have hp : 0 < r := by omega
  by_cases pos : 1 ≤ k
  · have h := Int.mul_le_mul_of_nonneg_left pos hp.le
    rw [Int.mul_one] at h
    omega
  by_cases neg : k ≤ -1
  · have h := Int.mul_le_mul_of_nonneg_left neg hp.le
    rw [Int.mul_neg_one] at h
    omega
  have hk0 : k = 0 := by omega
  rw [hk, hk0, Int.mul_zero]

#print axioms rotateThree
#print axioms rotateFour
#print axioms foldedZero

-- The only small cofactor exception has 36 distinct edge residues.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem nineBitException :
    ∀ i j k l : Fin 9, i < j → k < l →
      ((2:ℕ)^i.val + 2^j.val) % 73 = (2^k.val + 2^l.val) % 73 →
        i = k ∧ j = l := by
  decide +kernel

#print axioms nineBitException

-- Integral slack for an odd-dimensional large block saves one binary position.
theorem mixedTermBudget (n k w : ℕ) (hs : n = k + w)
    (hk : 2 * n / 3 + 2 ≤ k) :
    w + k / 2 + k % 2 ≤ 2 * n / 3 := by
  omega

-- If the two smallest gaps leave no slack, the two largest must tie.
theorem criticalGaps (n a b c d : ℕ) (hs : n = a+b+c+d)
    (hc : c ≤ d) (hd : 3*d < n) (h : 2*n/3 ≤ c+d) :
    n = 3*d+1 ∧ c = d := by
  omega

#print axioms mixedTermBudget
#print axioms criticalGaps

end LargeSymmetry
