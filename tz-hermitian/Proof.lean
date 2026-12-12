import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace HermitianMoment

private theorem chooseTwoSucc (u : ℕ) :
    (u + 1).choose 2 = u.choose 2 + u := by
  simpa [Nat.choose_one_right, Nat.add_comm] using Nat.choose_succ_succ' u 1

private theorem chooseTwoBound (x r n : ℕ) (h : x + r ≤ n) :
    (x + r).choose 2 ≤ x.choose 2 + n * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    rw [Nat.add_succ, chooseTwoSucc, Nat.mul_succ]
    omega

private theorem earlierBound (n k s j : ℕ) (hsj : s ≤ j) (hjk : j ≤ k) (hkn : k < n) :
    (k + 1 - s).choose 2 + n * j ≤ (j - s).choose 2 + (n + 1) * k := by
  have hb := chooseTwoBound (j-s) (k-j) n (by omega)
  have he : j - s + (k - j) = k - s := by omega
  rw [he] at hb
  have hprod : n * (k-j) + n*j = n*k := by
    rw [← Nat.mul_add]
    congr 1
    omega
  rw [show k+1-s = (k-s)+1 by omega, chooseTwoSucc, Nat.add_mul, Nat.one_mul]
  omega

/-- The sign of the summand after its positive-base power has been removed. -/
def signedCoefficient (s j : ℕ) (c m : ℤ) : ℤ :=
  (-1 : ℤ) ^ (j-s) * (-1 : ℤ) ^ ((j-s).choose 2) * c * m

private theorem splitTerm (p : ℤ) (e s j : ℕ) (c m : ℤ) :
    (-1 : ℤ)^(j-s) * (-(p^e))^((j-s).choose 2) * c * m =
      p^(e * (j-s).choose 2) * signedCoefficient s j c m := by
  rw [show -(p^e) = (-1 : ℤ) * p^e by ring, mul_pow, ← pow_mul]
  unfold signedCoefficient
  ring

/-- A single surviving term in the divided moment expansion, even when the
code size exceeds the threshold by less than a full power of p^e. -/
theorem momentFactorization
    (n k s e L : ℕ) (p A : ℤ) (c M : ℕ → ℤ)
    (hp : 1 < p) (he : 0 < e) (hsk : s ≤ k) (hkn : k < n)
    (hsize : e * ((n+1)*k) < L)
    (hmoment : ∀ j, s ≤ j → j ≤ k → p^L ∣ p^(e*(n*j)) * M j)
    (hexpansion : A = ∑ j ∈ Finset.Icc s n,
      (-1 : ℤ)^(j-s) * (-(p^e))^((j-s).choose 2) * c j * M j) :
    ∃ z : ℤ, A = p^(e * (k+1-s).choose 2) *
      (signedCoefficient s (k+1) (c (k+1)) (M (k+1)) + p*z) := by
  let D := e * (k+1-s).choose 2
  let term := fun j => (-1 : ℤ)^(j-s) * (-(p^e))^((j-s).choose 2) * c j * M j
  have hrest : p^(D+1) ∣ ∑ j ∈ (Finset.Icc s n).erase (k+1), term j := by
    apply Finset.dvd_sum
    intro j hj
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hjlo, _⟩ := Finset.mem_Icc.mp hmem
    change p^(D+1) ∣ (-1 : ℤ)^(j-s) * (-(p^e))^((j-s).choose 2) * c j * M j
    rw [splitTerm]
    by_cases hj : j ≤ k
    · let E := e * (j-s).choose 2
      let B := e * (n*j)
      have hb := Nat.mul_le_mul_left e (earlierBound n k s j hjlo hj hkn)
      simp only [Nat.mul_add] at hb
      have hgap : B + (D+1) ≤ E+L := by
        dsimp [B,D,E]
        omega
      have hd : p^(B+(D+1)) ∣ p^E*(p^B*M j) := by
        apply (pow_dvd_pow p hgap).trans
        rw [pow_add]
        exact mul_dvd_mul_left _ (hmoment j hjlo hj)
      rw [pow_add] at hd
      have hnb : p^B ≠ 0 := pow_ne_zero _ (by omega)
      have hd' : p^B * p^(D+1) ∣ p^B * (p^E * M j) := by
        convert hd using 1; ring
      have hc : p^(D+1) ∣ p^E * M j := (mul_dvd_mul_iff_left hnb).mp hd'
      obtain ⟨w,hw⟩ := hc
      refine ⟨((-1 : ℤ)^(j-s) * (-1 : ℤ)^((j-s).choose 2) * c j) * w, ?_⟩
      unfold signedCoefficient
      change p^E * _ = _
      calc
        _ = ((-1 : ℤ)^(j-s) * (-1 : ℤ)^((j-s).choose 2) * c j) * (p^E * M j) := by ring
        _ = _ := by rw [hw]; ring
    · have hlt : (k+1-s).choose 2 < (j-s).choose 2 := by
        have hstep : (k+1-s).choose 2 < (k+1-s+1).choose 2 := by
          rw [chooseTwoSucc]
          omega
        exact hstep.trans_le (Nat.choose_le_choose 2 (by omega))
      have hd : D+1 ≤ e * (j-s).choose 2 :=
        Nat.mul_lt_mul_of_pos_left hlt he
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hd) _
  obtain ⟨z,hz⟩ := hrest
  refine ⟨z, ?_⟩
  have hlead : k+1 ∈ Finset.Icc s n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  change A = p^D * _
  calc
    A = ∑ j ∈ Finset.Icc s n, term j := hexpansion
    _ = (∑ j ∈ (Finset.Icc s n).erase (k+1), term j) + term (k+1) :=
      (Finset.sum_erase_add _ term hlead).symm
    _ = _ := by
      rw [hz, pow_succ, show term (k+1) = p^D *
        signedCoefficient s (k+1) (c (k+1)) (M (k+1)) from splitTerm ..]
      ring

private theorem notDvdSigned {p c m : ℤ} (h : ¬p ∣ c*m) (s j : ℕ) :
    ¬p ∣ signedCoefficient s j c m := by
  unfold signedCoefficient
  rcases neg_one_pow_eq_or ℤ (j-s) with h₁ | h₁ <;>
    rcases neg_one_pow_eq_or ℤ ((j-s).choose 2) with h₂ | h₂ <;> simpa [h₁,h₂] using h

/-- Divisibility, the quotient modulo p, and failure of the next power.
Taking p prime turns the last statement into an exact p-adic valuation. -/
theorem momentValuation
    (n k s e L : ℕ) (p A : ℤ) (c M : ℕ → ℤ)
    (hp : 1 < p) (he : 0 < e) (hsk : s ≤ k) (hkn : k < n)
    (hsize : e * ((n+1)*k) < L)
    (hmoment : ∀ j, s ≤ j → j ≤ k → p^L ∣ p^(e*(n*j)) * M j)
    (hexpansion : A = ∑ j ∈ Finset.Icc s n,
      (-1 : ℤ)^(j-s) * (-(p^e))^((j-s).choose 2) * c j * M j)
    (hlead : ¬p ∣ c (k+1) * M (k+1)) :
    let D := e * (k+1-s).choose 2
    p^D ∣ A ∧
      A / p^D ≡ signedCoefficient s (k+1) (c (k+1)) (M (k+1)) [ZMOD p] ∧
      ¬p^(D+1) ∣ A ∧ A ≠ 0 := by
  dsimp only
  let D := e * (k+1-s).choose 2
  let B := signedCoefficient s (k+1) (c (k+1)) (M (k+1))
  have hB : ¬p ∣ B := notDvdSigned hlead s (k+1)
  obtain ⟨z,hz⟩ := momentFactorization n k s e L p A c M hp he hsk hkn hsize hmoment hexpansion
  change A = p^D*(B+p*z) at hz
  have hne : p^D ≠ 0 := pow_ne_zero D (by omega)
  have hquot : A/p^D = B+p*z := by rw [hz, Int.mul_ediv_cancel_left _ hne]
  have hn : ¬p^(D+1) ∣ A := by
    intro h
    rw [hz, pow_succ] at h
    have hsum := (mul_dvd_mul_iff_left hne).mp h
    have hdiff := dvd_sub hsum (dvd_mul_right p z)
    apply hB
    simpa using hdiff
  refine ⟨⟨B+p*z, hz⟩, ?_, hn, ?_⟩
  · change A/p^D ≡ B [ZMOD p]
    rw [hquot, Int.add_modEq_left_iff]
    exact dvd_mul_right p z
  · intro hzero
    exact hn (hzero ▸ dvd_zero _)

/-- For a maximal-size code, the original q-power moment divisibilities give
the leading term modulo q itself, including when q is a proper prime power. -/
theorem maximalMomentValuation
    (n k s : ℕ) (q A : ℤ) (c M : ℕ → ℤ)
    (hq : 1 < q) (hsk : s ≤ k) (hkn : k < n)
    (hmoment : ∀ j, s ≤ j → j ≤ k → q^(n*(k+1-j)) ∣ M j)
    (hexpansion : A = ∑ j ∈ Finset.Icc s n,
      (-1 : ℤ)^(j-s) * (-q)^((j-s).choose 2) * c j * M j)
    (hlead : ¬q ∣ c (k+1) * M (k+1)) :
    let D := (k+1-s).choose 2
    q^D ∣ A ∧
      A / q^D ≡ signedCoefficient s (k+1) (c (k+1)) (M (k+1)) [ZMOD q] ∧
      ¬q^(D+1) ∣ A ∧ A ≠ 0 := by
  have hsize : 1 * ((n+1)*k) < n*(k+1) := by
    simp only [Nat.one_mul, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hm : ∀ j, s ≤ j → j ≤ k → q^(n*(k+1)) ∣ q^(1*(n*j)) * M j := by
    intro j hjlo hjhi
    have hsum : n*(k+1) = n*j + n*(k+1-j) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [hsum, pow_add, Nat.one_mul]
    exact mul_dvd_mul_left _ (hmoment j hjlo hjhi)
  simpa only [Nat.one_mul] using
    momentValuation n k s 1 (n*(k+1)) q A c M hq (by decide) hsk hkn hsize hm
      (by simpa only [pow_one] using hexpansion) hlead

#print axioms momentFactorization
#print axioms momentValuation
#print axioms maximalMomentValuation

end HermitianMoment

namespace HermitianRigidity

/-- Dimension split in a nonfield algebra. The first loss is r(n-r);
the other case has trivial kernel. -/
theorem split_bound (n k r : ℕ) (hp : 0 < r) (hs : r + r ≤ n) (hk : 0 < k) :
    r * (k+1) + (n-r) * (k+1-r) ≤ (n+1)*k := by
  have hr : r ≤ n := by omega
  by_cases small : r ≤ k+1
  · zify [hr, small] at *
    nlinarith [mul_nonneg (show (0:ℤ) ≤ r-1 by omega) (show (0:ℤ) ≤ n-r-1 by omega)]
  · rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ r), mul_zero, add_zero]
    nlinarith [Nat.mul_le_mul_right k hs, Nat.mul_le_mul_left r hk]

theorem maximum_above_threshold (n d : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    (n+1)*(n-d) < n*(n-d+1) := by
  zify [hn] at *
  nlinarith

section Algebra
variable {R : Type*} [Ring R] [StarRing R]

/-- Normalizing a left-right transformation by its left inverse produces
a single simultaneous adjoint equation. -/
theorem normalize (A B U H : R) (inv : U*A = 1) (self : star H = H)
    (image : star (A*H*B) = A*H*B) :
    H * (B*star U) = star (B*star U) * H := by
  have h : star (U*(A*H*B)*star U) = U*(A*H*B)*star U := by
    rw [star_mul, star_mul, star_star, image]
    simp only [mul_assoc]
  have eq : U*(A*H*B)*star U = H*(B*star U) := by
    simp only [← mul_assoc, inv, one_mul]
  rw [eq, star_mul, self] at h
  exact h.symm

theorem undo_normalization (A B U z : R) (inv : A*U = 1)
    (scalar : B*star U = z) : B = z*star A := by
  rw [← scalar, mul_assoc, ← star_mul, inv, star_one, mul_one]

/-- Intertwining passes to every power, with the identity included. -/
theorem intertwine_pow (H T : R) (cond : H*T = star T*H) (i : ℕ) :
    H*T^i = star (T^i)*H := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, star_mul, ← mul_assoc, ih, mul_assoc, cond]
    rw [← mul_assoc, ← star_mul, ← star_mul]
    rw [← pow_succ, ← pow_succ']

theorem spectral_vanish (H P : R) (idem : P*P=P)
    (swap : star P*H = H*(1-P)) : star P*H*P = 0 := by
  rw [swap, mul_assoc, sub_mul, one_mul, idem, sub_self, mul_zero]

theorem supplied_factors (C : Set R) (A B U : R) (linv : U*A = 1) (rinv : A*U = 1)
    (self : ∀ H ∈ C, star H = H) (image : ∀ H ∈ C, star (A*H*B) = A*H*B)
    (fixed : Set R)
    (rigid : ∀ T, (∀ H ∈ C, H*T = star T*H) → T ∈ fixed) :
    ∃ z ∈ fixed, B = z*star A := by
  exact ⟨B*star U, rigid _ (fun H h => normalize A B U H linv (self H h) (image H h)),
    undo_normalization A B U _ rinv rfl⟩
end Algebra

open Matrix
section Ranges
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

theorem rank_split (H P : Matrix I I K) (J : Matrix I I K)
    (idem : P*P=P) (swap : J*H = H*(1-P)) :
    H.rank = (H*P).rank + (H*(1-P)).rank := by
  let X := LinearMap.range (H*P).mulVecLin
  let Y := LinearMap.range (H*(1-P)).mulVecLin
  have hx : J*(H*P) = 0 := by
    rw [← mul_assoc, swap, mul_assoc, sub_mul, one_mul, idem, sub_self, mul_zero]
  have hy : J*(H*(1-P)) = H*(1-P) := by
    rw [← mul_assoc, swap, mul_assoc, mul_sub (1-P) 1 P, mul_one, sub_mul, one_mul, idem,
      sub_self, sub_zero]
  have join : X ⊔ Y = LinearMap.range H.mulVecLin := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨v,rfl⟩
        exact ⟨P *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec]⟩
      · rintro _ ⟨v,rfl⟩
        exact ⟨(1-P) *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec]⟩
    · rintro _ ⟨v,rfl⟩
      apply Submodule.mem_sup.mpr
      exact ⟨(H*P).mulVecLin v, ⟨v,rfl⟩, (H*(1-P)).mulVecLin v, ⟨v,rfl⟩, by
        simp only [mulVecLin_apply, ← add_mulVec, ← mul_add, add_sub_cancel, mul_one]⟩
  have meet : X ⊓ Y = ⊥ := by
    apply eq_bot_iff.mpr
    rintro x ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    have h0 : J *ᵥ x = 0 := by
      rw [← hv, mulVecLin_apply, mulVec_mulVec, hx, zero_mulVec]
    have h1 : J *ᵥ x = x := by
      rw [← hw, mulVecLin_apply, mulVec_mulVec, hy]
    exact h1.symm.trans h0
  have h := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [join, meet, finrank_bot, add_zero] at h
  exact h

theorem rank_is_even (H P J : Matrix I I K) (idem : P*P=P)
    (swap : J*H = H*(1-P)) (paired : (H*P).rank = (J*H).rank) :
    Even H.rank := by
  rw [swap] at paired
  exact ⟨(H*P).rank, by rw [rank_split H P J idem swap, ← paired]⟩
end Ranges

theorem consecutive (n : ℕ) (h : 0 < n) (a : Even n) (b : Even (n-1)) : False := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  omega

#print axioms split_bound
#print axioms maximum_above_threshold
#print axioms normalize
#print axioms undo_normalization
#print axioms intertwine_pow
#print axioms spectral_vanish
#print axioms supplied_factors
#print axioms rank_split
#print axioms rank_is_even
#print axioms consecutive
end HermitianRigidity
