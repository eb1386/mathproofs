module
public import Mathlib
@[expose] public section

namespace WilliamsonPrimeSquare

/-- Spectral step at the lone exceptional opposite fiber pair. -/
theorem exceptional_character {K : Type*} [Field K] (a b z u k : K)
    (hd : a - b = k * (z - u)) (hn : a * b = k^2) (hu : z * u = 1) :
    a = k*z ∨ a = -(k*u) := by
  have prod : (a-k*z)*(a+k*u) = 0 := by
    linear_combination a * hd + hn - k^2 * hu
  rcases mul_eq_zero.mp prod with eq | eq
  · exact Or.inl (sub_eq_zero.mp eq)
  · exact Or.inr (eq_neg_of_add_eq_zero_left eq)

/-- At prime block size at least five, one word cannot have only pure fibers. -/
theorem pure_fibers_exceed_budget (p : ℕ) (hp : 5 ≤ p) (r : Fin p → ℤ)
    (pure : ∀ j, r j = p ∨ r j = -(p : ℤ)) :
    4 * (p : ℤ)^2 < ∑ j, r j ^ 2 := by
  have hsq (j : Fin p) : r j ^ 2 = (p : ℤ)^2 := by
    rcases pure j with eq | eq <;> rw [eq]
    ring
  simp_rw [hsq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hf : (4 : ℤ) < p := by omega
  exact mul_lt_mul_of_pos_right hf (by positivity)

def nine : Fin 4 → Fin 9 → ℤ :=
  ![![1,1,1,1,1,-1,-1,-1,1], ![1,1,1,1,-1,1,-1,1,-1],
    ![1,-1,-1,1,1,1,-1,1,1], ![1,-1,1,1,-1,1,1,-1,1]]

def corr9 (a b : Fin 9 → ℤ) (k : Fin 9) : ℤ := ∑ t, a t * b (t+k)

theorem length_nine_sharp :
    (∀ i j : Fin 4, ∀ k, corr9 (nine i) (nine j) k = corr9 (nine j) (nine i) k) ∧
    (∀ k, ∑ i : Fin 4, corr9 (nine i) (nine i) k = if k = 0 then 36 else 0) ∧
    (¬ ∃ c : Fin 9, ∀ i t, nine i (c+t) = nine i (c-t)) := by
  decide +kernel

#print axioms exceptional_character
#print axioms pure_fibers_exceed_budget
#print axioms length_nine_sharp

end WilliamsonPrimeSquare
