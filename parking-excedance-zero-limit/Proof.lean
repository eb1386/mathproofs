import Mathlib

namespace ParkingZeroLimit

open Finset

def excedances {n : ℕ} (w : Fin n → Fin n) : ℕ :=
  ∑ i, if i < w i then 1 else 0

def hits {n : ℕ} (b : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, if b (σ i) ≤ i ∧ i < σ i then 1 else 0

/-- A one-based word is translated by subtracting one from every index and letter. -/
theorem excedance_coupling {n : ℕ} (b : Fin n → Fin n) (hb : ∀ j, b j ≤ j)
    (σ : Equiv.Perm (Fin n)) :
    excedances (b ∘ σ) + hits b σ = excedances σ := by
  unfold excedances hits
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi := hb (σ i)
  simp only [Function.comp_apply]
  by_cases h : i < b (σ i)
  · simp [h, not_le.mpr h, lt_of_lt_of_le h hi]
  · simp [h, le_of_not_gt h]

/-- Each permutation image has the same uniform marginal, by swapping its input. -/
theorem uniform_marginal {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    n * (∑ σ : Equiv.Perm (Fin n), f (σ i)) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ j, f j := by
  classical
  have swap_sum (j : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), f (σ i)) = ∑ σ : Equiv.Perm (Fin n), f (σ j) := by
    let e := (Equiv.swap i j).equivCongr (Equiv.refl (Fin n))
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), f ((e σ) i) := (e.sum_comp (fun σ => f (σ i))).symm
      _ = _ := by
        apply sum_congr rfl
        intro σ _
        change f (σ ((Equiv.swap i j).symm i)) = f (σ j)
        simp
  calc
    _ = ∑ _j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ i) := by simp
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), f (σ j) := by simp_rw [← swap_sum]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j, f (σ j) := sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ j, f j := by
      apply sum_congr rfl
      intro σ _
      exact Equiv.sum_comp σ f
    _ = _ := by simp

/-- With denominators cleared, the expected strip count is precisely the parking area / n. -/
theorem mean_hits {n : ℕ} (b : Fin n → Fin n) :
    n * (∑ σ : Equiv.Perm (Fin n), hits b σ) =
      Fintype.card (Equiv.Perm (Fin n)) * ∑ j, (j.val - (b j).val) := by
  classical
  let cell (i j : Fin n) : ℕ := if b j ≤ i ∧ i < j then 1 else 0
  change n * (∑ σ : Equiv.Perm (Fin n), ∑ i, cell i (σ i)) = _
  calc
    _ = ∑ i : Fin n, n * ∑ σ : Equiv.Perm (Fin n), cell i (σ i) := by
      rw [sum_comm, mul_sum]
    _ = ∑ i : Fin n, Fintype.card (Equiv.Perm (Fin n)) * ∑ j, cell i j := by
      apply sum_congr rfl
      intro i _
      exact uniform_marginal i (cell i)
    _ = Fintype.card (Equiv.Perm (Fin n)) * ∑ j : Fin n, ∑ i : Fin n, cell i j := by
      rw [← mul_sum, sum_comm]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro j _
      have hI : (univ.filter fun i : Fin n => b j ≤ i ∧ i < j) = Ico (b j) j := by
        ext i
        simp
      simp [cell, hI, Fin.card_Ico]

#print axioms excedance_coupling
#print axioms mean_hits
end ParkingZeroLimit
