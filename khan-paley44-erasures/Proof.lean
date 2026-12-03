module
public import Mathlib
@[expose] public section

namespace KhanPaley44
open Finset

/-- Three incidence moments suffice to place at most three erased columns in one block. -/
theorem eight_retained_of_design_moments {α : Type*} (blocks : Finset α) (hits : α → ℤ)
    (size : blocks.card = 3612)
    (first : ∑ b ∈ blocks, hits b = 21 * 903)
    (second : ∑ b ∈ blocks, hits b * (hits b - 1) = 21 * 20 * 210)
    (third : ∑ b ∈ blocks, hits b * (hits b - 1) * (hits b - 2) = 21 * 20 * 19 * 45) :
    ∃ b ∈ blocks, hits b ≤ 3 := by
  by_contra! h
  have nonneg : 0 ≤ ∑ b ∈ blocks, (hits b - 4) * (hits b - 7)^2 :=
    sum_nonneg fun b hb => mul_nonneg (by have := h b hb; omega) (sq_nonneg _)
  have expand (x : ℤ) :
      (x-4)*(x-7)^2 = x*(x-1)*(x-2) - 15*(x*(x-1)) + 88*x - 196 := by ring
  simp only [expand, sum_sub_distrib, sum_add_distrib, ← mul_sum, first, second, third,
    sum_const, nsmul_eq_mul, size] at nonneg
  norm_num at nonneg

/-- A replacement orthogonal basis cannot use any original line in the support of a
new line. Small numbers of new lines therefore force the old basis itself. -/
theorem unique_basis_of_new_line_bounds {α : Type*} [DecidableEq α]
    (original returned : Finset α) (support : α → Finset α) (cap : ℕ)
    (size : original.card = returned.card)
    (few : (returned \ original).card ≤ cap)
    (many : ∀ y ∈ returned \ original, cap < (support y).card)
    (excluded : ∀ y ∈ returned \ original, support y ⊆ original \ returned) :
    returned = original := by
  apply eq_of_subset_of_card_le _ size.le
  intro y hy
  by_contra hold
  have hnew : y ∈ returned \ original := mem_sdiff.mpr ⟨hy, hold⟩
  have high := many y hnew
  have low := card_le_card (excluded y hnew)
  have balanced := card_sdiff_comm (t := returned) (s := original) size
  omega

/-- The width-22 cover uses an integer polynomial with two consecutive roots. -/
theorem seven_retained_of_design_moments {α : Type*} (blocks : Finset α) (hits : α → ℤ)
    (size : blocks.card = 3612)
    (first : ∑ b ∈ blocks, hits b = 22 * 903)
    (second : ∑ b ∈ blocks, hits b * (hits b - 1) = 22 * 21 * 210)
    (third : ∑ b ∈ blocks, hits b * (hits b - 1) * (hits b - 2) = 22 * 21 * 20 * 45) :
    ∃ b ∈ blocks, hits b ≤ 4 := by
  by_contra! h
  have nonneg : 0 ≤ ∑ b ∈ blocks, (hits b - 5) * ((hits b - 9) * (hits b - 10)) := by
    apply sum_nonneg
    intro b hb
    apply mul_nonneg (by have := h b hb; omega)
    by_cases hh : hits b ≤ 9
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have expand (x : ℤ) :
      (x-5)*((x-9)*(x-10)) = x*(x-1)*(x-2) - 21*(x*(x-1)) + 162*x - 450 := by ring
  simp only [expand, sum_sub_distrib, sum_add_distrib, ← mul_sum, first, second, third,
    sum_const, nsmul_eq_mul, size] at nonneg
  norm_num at nonneg

/-- Two candidate bases exhaust all possibilities if cross pairs are incompatible. -/
theorem two_bases_of_no_mixing {α : Type*} [DecidableEq α]
    (old switched basis : Finset α) (same : old.card = switched.card)
    (full : old.card = basis.card) (lines : basis ⊆ old ∪ switched)
    (mixed : ∀ x ∈ old, ∀ y ∈ switched, x ∈ basis → y ∉ basis) :
    basis = old ∨ basis = switched := by
  by_cases h : basis ⊆ old
  · exact Or.inl (eq_of_subset_of_card_le h full.le)
  · right
    obtain ⟨y, hy, hyold⟩ := Finset.not_subset.mp h
    have hys : y ∈ switched := (mem_union.mp (lines hy)).resolve_left hyold
    apply eq_of_subset_of_card_le _ (same.symm.trans full).le
    intro x hx
    exact (mem_union.mp (lines hx)).resolve_left (fun hxo => mixed x hxo y hys hx hy)

#print axioms seven_retained_of_design_moments
#print axioms two_bases_of_no_mixing
#print axioms eight_retained_of_design_moments
#print axioms unique_basis_of_new_line_bounds
end KhanPaley44
