import Mathlib

namespace TwinPrimeAutomorphisms

private theorem same_flip (a b c d : Bool) (h : a = c ↔ b = d) :
    a.xor b = c.xor d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem undo_flip (a b : Bool) : a.xor (a.xor b) = b := by
  cases a <;> cases b <;> rfl

/-- Preservation of the off-axis incidence relation forces one common color flip. -/
theorem common_character_flip {I J : Type*} (a a' : I → Bool) (b b' : J → Bool)
    (i₀ : I) (j₀ : J) (h : ∀ i j, a i = b j ↔ a' i = b' j) :
    ∃ e : Bool, (∀ i, a' i = (a i).xor e) ∧ (∀ j, b' j = (b j).xor e) := by
  have shift (i : I) (j : J) := same_flip _ _ _ _ (h i j)
  refine ⟨(a i₀).xor (a' i₀), ?_, ?_⟩
  · intro i
    rw [shift i₀ j₀, ← shift i j₀, undo_flip]
  · intro j
    rw [shift i₀ j, undo_flip]

/-- Two translates of zero-sum sets with the same invertible size have the same
    center whenever their sums agree. This is the horizontal-fiber recovery step. -/
theorem center_from_sum {F : Type*} [Field F] (s t : Finset F) (x y : F)
    (hs : ∑ a ∈ s, a = 0) (ht : ∑ a ∈ t, a = 0)
    (hc : t.card = s.card) (hu : (s.card : F) ≠ 0)
    (h : ∑ a ∈ s, (x + a) = ∑ a ∈ t, (y + a)) : x = y := by
  have summed (r : Finset F) (z : F) :
      (∑ a ∈ r, (z + a)) = (r.card : F) * z + ∑ a ∈ r, a := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [summed, summed, hs, ht, hc, add_zero, add_zero] at h
  exact mul_left_cancel₀ hu h

#print axioms common_character_flip
#print axioms center_from_sum

end TwinPrimeAutomorphisms
