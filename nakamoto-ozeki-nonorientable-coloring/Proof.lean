module

public import Mathlib

@[expose] public section

namespace NonorientableSmallClass

def palette : Fin 6 → ℕ × ℕ := ![(1, 2), (3, 2), (3, 1), (2, 1), (2, 3), (1, 3)]

theorem cross_color : ∀ i j : Fin 6,
    (i = j ∨ i + 1 = j ∨ j + 1 = i) →
      (palette i).1 ≠ (palette j).2 ∧ (palette i).2 ≠ (palette j).1 := by
  decide

theorem period_swap : ∀ i : Fin 6, palette (i + 3) = (palette i).swap := by
  decide

theorem threshold_gap {s t : ℝ} (hs : s ≤ 1 / 3) (ht : t ≤ 1 / 3) :
    min s t ≤ s ∧ min s t ≤ t ∧ min s t ≤ 1 - s - t := by
  exact ⟨min_le_left _ _, min_le_right _ _, by linarith [min_le_left s t]⟩

theorem cannot_skip {x y a b g : ℝ} (hx : x < a) (hy : b < y)
    (hgap : g ≤ b - a) (hstep : y - x ≤ g) : False := by
  linarith

theorem enclosing_cost {len dist : ℝ} (hl : 6 ≤ len) (hn : 0 ≤ dist)
    (hd : dist ≤ 3 * len / 4) : 2 ≤ len * min (1 / 3) (3 / (1 + dist)) := by
  rcases le_total (1 / 3 : ℝ) (3 / (1 + dist)) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h, ← mul_div_assoc]
    apply (le_div_iff₀ (by linarith : 0 < 1 + dist)).2
    linarith

theorem outside_budget {dist w η : ℝ} (hd : 13 ≤ dist) (hw : 48 ≤ w)
    (hh : η ≤ 1 / 24) : max (2 / w) (3 / (1 + dist)) + η ≤ 1 / 3 := by
  have ha : 2 / w ≤ 1 / 24 := (div_le_iff₀ (by linarith)).2 (by linarith)
  have hb : 3 / (1 + dist) ≤ 3 / 14 := (div_le_iff₀ (by linarith)).2 (by linarith)
  rcases le_total (2 / w) (3 / (1 + dist)) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem exact_size {V : Type*} [DecidableEq V] (P A : Finset V) (r : ℕ)
    (h : Disjoint P A) (hl : P.card ≤ r) (hu : r ≤ P.card + A.card) :
    ∃ S ⊆ A, (P ∪ S).card = r := by
  obtain ⟨S, hSA, hsize⟩ := Finset.exists_subset_card_eq
    (show r - P.card ≤ A.card by omega)
  refine ⟨S, hSA, ?_⟩
  rw [Finset.card_union_of_disjoint (h.mono_right hSA), hsize]
  omega

theorem two_coordinates (k : ℕ) :
    (2 * k + 1) * (2 * k + 5) ≤ 6 * (k + 1)^2 := by
  nlinarith [Nat.zero_le (k^2)]

theorem sharp_enclosing_cost {len dist : ℝ} (hl : 6 ≤ len) (hn : 0 ≤ dist)
    (hd : dist ≤ 5 * len / 4 + 4) : 2 ≤ len * min (1 / 3) (5 / (1 + dist)) := by
  rcases le_total (1 / 3 : ℝ) (5 / (1 + dist)) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h, ← mul_div_assoc]
    apply (le_div_iff₀ (by linarith : 0 < 1 + dist)).2
    linarith

theorem lower_tail_sum {m : ℕ} {p : ℕ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ k < m, p k ≤ b * ((k : ℝ) + 1)^2) :
    (∑ k ∈ Finset.range m, p k / (((k : ℝ) + 1) * (k + 2))) ≤ (m : ℝ) * b := by
  calc
    _ ≤ ∑ _k ∈ Finset.range m, b := by
      apply Finset.sum_le_sum
      intro k hk
      apply (div_le_iff₀ (by positivity)).2
      apply (hp k (Finset.mem_range.mp hk)).trans
      apply mul_le_mul_of_nonneg_left _ hb
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    _ = _ := by simp

#print axioms cross_color
#print axioms period_swap
#print axioms threshold_gap
#print axioms cannot_skip
#print axioms enclosing_cost
#print axioms outside_budget
#print axioms exact_size
#print axioms two_coordinates
#print axioms sharp_enclosing_cost
#print axioms lower_tail_sum

end NonorientableSmallClass
