module

public import Mathlib

public section

/-! Four-row product counts are invariants of signed row/column equivalence.
The counting statements apply to any integer matrix. The disjointness check
at the end concerns the supplied integers, whose connection to the eleven
order-356 matrices is checked by the separate enumerations. -/

namespace RussoFourRows

open Finset

variable {R C R' C' : Type*}

/-- The usual Hadamard equivalence operations with arbitrary permutations and
independent signs for every row and every column. Integer units are ±1. -/
@[ext] structure SignedRelabeling (A : Matrix R C ℤ) (B : Matrix R' C' ℤ) where
  rows : R ≃ R'
  cols : C ≃ C'
  rowSign : R → ℤˣ
  colSign : C → ℤˣ
  entries : ∀ i j, B (rows i) (cols j) = (rowSign i : ℤ) * (colSign j : ℤ) * A i j

/-- Sum the columnwise products of the rows in an unordered subset. -/
def productSum [Fintype C] (A : Matrix R C ℤ) (S : Finset R) : ℤ :=
  ∑ j, ∏ i ∈ S, A i j

/-- Each unordered four-element subset of the row indices is counted once. -/
def countFour [Fintype R] [Fintype C] (A : Matrix R C ℤ) (P : ℤ → Prop)
    [DecidablePred P] : ℕ :=
  ((univ.powersetCard 4).filter (fun S => P |productSum A S|)).card

private theorem sign_four (u : ℤˣ) : (u : ℤ)^4 = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num

private theorem sign_abs (u : ℤˣ) : |(u : ℤ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num

variable {A : Matrix R C ℤ} {B : Matrix R' C' ℤ}

/-- Column signs occur four times. The remaining product of row signs is
constant across all columns, so taking absolute values removes it. -/
theorem abs_productSum [Fintype C] [Fintype C']
    (e : SignedRelabeling A B) (S : Finset R) (four : S.card = 4) :
    |productSum B (S.map e.rows.toEmbedding)| = |productSum A S| := by
  have term (j : C) :
      (∏ i ∈ S.map e.rows.toEmbedding, B i (e.cols j)) =
        (∏ i ∈ S, (e.rowSign i : ℤ)) * ∏ i ∈ S, A i j := by
    simp only [Finset.prod_map,Equiv.toEmbedding_apply,e.entries,Finset.prod_mul_distrib,
      Finset.prod_const,four,sign_four,mul_one]
  have sum :
      productSum B (S.map e.rows.toEmbedding) =
        (∏ i ∈ S, (e.rowSign i : ℤ)) * productSum A S := by
    unfold productSum
    rw [← e.cols.sum_comp (fun j => ∏ i ∈ S.map e.rows.toEmbedding, B i j)]
    simp_rw [term]
    rw [Finset.mul_sum]
  rw [sum,abs_mul,Finset.abs_prod]
  simp [sign_abs]

/-- Per-subset membership in any absolute-value bin, including a tail bin,
is preserved in both directions. -/
theorem four_bin_iff [Fintype C] [Fintype C'] (e : SignedRelabeling A B)
    (P : ℤ → Prop) (S : Finset R) (four : S.card = 4) :
    P |productSum A S| ↔ P |productSum B (S.map e.rows.toEmbedding)| := by
  rw [abs_productSum e S four]

/-- Signed row and column equivalence preserves every four-row bin count. -/
theorem countFour_eq [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (e : SignedRelabeling A B) (P : ℤ → Prop) [DecidablePred P] :
    countFour A P = countFour B P := by
  classical
  apply Finset.card_equiv e.rows.finsetCongr
  intro S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and,Equiv.finsetCongr_apply,card_map]
  by_cases four : S.card = 4
  · simp only [four,true_and]
    exact four_bin_iff e P S four
  · simp [four]

/-- Transposition exchanges the row and column transformations. -/
def SignedRelabeling.transpose (e : SignedRelabeling A B) :
    SignedRelabeling A.transpose B.transpose where
  rows := e.cols
  cols := e.rows
  rowSign := e.colSign
  colSign := e.rowSign
  entries := by
    intro i j
    simpa only [Matrix.transpose_apply,mul_comm (e.colSign i : ℤ)] using e.entries j i

/-- Allowing transpose exchanges the two oriented counts, or preserves
both of them. The test works for any choice of absolute-value predicate. -/
theorem counts_up_to_transpose [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (P : ℤ → Prop) [DecidablePred P]
    (h : Nonempty (SignedRelabeling A B) ∨ Nonempty (SignedRelabeling A B.transpose)) :
    (countFour A P = countFour B P ∧ countFour A.transpose P = countFour B.transpose P) ∨
    (countFour A P = countFour B.transpose P ∧ countFour A.transpose P = countFour B P) := by
  rcases h with same|swapped
  · obtain ⟨e⟩ := same
    exact Or.inl ⟨countFour_eq e P,countFour_eq e.transpose P⟩
  · obtain ⟨e⟩ := swapped
    exact Or.inr ⟨countFour_eq e P,countFour_eq e.transpose P⟩

/-- One observed row count suffices to rule out both orientations if it
differs from both the row count and the column count of the other matrix. -/
theorem inequivalent_of_two_mismatches [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (P : ℤ → Prop) [DecidablePred P]
    (rows : countFour A P ≠ countFour B P)
    (cols : countFour A P ≠ countFour B.transpose P) :
    ¬ (Nonempty (SignedRelabeling A B) ∨ Nonempty (SignedRelabeling A B.transpose)) := by
  intro equiv
  rcases counts_up_to_transpose P equiv with h|h
  · exact rows h.1
  · exact cols h.1

/-- Count the four-row subsets in the bin that contain a specified row. -/
def rootCount [Fintype R] [Fintype C] [DecidableEq R] (A : Matrix R C ℤ)
    (P : ℤ → Prop) [DecidablePred P] (i : R) : ℕ :=
  ((univ.powersetCard 4).filter (fun S => i ∈ S ∧ P |productSum A S|)).card

/-- Relabeling sends the signature of a distinguished row to the signature
of its image row. Applying this to the transpose gives column covariance. -/
theorem rootCount_eq [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    [DecidableEq R] [DecidableEq R'] (e : SignedRelabeling A B)
    (P : ℤ → Prop) [DecidablePred P] (i : R) :
    rootCount A P i = rootCount B P (e.rows i) := by
  classical
  apply Finset.card_equiv e.rows.finsetCongr
  intro S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and,Equiv.finsetCongr_apply,card_map,
    mem_map_equiv,Equiv.symm_apply_apply]
  by_cases four : S.card = 4
  · rw [abs_productSum e S four]
  · simp [four]

/-- If every row and every column is identified by two rooted bin counts, a
signed automorphism fixes their indices. Nonvanishing entries then force
all row and column signs to agree on one global sign. -/
theorem automorphism_rigidity [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    [Nonempty R] [Nonempty C] (e : SignedRelabeling A A)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (rows : Function.Injective fun i => (rootCount A P i,rootCount A Q i))
    (cols : Function.Injective fun j => (rootCount A.transpose P j,rootCount A.transpose Q j))
    (full : ∀ i j, A i j ≠ 0) :
    (∀ i, e.rows i = i) ∧ (∀ j, e.cols j = j) ∧
    ∃ s : ℤˣ, (∀ i, e.rowSign i = s) ∧ (∀ j, e.colSign j = s) := by
  have rfix (i : R) : e.rows i = i :=
    rows (Prod.ext (rootCount_eq e P i).symm (rootCount_eq e Q i).symm)
  have cfix (j : C) : e.cols j = j :=
    cols (Prod.ext (rootCount_eq e.transpose P j).symm (rootCount_eq e.transpose Q j).symm)
  have agree (i : R) (j : C) : e.rowSign i = e.colSign j := by
    have equation := e.entries i j
    rw [rfix,cfix] at equation
    have signs : (1 : ℤ) = (e.rowSign i : ℤ)*(e.colSign j : ℤ) :=
      mul_right_cancel₀ (full i j) (by simpa only [one_mul] using equation)
    rcases Int.units_eq_one_or (e.rowSign i) with h₁|h₁ <;>
      rcases Int.units_eq_one_or (e.colSign j) with h₂|h₂ <;>
      rw [h₁,h₂] at signs ⊢ <;> norm_num at signs
  obtain ⟨i₀⟩ := ‹Nonempty R›
  obtain ⟨j₀⟩ := ‹Nonempty C›
  exact ⟨rfix,cfix,e.rowSign i₀,fun i => (agree i j₀).trans (agree i₀ j₀).symm,
    fun j => (agree i₀ j).symm⟩

/-- Simultaneously changing every row and every column by the same sign
preserves any matrix, with no injectivity or nonzero-entry assumption. -/
def globalSign (A : Matrix R C ℤ) (s : ℤˣ) : SignedRelabeling A A where
  rows := Equiv.refl _
  cols := Equiv.refl _
  rowSign := fun _ => s
  colSign := fun _ => s
  entries := by
    intro i j
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp

/-- When the two signatures are injective, each signed automorphism is
precisely one of the two constant relabelings. -/
theorem automorphism_eq_global [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    [Nonempty R] [Nonempty C] (e : SignedRelabeling A A)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (rows : Function.Injective fun i => (rootCount A P i,rootCount A Q i))
    (cols : Function.Injective fun j => (rootCount A.transpose P j,rootCount A.transpose Q j))
    (full : ∀ i j, A i j ≠ 0) : e = globalSign A 1 ∨ e = globalSign A (-1) := by
  obtain ⟨rf,cf,s,rs,cs⟩ := automorphism_rigidity e P Q rows cols full
  have eq : e = globalSign A s :=
    SignedRelabeling.ext (Equiv.ext rf) (Equiv.ext cf) (funext rs) (funext cs)
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact Or.inl eq
  · exact Or.inr eq

/-- The row, column count pairs transcribed from the independent enumerations,
in Russo's input order. Lean checks that these 22 literal integers are distinct. -/
theorem reported_tail_counts_distinct :
    ([186,188,187,192,280,284,154,153,220,217,230,226,210,207,237,228,
      121,130,167,156,196,200] : List ℕ).Nodup := by decide +kernel

#print axioms abs_productSum
#print axioms four_bin_iff
#print axioms countFour_eq
#print axioms counts_up_to_transpose
#print axioms inequivalent_of_two_mismatches
#print axioms rootCount_eq
#print axioms automorphism_rigidity
#print axioms automorphism_eq_global
#print axioms reported_tail_counts_distinct

end RussoFourRows
