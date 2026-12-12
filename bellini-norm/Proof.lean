import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.NormNum

namespace BelliniNorm

section Operators
variable {C E V : Type*} [AddCommGroup C] [Field E] [AddCommGroup V] [Module E V]

/-- Right multiplication of a code of operators by a fixed operator. -/
def rightProduct (H : C →+ (V →ₗ[E] V)) (S : V →ₗ[E] V) : C →+ (V →ₗ[E] V) where
  toFun c := (H c).comp S
  map_zero' := by simp
  map_add' c d := by simp [LinearMap.add_comp]

/-- A nonzero value of S supplies the common point of every word in the kernel.
At most one nonzero word kills that point, so the kernel has size at most two. -/
theorem rankOneExcluded [Finite C] (H : C →+ (V →ₗ[E] V)) (S : V →ₗ[E] V)
    (size : Nat.card C = 32) (u : V) (hu : S u ≠ 0)
    (apn : ∀ v : V, v ≠ 0 → ∀ i j : C, i ≠ 0 → j ≠ 0 →
      H i v = 0 → H j v = 0 → i = j)
    (imageSize : Nat.card (rightProduct H S).range ≤ 2) : False := by
  classical
  let f := rightProduct H S
  let label : f.ker → Bool := fun x => decide (x.val = 0)
  have eval (x : f.ker) : H x.val (S u) = 0 :=
    LinearMap.congr_fun (show (H x.val).comp S = 0 from x.property) u
  have inj : Function.Injective label := by
    intro x y h
    by_cases hx : x.val = 0
    · by_cases hy : y.val = 0
      · exact Subtype.ext (hx.trans hy.symm)
      · simp only [label, decide_eq_decide] at h
        exact False.elim (hy (h.mp hx))
    · by_cases hy : y.val = 0
      · simp only [label, decide_eq_decide] at h
        exact False.elim (hx (h.mpr hy))
      · exact Subtype.ext (apn (S u) hu x.val y.val hx hy (eval x) (eval y))
  have kernelSize : Nat.card f.ker ≤ 2 := by
    simpa using Nat.card_le_card_of_injective label inj
  have bound := Nat.mul_le_mul kernelSize imageSize
  rw [AddSubgroup.card_ker_mul_card_range, size] at bound
  omega

/-- A product by a rank-two operator cannot vanish on a word of rank at least four
in dimension five. With at most sixteen possible products this excludes the case. -/
theorem rankTwoExcluded [Finite C] [FiniteDimensional E V] (H : C →+ (V →ₗ[E] V))
    (S : V →ₗ[E] V) (size : Nat.card C = 32) (dim : Module.finrank E V = 5)
    (minRank : ∀ c : C, c ≠ 0 → 4 ≤ Module.finrank E (H c).range)
    (rankS : Module.finrank E S.range = 2)
    (imageSize : Nat.card (rightProduct H S).range ≤ 16) : False := by
  let f := rightProduct H S
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro c hc
    by_contra hcz
    have inc : S.range ≤ (H c).ker := LinearMap.range_le_ker_iff.mpr hc
    have bound := Submodule.finrank_mono inc
    have eq := (H c).finrank_range_add_finrank_ker
    have lower := minRank c hcz
    omega
  have : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  have bound := Nat.card_le_card_of_injective f.rangeRestrict
    (fun x y h => inj (congrArg Subtype.val h))
  change Nat.card C ≤ Nat.card (rightProduct H S).range at bound
  omega
end Operators

/-- Encoding a Hermitian two-by-two matrix by two binary diagonal entries and
one element of the four-element field gives the product-space cardinal bound. -/
theorem twoByTwoBound (W E : Type*) [Finite E] (q : Nat.card E = 4)
    (enc : W → Fin 2 × Fin 2 × E) (inj : Function.Injective enc) : Nat.card W ≤ 16 := by
  have bound := Nat.card_le_card_of_injective enc inj
  simpa [Nat.card_prod, q] using bound

/-- Binary diagonal labels and the upper right coefficient determine the full
Hermitian matrix. The opposite entry is obtained by the given conjugation. -/
theorem hermitianTwoBound (W E : Type*) [Finite E] (q : Nat.card E = 4)
    (matrix : W → Fin 2 → Fin 2 → E) (faithful : Function.Injective matrix)
    (diagonal : W → Fin 2 → Fin 2) (embed : Fin 2 → E) (bar : E → E)
    (diag : ∀ w i, matrix w i i = embed (diagonal w i))
    (opposite : ∀ w, matrix w 1 0 = bar (matrix w 0 1)) : Nat.card W ≤ 16 := by
  apply twoByTwoBound W E q (fun w => (diagonal w 0, diagonal w 1, matrix w 0 1))
  intro x y h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun z : Fin 2 × Fin 2 × E => z.2.1) h
  have hu := congrArg (fun z : Fin 2 × Fin 2 × E => z.2.2) h
  apply faithful
  funext i j
  fin_cases i <;> fin_cases j
  · exact (diag x 0).trans ((congrArg embed h0).trans (diag y 0).symm)
  · exact hu
  · exact (opposite x).trans ((congrArg bar hu).trans (opposite y).symm)
  · exact (diag x 1).trans ((congrArg embed h1).trans (diag y 1).symm)

/-- An off-diagonal rank is twice the cross-block rank. Minimum rank four
in dimension five leaves a single possible split and a full-row-rank cross block. -/
theorem evenSplit (a b r : ℕ) (split : a + b = 5) (ordered : a ≤ b)
    (cross : r ≤ a) (rank : 4 ≤ 2 * r) : a = 2 ∧ b = 3 ∧ r = 2 := by omega

/-- In a full-row-rank off-diagonal block the radical lies in the second
summand, since the reverse block is injective. -/
theorem radicalInLarger {E U V : Type*} [Field E] [AddCommGroup U] [Module E U]
    [AddCommGroup V] [Module E V] (X : V →ₗ[E] U) (Y : U →ₗ[E] V)
    (reverseInj : Function.Injective Y) (z : U × V) (hz : (X z.2, Y z.1) = 0) :
    z.1 = 0 ∧ z.2 ∈ X.ker := by
  exact ⟨reverseInj ((congrArg Prod.snd hz).trans (map_zero Y).symm), congrArg Prod.fst hz⟩

/-- Thirty-one distinct radical lines cannot lie in a three-dimensional
eigenspace over the four-element field. -/
theorem offDiagonalExcluded (C E V : Type*) [Zero C] [Fintype C] [Field E] [Fintype E]
    [AddCommGroup V] [Module E V] [Finite V] (size : Fintype.card C = 32)
    (q : Nat.card E = 4) (dim : Module.finrank E V = 3)
    (line : {x : C // x ≠ 0} → Projectivization E V) :
    ¬ Function.Injective line := by
  classical
  have target := Projectivization.card_of_finrank E V dim
  have lines : Nat.card (Projectivization E V) = 21 := by
    rw [q] at target
    simpa [Finset.sum_range_succ] using target
  intro hi
  have source : Nat.card {x : C // x ≠ 0} = 31 := by
    simp [Nat.card_eq_fintype_card, size]
  have bound := Nat.card_le_card_of_injective line hi
  omega

/-- The nontrivial field degree in the remaining odd-degree branch. -/
theorem normDegree (m : ℕ) (nontrivial : 1 < m) (divides : m ∣ 5) : m = 5 := by
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp divides with h | h
  · omega
  · exact h

/-- Once the odd field and the four-element coefficient field form a scalar
tower, the tower law forces extension degree five and dimension one at the top. -/
theorem normTower (E L V : Type*) [Field E] [Field L] [Algebra E L] [AddCommGroup V]
    [Module E V] [Module L V] [IsScalarTower E L V] (dim : Module.finrank E V = 5)
    (nontrivial : 1 < Module.finrank E L) :
    Module.finrank E L = 5 ∧ Module.finrank L V = 1 := by
  have tower := (Module.finrank_mul_finrank E L V).trans dim
  have degree := normDegree _ nontrivial ⟨Module.finrank L V, tower.symm⟩
  rw [degree] at tower
  exact ⟨degree, by omega⟩

theorem stabilizerOrderFive (G : Type*) [Group G] [Fintype G]
    (divides : 5 ∣ Fintype.card G) : ∃ g : G, orderOf g = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact exists_prime_orderOf_dvd_card 5 divides

#print axioms rankOneExcluded
#print axioms rankTwoExcluded
#print axioms twoByTwoBound
#print axioms hermitianTwoBound
#print axioms evenSplit
#print axioms radicalInLarger
#print axioms offDiagonalExcluded
#print axioms normDegree
#print axioms normTower
#print axioms stabilizerOrderFive

end BelliniNorm

namespace BelliniNormMoments

/-- The integer summand vanishes at nullities zero and one, and is positive
at every larger nullity. -/
theorem nullity_gap (h : ℕ) :
    0 ≤ (4 : ℤ)^h + (-2 : ℤ)^h - 2 ∧
      ((4 : ℤ)^h + (-2 : ℤ)^h - 2 = 0 ↔ h ≤ 1) := by
  by_cases small : h ≤ 1
  · interval_cases h <;> norm_num
  · have large : 2 ≤ h := by omega
    have bound : (16 : ℤ) ≤ 4^h := calc
      (16 : ℤ) = 4^2 := by norm_num
      _ ≤ 4^h := pow_le_pow_right₀ (by norm_num) large
    have power : ((-2 : ℤ)^h)^2 = (4 : ℤ)^h := calc
      ((-2 : ℤ)^h)^2 = ((-2 : ℤ)^2)^h := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = (4 : ℤ)^h := by norm_num
    have pos : 0 < (4 : ℤ)^h + (-2 : ℤ)^h - 2 := by
      nlinarith [sq_nonneg ((-2 : ℤ)^h + 1)]
    exact ⟨pos.le, by simp [ne_of_gt pos, small]⟩

/-- The incidence and signed character moments force nullity at most one
on every label, also allowing the vacuous empty set. -/
theorem nullity_at_most_one {W : Type*} (s : Finset W) (h : W → ℕ)
    (incidence : ∑ i ∈ s, (4 : ℤ)^(h i) = 2 * (s.card : ℤ))
    (character : ∑ i ∈ s, (-2 : ℤ)^(h i) = 0) :
    ∀ i ∈ s, h i ≤ 1 := by
  have total : ∑ i ∈ s, ((4 : ℤ)^(h i) + (-2 : ℤ)^(h i) - 2) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, incidence, character]
    simp [mul_comm]
  intro i hi
  apply (nullity_gap (h i)).2.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (nullity_gap (h j)).1)).mp total i hi

#print axioms nullity_gap
#print axioms nullity_at_most_one

end BelliniNormMoments
