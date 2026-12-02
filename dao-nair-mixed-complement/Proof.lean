module

public import Mathlib

@[expose] public section

namespace DaoNairMixed

open MvPolynomial

abbrev V := Fin 5
abbrev S := Finset V

def first : S := {0, 1, 4}
def second : S := {2, 3, 4}
def high : S := {0, 1, 2, 3}

theorem missing_count :
    (Finset.univ.filter (fun s : S => s.card = 3 ∧ s ≠ first ∧ s ≠ second)).card = 8 ∧
    first.card = 3 ∧ second.card = 3 ∧ high.card = 4 ∧
    ¬first ⊆ high ∧ ¬second ⊆ high ∧ first ∪ second = Finset.univ := by decide

abbrev Exponent := V →₀ ℕ
noncomputable def unitExp (i : V) : Exponent := Finsupp.single i 1
noncomputable def expOf (s : S) : Exponent :=
  Finsupp.equivFunOnFinite.symm (fun v => if v ∈ s then 1 else 0)

private theorem exp_apply (s : S) (k : V) : expOf s k = if k ∈ s then 1 else 0 := rfl

private theorem coordinates_distinct (i j : V) : unitExp i = unitExp j ↔ i = j := by
  constructor
  · intro h
    by_contra hn
    have hx := DFunLike.congr_fun h i
    simp [unitExp, Ne.symm hn] at hx
  · rintro rfl
    rfl

/-- The ten one-variable multiples of the two cubics have disjoint multidegrees
between the generators. -/
theorem degree_four_gap (i j : V) : unitExp i + expOf first ≠ unitExp j + expOf second := by
  have witnesses : ∀ a b : V, ∃ k : V,
      (if a = k then 1 else 0) + (if k ∈ first then 1 else 0) ≠
      (if b = k then 1 else 0) + (if k ∈ second then 1 else 0) := by decide
  obtain ⟨k, hk⟩ := witnesses i j
  intro h
  exact hk (by simpa only [Finsupp.add_apply, unitExp, Finsupp.single_apply, exp_apply]
    using DFunLike.congr_fun h k)

variable {K : Type*} [CommRing K]

/-- Any homogeneous linear form, including zero. -/
noncomputable def linearForm (a : V → K) : MvPolynomial V K :=
  ∑ i, monomial (unitExp i) (a i)

private theorem own_coefficient (a : V → K) (s : S) (i : V) :
    ((linearForm a) * monomial (expOf s) 1).coeff (unitExp i + expOf s) = a i := by
  simp [linearForm, coordinates_distinct]

private theorem other_coefficient (a : V → K) (s t : S) (i : V)
    (h : ∀ j : V, unitExp j + expOf s ≠ unitExp i + expOf t) :
    ((linearForm a) * monomial (expOf s) 1).coeff (unitExp i + expOf t) = 0 := by
  simp [linearForm, Finset.sum_mul, monomial_mul_monomial, h]

/-- A relation on the cubic generators with homogeneous linear coefficients is zero. -/
theorem no_linear_relation (a b : V → K)
    (h : linearForm a * monomial (expOf first) 1 +
      linearForm b * monomial (expOf second) 1 = 0) : a = 0 ∧ b = 0 := by
  constructor
  · funext i
    have eq := congrArg (fun p : MvPolynomial V K => p.coeff (unitExp i + expOf first)) h
    change a i = 0
    change (linearForm a * monomial (expOf first) 1).coeff _ +
      (linearForm b * monomial (expOf second) 1).coeff _ = 0 at eq
    simpa only [own_coefficient,
      other_coefficient b second first i (fun j => Ne.symm (degree_four_gap i j)), add_zero] using eq
  · funext i
    have eq := congrArg (fun p : MvPolynomial V K => p.coeff (unitExp i + expOf second)) h
    change b i = 0
    change (linearForm a * monomial (expOf first) 1).coeff _ +
      (linearForm b * monomial (expOf second) 1).coeff _ = 0 at eq
    simpa only [own_coefficient, other_coefficient a first second i (fun j => degree_four_gap j i),
      zero_add] using eq

/-- In contrast, the two explicit quadratic coefficients give a nonzero syzygy. -/
theorem quadratic_relation [Nontrivial K] :
    let u : MvPolynomial V K := monomial (expOf {2, 3}) 1
    let v : MvPolynomial V K := monomial (expOf {0, 1}) 1
    u ≠ 0 ∧ v ≠ 0 ∧ u * monomial (expOf first) 1 + (-v) * monomial (expOf second) 1 = 0 := by
  have h : expOf {2, 3} + expOf first = expOf {0, 1} + expOf second := by
    ext k
    simp only [Finsupp.add_apply, exp_apply]
    fin_cases k <;> decide
  simp [monomial_eq_zero, monomial_mul_monomial, h]

#print axioms missing_count
#print axioms degree_four_gap
#print axioms no_linear_relation
#print axioms quadratic_relation

end DaoNairMixed
