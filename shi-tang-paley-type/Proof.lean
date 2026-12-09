module
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.FieldTheory.Finite.GaloisField
@[expose] public section

namespace PaleyType

/-- The quartet magnitude in units of four at trace magnitude 4j. -/
def rounded (a j : ℕ) : ℕ := if j % 2 = a % 2 then j else j + 1

def allowed (p j : ℕ) : Prop := j = 0 ∨ ¬ p ∣ j

/-- For the trace spectrum supplied by the elliptic-curve theorems, this
is the largest quartet magnitude in units of four, in every characteristic. -/
theorem spectrum_maximum (p a k : ℕ) (hp : 2 ≤ p) :
    IsGreatest {s : ℕ | ∃ j, j ≤ k ∧ allowed p j ∧ s = rounded a j}
      (if k ≠ 0 ∧ p ∣ k ∧ k % 2 ≠ a % 2 then k-1 else rounded a k) := by
  classical
  have mono : ∀ j t : ℕ, j ≤ t → rounded a j ≤ rounded a t := by
    intro j t h
    unfold rounded
    split_ifs <;> omega
  have previous {t : ℕ} (h : p ∣ t+1) : ¬ p ∣ t := by
    intro ht
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub h ht
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    omega
  by_cases hk : k = 0
  · subst k
    simp only [ne_eq, not_true_eq_false, false_and, ite_false]
    refine ⟨⟨0, le_rfl, Or.inl rfl, rfl⟩, ?_⟩
    rintro _ ⟨j, hj, _, rfl⟩
    exact mono _ _ hj
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  by_cases hd : p ∣ t+1
  · have ht : allowed p t := Or.inr (previous hd)
    have cap {j : ℕ} (hj : j ≤ t+1) (ok : allowed p j) : j ≤ t := by
      by_contra! q
      have e : j = t+1 := by omega
      rcases ok with h | h <;> subst j <;> omega
    by_cases he : (t+1)%2 = a%2
    · simp only [he, ne_eq, not_true_eq_false, and_false, ite_false]
      have eq : rounded a (t+1) = rounded a t := by
        unfold rounded
        split_ifs <;> omega
      refine ⟨⟨t, by omega, ht, eq⟩, ?_⟩
      rintro _ ⟨j, hj, _, rfl⟩
      exact mono _ _ hj
    · simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, hd, he, true_and, ite_true]
      have eq : t = rounded a t := by
        unfold rounded
        split_ifs <;> omega
      refine ⟨⟨t, by omega, ht, eq⟩, ?_⟩
      rintro _ ⟨j, hj, ok, rfl⟩
      rw [eq]
      exact mono _ _ (cap hj ok)
  · simp [hd]
    constructor
    · exact ⟨t+1, le_rfl, Or.inr hd, rfl⟩
    · rintro _ ⟨j, hj, _, rfl⟩
      exact mono _ _ hj

open Polynomial

/-- The exponent with e ternary digits all equal to one. -/
def ternaryOnes : ℕ → ℕ
  | 0 => 0
  | e+1 => 3*ternaryOnes e + 1

theorem twice_ternaryOnes (e : ℕ) : 2*ternaryOnes e+1 = 3^e := by
  induction e with
  | zero => decide
  | succ e ih => simp only [ternaryOnes, pow_succ]; omega

/-- Multiplying a cube by a cubic supported at 1,2,3 isolates its middle term. -/
theorem cubic_middle {K : Type*} [Field K] [CharP K 3] (a b : K)
    (g : Polynomial K) (m : ℕ) :
    ((X^3 + C b * X^2 + C a * X) * g^3).coeff (3*m+2) =
      b * (g.coeff m)^3 := by
  have hc (t) : (g^3).coeff t =
      if 3 ∣ t then (g.coeff (t/3))^3 else 0 := by
    rw [← map_frobenius_expand 3, coeff_map, coeff_expand (by decide : 0<3)]
    split_ifs <;> simp [frobenius_def]
  rw [add_mul, add_mul, coeff_add, coeff_add]
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hm : m = 0
  · subst m
    simp [hc]
  · have e1 : 3 ≤ 3*m+2 := by omega
    have e2 : 2 ≤ 3*m+2 := by omega
    have d1 : ¬3 ∣ 3*m-1 := by omega
    simp [e1,e2,hc,d1,show ¬3 ∣ 3*m+1 by omega]

/-- The coefficient controlling the quadratic character sum modulo three. -/
theorem central_coefficient {K : Type*} [Field K] [CharP K 3] (l : K) (e : ℕ) :
    ((X * (X-1) * (X-C l))^ternaryOnes e).coeff (2*ternaryOnes e) =
      (-(1+l))^ternaryOnes e := by
  have cubic : X * (X-1) * (X-C l) = X^3 + C (-(1+l))*X^2 + C l*X := by
    simp only [map_neg, map_add, map_one]
    ring
  induction e with
  | zero => simp [ternaryOnes]
  | succ e ih =>
      let m := ternaryOnes e
      change ((X*(X-1)*(X-C l))^(3*m+1)).coeff (2*(3*m+1)) = (-(1+l))^(3*m+1)
      have deg : 2*(3*m+1) = 3*(2*m)+2 := by omega
      rw [deg, pow_succ', Nat.mul_comm 3 m, pow_mul]
      rw [cubic] at ih ⊢
      rw [cubic_middle, ih]
      change (-(1+l)) * ((-(1+l))^m)^3 = (-(1+l))^(m*3+1)
      rw [← pow_mul, pow_succ' _ (m*3)]

set_option maxRecDepth 8192 in
/-- Characteristic-three obstruction for the actual integer Legendre sum. Zero contributes
nothing, so the sum ranges over the field units. -/
theorem legendre_trace_obstruction {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (card : Fintype.card K = 177147) (l : K) :
    let S : ℤ := ∑ x : Kˣ, quadraticChar K ((x:K)*((x:K)-1)*((x:K)-l))
    3 ∣ S → S=0 := by
  classical
  let f : Polynomial K := X*(X-1)*(X-C l)
  let P := f^88573
  let S : ℤ := ∑ x : Kˣ, quadraticChar K ((x:K)*((x:K)-1)*((x:K)-l))
  change 3 ∣ S → S=0
  intro hS
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  have hfd : f.natDegree ≤ 3 := by dsimp [f]; compute_degree
  have hpd : P.natDegree < 354292 := by
    have hh := natDegree_pow_le (p:=f) (n:=88573)
    change (f^88573).natDegree < _
    omega
  have h0 : P.coeff 0 = 0 := by simp [P, f, coeff_zero_eq_eval_zero]
  have hz : (S : K) = 0 := by
    obtain ⟨v, hv⟩ := hS
    have hthree : (3 : K) = 0 := by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero K 3
    rw [hv, Int.cast_mul, Int.cast_ofNat, hthree, zero_mul]
  have hs : (S : K) = ∑ x : Kˣ, P.eval (x:K) := by
    simp only [S, Int.cast_sum, quadraticChar_eq_pow_of_char_ne_two' hchar, card,
      P, f, eval_pow, eval_mul, eval_sub, eval_X, eval_one, eval_C]
  rw [hs] at hz
  simp_rw [eval_eq_sum_range' hpd] at hz
  rw [Finset.sum_comm] at hz
  simp_rw [← Finset.mul_sum, FiniteField.sum_pow_units K, card] at hz
  have hterm : P.coeff 177146 = 0 := by
    rw [Finset.sum_eq_single 177146] at hz
    · simpa using hz
    · intro i hi ine
      have hi' := Finset.mem_range.mp hi
      by_cases he : i=0
      · simp [he,h0]
      · have nd : ¬177146 ∣ i := by omega
        simp [nd]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by decide : 177146 < 354292))).elim
  have he : ternaryOnes 11 = 88573 := by decide
  have hc := central_coefficient l 11
  rw [he] at hc
  change P.coeff 177146 = (-(1+l))^88573 at hc
  rw [hterm] at hc
  have hl : l = -1 := by
    have hzero : -(1+l) = 0 := by
      by_contra hn
      exact pow_ne_zero 88573 hn hc.symm
    linear_combination -hzero
  have hneg : quadraticChar K (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [FiniteField.isSquare_neg_one_iff, card]; decide)
  have sign (x : K) : quadraticChar K ((-x)*(-x-1)*(-x-l)) =
      -quadraticChar K (x*(x-1)*(x-l)) := by
    rw [hl, show (-x)*(-x-1)*(-x-(-1:K)) = (-1)*(x*(x-1)*(x-(-1:K))) by ring,
      map_mul, hneg, neg_one_mul]
  have eq : S = -S := by
    dsimp [S]
    rw [← Finset.sum_neg_distrib]
    apply Fintype.sum_equiv (Equiv.mulLeft (-1 : Kˣ))
    intro x
    change quadraticChar K _ = -quadraticChar K
      (((-1 : K) * (x : K)) * ((-1 : K) * (x : K) - 1) * ((-1 : K) * (x : K) - l))
    rw [neg_one_mul, sign, neg_neg]
  omega

#print axioms legendre_trace_obstruction
#print axioms twice_ternaryOnes
#print axioms cubic_middle
#print axioms central_coefficient

/-- This numerical exclusion uses just the Hasse bound, divisibility of an
elliptic trace in characteristic three, the four exceptional rows, and parity. -/
theorem no_predicted_quartet (j t e : ℤ) (decompose : j = t+e)
    (traceBound : -841 ≤ t ∧ t ≤ 841) (ordinary : 3 ∣ t → t=0)
    (exceptions : e = -4 ∨ e = 0 ∨ e = 4) (residue : j % 8 = 4) :
    -836 ≤ j ∧ j ≤ 836 := by
  omega

/-- The Hasse bound and the exceptional-row conditions imply the uniform bound
when the nonexceptional sum is a signed Legendre sum over this field. -/
theorem legendre_quartet_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
    (card : Fintype.card K = 177147) (l : K) (j t e : ℤ)
    (trace : let S := ∑ x : Kˣ, quadraticChar K ((x:K)*((x:K)-1)*((x:K)-l));
      t = S ∨ t = -S)
    (hasse : -841 ≤ t ∧ t ≤ 841) (decompose : j = t+e)
    (exceptions : e = -4 ∨ e = 0 ∨ e = 4) (residue : j % 8 = 4) :
    -836 ≤ j ∧ j ≤ 836 := by
  apply no_predicted_quartet j t e decompose hasse _ exceptions residue
  intro ht
  have ob := legendre_trace_obstruction card l
  rcases trace with h | h
  · rw [h] at ht ⊢
    exact ob ht
  · rw [h] at ht ⊢
    rw [ob (dvd_neg.mp ht), neg_zero]

theorem corrected_endpoint :
    rounded (177148/4) 210 = 211 ∧ rounded (177148/4) 209 = 209 ∧
    ¬ allowed 3 210 ∧ allowed 3 209 ∧
    (177148 - 4*211)/8 = 22038 ∧ (177148 - 4*209)/8 = 22039 := by
  unfold allowed rounded
  decide +kernel

/-- The interval that defines the largest eligible multiple of four at a cube
cannot contain a multiple of 4p, for p congruent to three mod four. -/
theorem cube_endpoint_not_multiple (p u : ℕ) (hp : 3 ≤ p) (hr : p % 4 = 3)
    (lo : (2*p*u)^2 ≤ p^3) (hi : p^3 < (2*p*u+2)^2) : False := by
  have hp0 : 0 < p := by omega
  have mullo : p^2 * (4*u^2) ≤ p^2 * p := by nlinarith only [lo]
  have low := Nat.le_of_mul_le_mul_left mullo (by positivity)
  have gap : 4*u^2 + 3 ≤ p := by omega
  have hu : u ≤ u^2 := Nat.le_self_pow two_ne_zero u
  have lin : 4*u + 3 ≤ p := by omega
  have h₁ := Nat.mul_le_mul_left (p^2) gap
  have h₂ := Nat.mul_le_mul_left (2*p) lin
  nlinarith only [h₁, h₂, hi, hp, Nat.zero_le (p^2)]

#print axioms spectrum_maximum
#print axioms no_predicted_quartet
#print axioms legendre_quartet_bound
#print axioms corrected_endpoint
#print axioms cube_endpoint_not_multiple

end PaleyType

namespace PaleyQuartet

open Finset

private theorem row_divisibility (a b c d : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    (8 : ℤ) ∣ (1 + a*b) * (1 + a*c) * (1 - a*d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

/-- Four pairwise orthogonal sign columns have signed correlation congruent to their length. -/
theorem signed_column_correlation_mod_eight {ι : Type*} [Fintype ι] (a b c d : ι → ℤ)
    (ha : ∀ i, a i = 1 ∨ a i = -1) (hb : ∀ i, b i = 1 ∨ b i = -1)
    (hc : ∀ i, c i = 1 ∨ c i = -1) (hd : ∀ i, d i = 1 ∨ d i = -1)
    (hab : ∑ i, a i*b i = 0) (hac : ∑ i, a i*c i = 0)
    (had : ∑ i, a i*d i = 0) (hbc : ∑ i, b i*c i = 0)
    (hbd : ∑ i, b i*d i = 0) (hcd : ∑ i, c i*d i = 0) :
    (∑ i, a i*b i*c i*d i) ≡ (Fintype.card ι : ℤ) [ZMOD 8] := by
  have hsum : (8 : ℤ) ∣ ∑ i, (1 + a i*b i) * (1 + a i*c i) * (1 - a i*d i) :=
    Finset.dvd_sum fun i _ => row_divisibility _ _ _ _ (ha i) (hb i) (hc i) (hd i)
  have expand (i : ι) : (1 + a i*b i) * (1 + a i*c i) * (1 - a i*d i) =
      1 + a i*b i + a i*c i - a i*d i + b i*c i - b i*d i - c i*d i - a i*b i*c i*d i := by
    rcases ha i with h | h <;> rw [h] <;> ring
  apply Int.modEq_iff_dvd.mpr
  simpa [expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hab, hac, had, hbc, hbd, hcd] using hsum

/-- The absolute four-column correlation is congruent to the number of rows modulo eight. -/
theorem absolute_correlation_mod_eight {ι κ : Type*} [Fintype ι] (H : Matrix ι κ ℤ)
    (signs : ∀ i j, H i j = 1 ∨ H i j = -1)
    (orthogonal : ∀ j k, j ≠ k → ∑ i, H i j * H i k = 0)
    (cols : Fin 4 → κ) (distinct : Function.Injective cols) :
    |∑ i, H i (cols 0) * H i (cols 1) * H i (cols 2) * H i (cols 3)| ≡
      (Fintype.card ι : ℤ) [ZMOD 8] := by
  let a := fun i => H i (cols 0)
  let b := fun i => H i (cols 1)
  let c := fun i => H i (cols 2)
  let d := fun i => H i (cols 3)
  have h (j k : Fin 4) (ne : j ≠ k) := orthogonal (cols j) (cols k) (distinct.ne ne)
  have hab := h 0 1 (by decide)
  have hac := h 0 2 (by decide)
  have had := h 0 3 (by decide)
  have hbc := h 1 2 (by decide)
  have hbd := h 1 3 (by decide)
  have hcd := h 2 3 (by decide)
  change |∑ i, a i*b i*c i*d i| ≡ (Fintype.card ι : ℤ) [ZMOD 8]
  by_cases positive : 0 ≤ ∑ i, a i*b i*c i*d i
  · rw [abs_of_nonneg positive]
    exact signed_column_correlation_mod_eight a b c d (fun i => signs i _) (fun i => signs i _)
      (fun i => signs i _) (fun i => signs i _) hab hac had hbc hbd hcd
  · rw [abs_of_neg (lt_of_not_ge positive)]
    have negsign (i : ι) : -d i = 1 ∨ -d i = -1 := by
      rcases signs i (cols 3) with hp | hm
      · exact Or.inr (by simp [d, hp])
      · exact Or.inl (by simp [d, hm])
    have negative := signed_column_correlation_mod_eight a b c (fun i => -d i) (fun i => signs i _)
      (fun i => signs i _) (fun i => signs i _) negsign hab hac
      (by simpa [a, d, Finset.sum_neg_distrib] using congrArg Neg.neg had) hbc
      (by simpa [b, d, Finset.sum_neg_distrib] using congrArg Neg.neg hbd)
      (by simpa [c, d, Finset.sum_neg_distrib] using congrArg Neg.neg hcd)
    simpa [Finset.sum_neg_distrib] using negative

#print axioms signed_column_correlation_mod_eight
#print axioms absolute_correlation_mod_eight

end PaleyQuartet

namespace PaleyProjectiveQuartet

/-- The contribution of each of the four rows that coincides with a selected column.
The entry at the row's own column is the Paley diagonal entry `1`. -/
def diagonalTerms (h : Fin 4 → Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![h 0 1 * h 0 2 * h 0 3, h 1 0 * h 1 2 * h 1 3,
    h 2 0 * h 2 1 * h 2 3, h 3 0 * h 3 1 * h 3 2]

private theorem cube_of_sq_one {s : ℤ} (hs : s ^ 2 = 1) : s ^ 3 = s := by
  calc s ^ 3 = s ^ 2 * s := by ring
       _ = s := by rw [hs, one_mul]

/-- On the exceptional rows, all four products acquire one extra factor `s`. -/
theorem diagonal_terms_scale (h : Fin 4 → Fin 4 → ℤ) (s : ℤ) (r : Fin 4 → ℤ)
    (hs : s ^ 2 = 1) (hr : ∀ i, r i ^ 2 = 1) (i : Fin 4) :
    diagonalTerms (fun u v => s * r u * r v * h u v) i =
      s * (∏ j, r j) * diagonalTerms h i := by
  have hs3 := cube_of_sq_one hs
  have hr3 (j : Fin 4) := cube_of_sq_one (hr j)
  fin_cases i <;> simp [diagonalTerms, Fin.prod_univ_four] <;> ring_nf <;>
    simp only [hs3, hr3]

/-- The row sign and determinant sign each occur four times away from the diagonal. -/
theorem exterior_product_scales (h r : Fin 4 → ℤ) (s x : ℤ)
    (hs : s ^ 2 = 1) (hx : x ^ 2 = 1) :
    (∏ j, s * x * r j * h j) = (∏ j, r j) * ∏ j, h j := by
  have hs4 : s ^ 4 = 1 := by calc s^4 = (s^2)^2 := by ring
                                  _ = 1 := by rw [hs]; norm_num
  have hx4 : x ^ 4 = 1 := by calc x^4 = (x^2)^2 := by ring
                                  _ = 1 := by rw [hx]; norm_num
  simp only [Fin.prod_univ_four]
  ring_nf
  simp only [hs4, hx4, mul_one, one_mul]

/-- The product of the four repaired diagonal row contributions of a skew sign kernel. -/
theorem diagonal_product_one (h : Fin 4 → Fin 4 → ℤ)
    (skew : ∀ i j, i ≠ j → h i j = -h j i)
    (squares : ∀ i j, i ≠ j → h i j ^ 2 = 1) :
    (∏ i, diagonalTerms h i) = 1 := by
  simp [Fin.prod_univ_four, diagonalTerms]
  rw [skew 1 0 (by decide), skew 2 0 (by decide), skew 2 1 (by decide),
    skew 3 0 (by decide), skew 3 1 (by decide), skew 3 2 (by decide)]
  ring_nf
  simp [squares]

theorem diagonal_sum_values (h : Fin 4 → Fin 4 → ℤ)
    (skew : ∀ i j, i ≠ j → h i j = -h j i)
    (squares : ∀ i j, i ≠ j → h i j ^ 2 = 1) :
    (∑ i, diagonalTerms h i) = -4 ∨ (∑ i, diagonalTerms h i) = 0 ∨
      (∑ i, diagonalTerms h i) = 4 := by
  have hs (i : Fin 4) : diagonalTerms h i = 1 ∨ diagonalTerms h i = -1 := by
    apply sq_eq_one_iff.mp
    fin_cases i <;> simp [diagonalTerms, mul_pow, squares]
  have hp := diagonal_product_one h skew squares
  rw [Fin.prod_univ_four] at hp
  simp only [Fin.sum_univ_four]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
    rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3] at hp <;> norm_num [h0, h1, h2, h3]

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def bracket (x y : F × F) : F := x.1*y.2 - x.2*y.1

def representative (A : Matrix (Fin 2) (Fin 2) F) (r : F) (x : F × F) : F × F :=
  (r*(A 0 0*x.1+A 0 1*x.2), r*(A 1 0*x.1+A 1 1*x.2))

private theorem character_transforms (A : Matrix (Fin 2) (Fin 2) F) (r u : F) (x y : F × F) :
    quadraticChar F (bracket (representative A r x) (representative A u y)) =
      quadraticChar F A.det * quadraticChar F r * quadraticChar F u * quadraticChar F (bracket x y) := by
  have hd : bracket (representative A r x) (representative A u y) = A.det*r*u*bracket x y := by
    simp only [bracket, representative, Matrix.det_fin_two]
    ring
  rw [hd]
  simp only [map_mul]

/-- A real quadratic-character kernel on homogeneous point representatives has
diagonal multiplier equal to the determinant character times the product of the four
representative characters. -/
theorem quadratic_diagonal_transform (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0)
    (v : Fin 4 → F × F) (r : Fin 4 → F) (hr : ∀ i, r i ≠ 0) (i : Fin 4) :
    diagonalTerms (fun u w => quadraticChar F (bracket (representative A (r u) (v u))
      (representative A (r w) (v w)))) i =
      quadraticChar F A.det * (∏ j, quadraticChar F (r j)) *
        diagonalTerms (fun u w => quadraticChar F (bracket (v u) (v w))) i := by
  simp_rw [character_transforms]
  exact diagonal_terms_scale _ _ _ (quadraticChar_sq_one hA) (fun j => quadraticChar_sq_one (hr j)) i

theorem quadratic_exterior_transform (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0)
    (x : F × F) (u : F) (hu : u ≠ 0) (v : Fin 4 → F × F) (r : Fin 4 → F) :
    (∏ j, quadraticChar F (bracket (representative A u x) (representative A (r j) (v j)))) =
      (∏ j, quadraticChar F (r j)) * ∏ j, quadraticChar F (bracket x (v j)) := by
  simp_rw [character_transforms]
  exact exterior_product_scales _ _ _ _ (quadraticChar_sq_one hA) (quadraticChar_sq_one hu)

private theorem character_neg_one (hq : Fintype.card F % 4 = 3) :
    quadraticChar F (-1) = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  exact fun hn => (FiniteField.isSquare_neg_one_iff.mp hn) hq

/-- The sign-kernel calculation applies to any four projective points represented
by vectors with nonzero pairwise determinants. -/
theorem paley_diagonal_values (hq : Fintype.card F % 4 = 3) (v : Fin 4 → F × F)
    (distinct : ∀ i j, i ≠ j → bracket (v i) (v j) ≠ 0) :
    let h := fun u w => quadraticChar F (bracket (v u) (v w))
    (∑ i, diagonalTerms h i) = -4 ∨ (∑ i, diagonalTerms h i) = 0 ∨
      (∑ i, diagonalTerms h i) = 4 := by
  apply diagonal_sum_values
  · intro i j _
    have neg : bracket (v i) (v j) = (-1) * bracket (v j) (v i) := by unfold bracket; ring
    rw [neg, map_mul, character_neg_one hq, neg_one_mul]
  · intro i j ne
    exact quadraticChar_sq_one (distinct i j ne)

/-- One specific projectivity negates the sum of the four diagonal terms and
preserves the exterior product at every row, in the resulting representatives. -/
theorem exists_diagonal_reversal (hq : Fintype.card F % 4 = 3) (v : Fin 4 → F × F) :
    ∃ A : Matrix (Fin 2) (Fin 2) F, A.det ≠ 0 ∧
      (∑ i, diagonalTerms (fun j k => quadraticChar F
        (bracket (representative A 1 (v j)) (representative A 1 (v k)))) i) =
        -(∑ i, diagonalTerms (fun j k => quadraticChar F (bracket (v j) (v k))) i) ∧
      ∀ x : F × F, (∏ j, quadraticChar F
        (bracket (representative A 1 x) (representative A 1 (v j)))) =
        ∏ j, quadraticChar F (bracket x (v j)) := by
  let A : Matrix (Fin 2) (Fin 2) F := !![-1, 0; 0, 1]
  have hdet : A.det = -1 := by simp [A, Matrix.det_fin_two_of]
  have hA : A.det ≠ 0 := by rw [hdet]; exact neg_ne_zero.mpr one_ne_zero
  refine ⟨A, hA, ?_, ?_⟩
  · have each := quadratic_diagonal_transform A hA v (fun _ => 1) (fun _ => one_ne_zero)
    simp only [hdet, character_neg_one hq, map_one, Finset.prod_const_one, mul_one, neg_one_mul] at each
    simp_rw [each, Finset.sum_neg_distrib]
  · intro x
    simpa using quadratic_exterior_transform A hA x 1 one_ne_zero v (fun _ => 1)

end Field

#print axioms diagonal_product_one
#print axioms diagonal_sum_values
#print axioms quadratic_diagonal_transform
#print axioms quadratic_exterior_transform
#print axioms paley_diagonal_values
#print axioms exists_diagonal_reversal

end PaleyProjectiveQuartet

namespace PaleyProjectiveQuartet

variable {F : Type*} [Field F] [DecidableEq F]

/-- Standard representatives of the projective line, with `none` as infinity. -/
def ray : Option F → F × F
  | none => (1, 0)
  | some x => (x, 1)

def pointOf (v : F × F) : Option F :=
  if v.2 = 0 then none else some (v.1/v.2)

def scaleToRay (v : F × F) : F := if v.2 = 0 then v.1⁻¹ else v.2⁻¹

def act (A : Matrix (Fin 2) (Fin 2) F) (x : Option F) : Option F :=
  pointOf (representative A 1 (ray x))

omit [DecidableEq F] in
private theorem bracket_iff_equal (x y : Option F) : bracket (ray x) (ray y) = 0 ↔ x=y := by
  cases x <;> cases y <;> simp [ray, bracket, sub_eq_zero]

omit [DecidableEq F] in
private theorem raw_ne_zero (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (x : Option F) :
    representative A 1 (ray x) ≠ (0,0) := by
  intro hh
  have h₁ := congrArg Prod.fst hh
  have h₂ := congrArg Prod.snd hh
  apply hA
  cases x with
  | none => simp [representative, ray] at h₁ h₂; simp [Matrix.det_fin_two, h₁, h₂]
  | some x =>
    simp [representative, ray] at h₁ h₂
    rw [Matrix.det_fin_two]
    linear_combination A 0 0*h₂ - A 1 0*h₁

private theorem scale_ne_zero {v : F × F} (hv : v ≠ (0,0)) : scaleToRay v ≠ 0 := by
  by_cases h : v.2 = 0
  · have h₁ : v.1 ≠ 0 := fun h₁ => hv (Prod.ext h₁ h)
    simp [scaleToRay, h, h₁]
  · simp [scaleToRay, h]

private theorem normalized_ray (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (x : Option F) :
    ray (act A x) = representative A (scaleToRay (representative A 1 (ray x))) (ray x) := by
  let w := representative A 1 (ray x)
  have hw : w ≠ (0,0) := raw_ne_zero A hA x
  have hs (s : F) : representative A s (ray x) = (s*w.1,s*w.2) := by
    simp [w, representative]
  rw [hs]
  change ray (pointOf w) = (scaleToRay w*w.1,scaleToRay w*w.2)
  by_cases h : w.2 = 0
  · have h₁ : w.1 ≠ 0 := fun h₁ => hw (Prod.ext h₁ h)
    simp [pointOf, ray, scaleToRay, h, h₁]
  · simp [pointOf, ray, scaleToRay, h, div_eq_inv_mul]

omit [DecidableEq F] in
private theorem bracket_transformation (A : Matrix (Fin 2) (Fin 2) F) (a b : F) (x y : F × F) :
    bracket (representative A a x) (representative A b y) = A.det*a*b*bracket x y := by
  simp [bracket, representative, Matrix.det_fin_two]; ring

theorem projective_action_injective (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) :
    Function.Injective (act A) := by
  intro x y he
  have zero := (bracket_iff_equal (act A x) (act A y)).mpr he
  rw [normalized_ray A hA x, normalized_ray A hA y, bracket_transformation] at zero
  apply (bracket_iff_equal x y).mp
  exact (mul_eq_zero.mp zero).resolve_left
    (mul_ne_zero (mul_ne_zero hA (scale_ne_zero (raw_ne_zero A hA x))) (scale_ne_zero (raw_ne_zero A hA y)))

def normalizationMatrix (u v w : F × F) : Matrix (Fin 2) (Fin 2) F :=
  !![bracket u w*v.2, -(bracket u w)*v.1; -(bracket w v)*u.2, bracket w v*u.1]

omit [DecidableEq F] in
private theorem normalize_det (u v w : F × F) :
    (normalizationMatrix u v w).det = bracket u w*bracket w v*bracket u v := by
  simp [normalizationMatrix, Matrix.det_fin_two_of, bracket]; ring

omit [DecidableEq F] in
private theorem normalize_vector (u v w x : F × F) :
    representative (normalizationMatrix u v w) 1 x = (bracket u w*bracket x v, bracket w v*bracket u x) := by
  ext <;> simp [normalizationMatrix, representative, bracket] <;> ring

theorem normalize_four_columns (c : Fin 4 → Option F) (hc : Function.Injective c) :
    ∃ (A : Matrix (Fin 2) (Fin 2) F) (t : F), A.det ≠ 0 ∧ t ≠ 0 ∧ t ≠ 1 ∧
      act A (c 0) = none ∧ act A (c 1) = some 0 ∧ act A (c 2) = some 1 ∧ act A (c 3) = some t := by
  let A := normalizationMatrix (ray (c 0)) (ray (c 1)) (ray (c 2))
  have pair (i j : Fin 4) (hne : i ≠ j) : bracket (ray (c i)) (ray (c j)) ≠ 0 :=
    fun hz => hne (hc ((bracket_iff_equal _ _).mp hz))
  have self (x : F × F) : bracket x x = 0 := by unfold bracket; ring
  have hA : A.det ≠ 0 := by
    rw [show A = _ from rfl, normalize_det]
    exact mul_ne_zero (mul_ne_zero (pair 0 2 (by decide)) (pair 2 1 (by decide))) (pair 0 1 (by decide))
  have h₀ : act A (c 0) = none := by simp [A, act, normalize_vector, pointOf, self]
  have h₁ : act A (c 1) = some 0 := by
    simp [A, act, normalize_vector, pointOf, self, pair 2 1 (by decide), pair 0 1 (by decide)]
  have h₂ : act A (c 2) = some 1 := by
    simp [A, act, normalize_vector, pointOf, pair 0 2 (by decide), pair 2 1 (by decide), mul_comm]
  have hi := projective_action_injective A hA
  cases ht : act A (c 3) with
  | none => exact False.elim ((by decide : (3 : Fin 4) ≠ 0) (hc (hi (ht.trans h₀.symm))))
  | some t =>
    have ne₀ : t ≠ 0 := by rintro rfl; exact (by decide : (3 : Fin 4) ≠ 1) (hc (hi (ht.trans h₁.symm)))
    have ne₁ : t ≠ 1 := by rintro rfl; exact (by decide : (3 : Fin 4) ≠ 2) (hc (hi (ht.trans h₂.symm)))
    exact ⟨A,t,hA,ne₀,ne₁,h₀,h₁,h₂,ht⟩

section CharacterSums

variable [Fintype F]

def kernel (x y : Option F) : ℤ := quadraticChar F (bracket (ray x) (ray y))

def signEntry (x y : Option F) : ℤ := if x=y then 1 else kernel x y

def exterior (c : Fin 4 → Option F) : ℤ := ∑ x, ∏ j, kernel x (c j)

def matrixCorrelation (c : Fin 4 → Option F) : ℤ :=
  ∑ x, ∏ j, if x = c j then 1 else kernel x (c j)

def diagonalCorrection (c : Fin 4 → Option F) : ℤ :=
  ∑ i, diagonalTerms (fun j k => kernel (c j) (c k)) i

def rowScale (A : Matrix (Fin 2) (Fin 2) F) (x : Option F) : F :=
  scaleToRay (representative A 1 (ray x))

def commonSign (A : Matrix (Fin 2) (Fin 2) F) (c : Fin 4 → Option F) : ℤ :=
  ∏ j, quadraticChar F (rowScale A (c j))

theorem commonSign_squared (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (c : Fin 4 → Option F) :
    commonSign A c ^ 2 = 1 := by
  have hs (j : Fin 4) : quadraticChar F (rowScale A (c j)) ^ 2 = 1 :=
    quadraticChar_sq_one (scale_ne_zero (raw_ne_zero A hA (c j)))
  simp only [commonSign, Fin.prod_univ_four, mul_pow, hs, mul_one]

theorem exterior_covariance (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (c : Fin 4 → Option F) :
    exterior (act A ∘ c) = commonSign A c * exterior c := by
  have hi := (projective_action_injective A hA).bijective_of_finite
  unfold exterior
  rw [← hi.sum_comp (fun x => ∏ j, kernel x ((act A ∘ c) j)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [kernel, Function.comp_apply]
  simp_rw [normalized_ray A hA]
  exact quadratic_exterior_transform A hA (ray x) _ (scale_ne_zero (raw_ne_zero A hA x)) (ray ∘ c) _

theorem diagonal_covariance (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (c : Fin 4 → Option F) :
    diagonalCorrection (act A ∘ c) = quadraticChar F A.det * commonSign A c * diagonalCorrection c := by
  unfold diagonalCorrection
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [kernel, Function.comp_apply]
  simp_rw [normalized_ray A hA]
  exact quadratic_diagonal_transform A hA (ray ∘ c) (rowScale A ∘ c)
    (fun j => scale_ne_zero (raw_ne_zero A hA (c j))) i

theorem matrix_decomposition (c : Fin 4 → Option F) (hc : Function.Injective c) :
    matrixCorrelation c = exterior c + diagonalCorrection c := by
  let d := diagonalTerms (fun j k => kernel (c j) (c k))
  have row (x : Option F) : (∏ j, if x = c j then 1 else kernel x (c j)) =
      (∏ j, kernel x (c j)) + ∑ i, if x = c i then d i else 0 := by
    by_cases hx : ∃ i, x = c i
    · obtain ⟨i, rfl⟩ := hx
      have zero : (∏ j, kernel (c i) (c j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [kernel, (bracket_iff_equal _ _).mpr rfl])
      rw [zero, zero_add]
      simp only [hc.eq_iff]
      fin_cases i <;> simp [d, diagonalTerms, Fin.prod_univ_four]
    · have hne (j : Fin 4) : x ≠ c j := fun he => hx ⟨j,he⟩
      simp [hne]
  unfold matrixCorrelation exterior
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun (x : Option F) (i : Fin 4) => if x = c i then d i else 0)]
  simp [diagonalCorrection, d]

def standardColumns (t : F) : Fin 4 → Option F := ![none,some 0,some 1,some t]

theorem standard_exterior (hq : Fintype.card F % 4 = 3) (t : F) :
    exterior (standardColumns t) = -(∑ x : F, quadraticChar F (x*(x-1)*(x-t))) := by
  have hn : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr fun h => (FiniteField.isSquare_neg_one_iff.mp h) hq
  have hn' : quadraticCharFun F (-1) = -1 := hn
  rw [exterior, Fintype.sum_option]
  simp [kernel, standardColumns, Fin.prod_univ_four, ray, bracket, map_mul, hn', Finset.sum_neg_distrib]

/-- The absolute correlation in the actual matrix after a change of projective coordinates. -/
theorem absolute_projective_correlation (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0)
    (c : Fin 4 → Option F) (hc : Function.Injective c) :
    |matrixCorrelation (act A ∘ c)| = |exterior c + quadraticChar F A.det * diagonalCorrection c| := by
  rw [matrix_decomposition _ ((projective_action_injective A hA).comp hc), exterior_covariance A hA,
    diagonal_covariance A hA]
  have unit : |commonSign A c| = 1 := by
    rcases sq_eq_one_iff.mp (commonSign_squared A hA c) with h | h <;> rw [h] <;> norm_num
  rw [show commonSign A c * exterior c + quadraticChar F A.det * commonSign A c * diagonalCorrection c =
      commonSign A c * (exterior c + quadraticChar F A.det * diagonalCorrection c) by ring,
    abs_mul, unit, one_mul]

/-- Every quartet of distinct columns of the field-defined Paley matrix decomposes
into a signed Legendre cubic character sum and a diagonal correction of size 0 or 4. -/
theorem actual_matrix_legendre_decomposition (hq : Fintype.card F % 4 = 3)
    (c : Fin 4 → Option F) (hc : Function.Injective c) :
    ∃ (t : F) (e d : ℤ), t ≠ 0 ∧ t ≠ 1 ∧ (e = 1 ∨ e = -1) ∧
      (d = -4 ∨ d = 0 ∨ d = 4) ∧
      matrixCorrelation c = e*(∑ x : F, quadraticChar F (x*(x-1)*(x-t))) + d := by
  obtain ⟨A,t,hA,ht₀,ht₁,h₀,h₁,h₂,h₃⟩ := normalize_four_columns c hc
  have columns : act A ∘ c = standardColumns t := by
    funext i
    fin_cases i <;> simp [Function.comp_apply, standardColumns, h₀, h₁, h₂, h₃]
  have hsum := exterior_covariance A hA c
  rw [columns, standard_exterior hq] at hsum
  have squares := commonSign_squared A hA c
  refine ⟨t,-commonSign A c,diagonalCorrection c,ht₀,ht₁,?_,?_,?_⟩
  · apply sq_eq_one_iff.mp
    simpa using squares
  · apply paley_diagonal_values hq (ray ∘ c)
    intro i j hne hz
    exact hne (hc ((bracket_iff_equal _ _).mp hz))
  · rw [matrix_decomposition c hc]
    congr 1
    calc exterior c = (commonSign A c)^2 * exterior c := by rw [squares, one_mul]
         _ = commonSign A c * (commonSign A c * exterior c) := by ring
         _ = _ := by rw [← hsum]; ring

private theorem kernel_transform (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (x y : Option F) :
    kernel (act A x) (act A y) = quadraticChar F A.det * quadraticChar F (rowScale A x) *
      quadraticChar F (rowScale A y) * kernel x y := by
  simp only [kernel, normalized_ray A hA, bracket_transformation, map_mul, rowScale]

private theorem pair_covariance (A : Matrix (Fin 2) (Fin 2) F) (hA : A.det ≠ 0) (a b : Option F) :
    (∑ x, kernel x (act A a) * kernel x (act A b)) =
      quadraticChar F (rowScale A a) * quadraticChar F (rowScale A b) * ∑ x, kernel x a * kernel x b := by
  have hi := (projective_action_injective A hA).bijective_of_finite
  rw [← hi.sum_comp (fun x => kernel x (act A a) * kernel x (act A b)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [kernel_transform A hA x a, kernel_transform A hA x b]
  let s := quadraticChar F A.det
  let r := quadraticChar F (rowScale A x)
  have hs : s^2=1 := quadraticChar_sq_one hA
  have hr : r^2=1 := quadraticChar_sq_one (scale_ne_zero (raw_ne_zero A hA x))
  change (s*r*_ * _) * (s*r*_ * _) = _
  calc _ = s^2*r^2*(quadraticChar F (rowScale A a) * quadraticChar F (rowScale A b)) *
               (kernel x a * kernel x b) := by ring
       _ = _ := by rw [hs, hr]; ring

private theorem kernel_orthogonal (hchar : ringChar F ≠ 2) (a b : Option F) (hab : a ≠ b) :
    (∑ x, kernel x a * kernel x b) = 0 := by
  let u := ray a
  let v := ray b
  let A : Matrix (Fin 2) (Fin 2) F := !![v.2, -v.1; -u.2, u.1]
  have hbr : bracket u v ≠ 0 := fun hz => hab ((bracket_iff_equal a b).mp hz)
  have hA : A.det ≠ 0 := by
    convert hbr using 1
    simp [A, bracket, Matrix.det_fin_two_of]; ring
  have ev (x : F × F) : representative A 1 x = (bracket x v, bracket u x) := by
    ext <;> simp [representative, A, bracket] <;> ring
  have self (z : F × F) : bracket z z = 0 := by unfold bracket; ring
  have ha : act A a = none := by change pointOf (representative A 1 u) = none; simp [ev, pointOf, self]
  have hb : act A b = some 0 := by change pointOf (representative A 1 v) = some 0; simp [ev, pointOf, self, hbr]
  have hzero : (∑ x : Option F, kernel x none * kernel x (some 0)) = 0 := by
    rw [Fintype.sum_option]
    have sumchar : (∑ x : F, quadraticCharFun F x) = 0 := quadraticChar_sum_zero hchar
    simp [kernel, ray, bracket, ← Finset.mul_sum, sumchar]
  have htrans := pair_covariance A hA a b
  rw [ha, hb, hzero] at htrans
  apply (mul_eq_zero.mp htrans.symm).resolve_left
  apply mul_ne_zero <;> apply mt quadraticChar_eq_zero_iff.mp <;> exact scale_ne_zero (raw_ne_zero A hA _)

theorem paley_orthogonal_columns (hq : Fintype.card F % 4 = 3) (hchar : ringChar F ≠ 2)
    (a b : Option F) (hab : a ≠ b) : (∑ x, signEntry x a * signEntry x b) = 0 := by
  have same (x : Option F) : kernel x x = 0 := by simp [kernel, (bracket_iff_equal x x).mpr rfl]
  have hn : quadraticChar F (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr fun h => (FiniteField.isSquare_neg_one_iff.mp h) hq
  have skew : kernel b a = -kernel a b := by
    have h : bracket (ray b) (ray a) = (-1)*bracket (ray a) (ray b) := by unfold bracket; ring
    change quadraticChar F (bracket (ray b) (ray a)) = -quadraticChar F (bracket (ray a) (ray b))
    rw [h, map_mul, hn, neg_one_mul]
  have row (x : Option F) : signEntry x a * signEntry x b = kernel x a * kernel x b +
      (if x=a then kernel a b else 0) + (if x=b then kernel b a else 0) := by
    by_cases h : x = a
    · subst x; simp [signEntry, same, hab]
    by_cases hh : x = b
    · subst x; simp [signEntry, same, hab.symm]
    simp [signEntry, h, hh]
  simp_rw [row, Finset.sum_add_distrib]
  simp [kernel_orthogonal hchar a b hab, skew]

theorem actual_quartet_mod_eight (hq : Fintype.card F % 4 = 3) (hchar : ringChar F ≠ 2)
    (c : Fin 4 → Option F) (hc : Function.Injective c) :
    |matrixCorrelation c| ≡ (Fintype.card (Option F) : ℤ) [ZMOD 8] := by
  have signs (x y : Option F) : signEntry x y = 1 ∨ signEntry x y = -1 := by
    by_cases h : x=y
    · simp [signEntry, h]
    · simp only [signEntry, h, ↓reduceIte]
      exact quadraticChar_dichotomy fun hz => h ((bracket_iff_equal x y).mp hz)
  simpa only [matrixCorrelation, Fin.prod_univ_four, signEntry] using
    PaleyQuartet.absolute_correlation_mod_eight (fun x y => signEntry x y) signs
      (paley_orthogonal_columns hq hchar) c hc

private theorem unit_sum (t : F) : (∑ x : F, quadraticChar F (x*(x-1)*(x-t))) =
    ∑ x : Fˣ, quadraticChar F ((x:F)*((x:F)-1)*((x:F)-t)) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ 0]
  simp only [zero_mul, quadraticChar_zero, zero_add]
  exact (unitsEquivNeZero.sum_comp (fun x : {x : F // x ≠ 0} => quadraticChar F (x.val*(x.val-1)*(x.val-t)))).symm

/-- Only the classical Hasse interval for the Legendre family is assumed. All
matrix, projective, congruence and characteristic-three steps use the concrete field. -/
theorem actual_quartet_bound_of_hasse [CharP F 3] (card : Fintype.card F = 177147)
    (hasse : ∀ t : F, t ≠ 0 → t ≠ 1 → |∑ x : F, quadraticChar F (x*(x-1)*(x-t))| ≤ 841)
    (c : Fin 4 → Option F) (hc : Function.Injective c) : |matrixCorrelation c| ≤ 836 := by
  have hq : Fintype.card F % 4 = 3 := by rw [card]
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  obtain ⟨t,e,d,h₀,h₁,he,hd,h⟩ := actual_matrix_legendre_decomposition hq c hc
  let S := ∑ x : F, quadraticChar F (x*(x-1)*(x-t))
  have hbound : |S| ≤ 841 := hasse t h₀ h₁
  have obstruct : 3 ∣ S → S=0 := by
    dsimp only [S]
    rw [unit_sum]
    exact PaleyType.legendre_trace_obstruction card t
  have hm := actual_quartet_mod_eight hq hchar c hc
  change |matrixCorrelation c| % 8 = (Fintype.card (Option F) : ℤ) % 8 at hm
  rw [Fintype.card_option, card] at hm
  norm_num at hm
  change matrixCorrelation c = e*S+d at h
  have hb := abs_le.mp hbound
  clear_value S
  have upper : |matrixCorrelation c| ≤ 845 := by
    apply abs_le.mpr
    rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h <;> omega
  by_contra! above
  have value : |matrixCorrelation c| = 844 := by omega
  have signs : matrixCorrelation c = 844 ∨ matrixCorrelation c = -844 := by
    by_cases pos : 0 ≤ matrixCorrelation c
    · rw [abs_of_nonneg pos] at value; exact Or.inl value
    · rw [abs_of_neg (lt_of_not_ge pos)] at value; exact Or.inr (by omega)
  have ex : S = 840 ∨ S = -840 := by
    rcases he with rfl | rfl <;> simp only [one_mul, neg_one_mul] at h <;> omega
  rcases ex with hS | hS <;> have hzero := obstruct (by rw [hS]; decide) <;> omega

end CharacterSums

#print axioms projective_action_injective
#print axioms normalize_four_columns
#print axioms exterior_covariance
#print axioms diagonal_covariance
#print axioms matrix_decomposition
#print axioms standard_exterior
#print axioms absolute_projective_correlation
#print axioms actual_matrix_legendre_decomposition
#print axioms paley_orthogonal_columns
#print axioms actual_quartet_mod_eight
#print axioms actual_quartet_bound_of_hasse

end PaleyProjectiveQuartet

namespace PaleyLegendre

variable {F : Type*} [Field F]

/-- The Legendre cubic in Weierstrass form. -/
def curve (t : F) : WeierstrassCurve F := ⟨0, -(1+t), 0, t, 0⟩

instance (t : F) : (curve t).IsCharNeTwoNF := ⟨rfl, rfl⟩

theorem discriminant (t : F) : (curve t).Δ = 2^4*t^2*(1-t)^2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, curve]
  ring

theorem elliptic (hF : ringChar F ≠ 2) {t : F} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (curve t).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, discriminant]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Ring.two_ne_zero hF)) (pow_ne_zero _ h₀))
    (pow_ne_zero _ (sub_ne_zero.mpr h₁.symm))

theorem equation (t x y : F) : (curve t).toAffine.Equation x y ↔ y^2 = x*(x-1)*(x-t) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y^2 + 0*x*y + 0*y = x^3 + -(1+t)*x^2 + t*x + 0 ↔ _
  simp only [zero_mul, add_zero]
  ring_nf

variable [Fintype F] [DecidableEq F]

/-- Counting the two possible ordinates over each abscissa identifies the actual
Mathlib point count with the Legendre character sum, including the point at infinity. -/
theorem point_count (hF : ringChar F ≠ 2) {t : F} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (Nat.card (curve t).toAffine.Point : ℤ) = Fintype.card F + 1 +
    ∑ x : F, quadraticChar F (x*(x-1)*(x-t)) := by
  classical
  let _ : (curve t).IsElliptic := elliptic hF h₀ h₁
  let B (x : F) := ↥({y : F | y^2 = x*(x-1)*(x-t)} : Set F)
  let E : (curve t).toAffine.Point ≃ Option (Σ x : F, B x) :=
    (curve t).toAffine.pointEquiv.trans <|
      ((Equiv.subtypeEquivRight (fun xy : F × F => equation t xy.1 xy.2)).trans
        (Equiv.subtypeProdEquivSigmaSubtype (fun x y : F => y^2 = x*(x-1)*(x-t)))).optionCongr
  have fiber (x : F) : (Nat.card (B x) : ℤ) = quadraticChar F (x*(x-1)*(x-t)) + 1 := by
    simpa only [B, Set.toFinset_card, ← Nat.card_eq_fintype_card] using
      quadraticChar_card_sqrts hF (x*(x-1)*(x-t))
  rw [Nat.card_congr E, Finite.card_option, Nat.card_sigma, Nat.cast_add, Nat.cast_sum]
  simp only [fiber, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, Nat.cast_one]
  ring

/-- The Hasse bound in its integer point-count form suffices for the actual Paley matrix. -/
theorem matrix_bound_of_point_count_hasse [CharP F 3] (card : Fintype.card F = 177147)
    (hasse : ∀ (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharNeTwoNF],
      ((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ))^2 ≤ 4*(Nat.card F : ℤ))
    (c : Fin 4 → Option F) (hc : Function.Injective c) :
    |PaleyProjectiveQuartet.matrixCorrelation c| ≤ 836 := by
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  apply PaleyProjectiveQuartet.actual_quartet_bound_of_hasse card _ c hc
  intro t h₀ h₁
  let _ : (curve t).IsElliptic := elliptic hF h₀ h₁
  have h := hasse (curve t)
  rw [point_count hF h₀ h₁, Nat.card_eq_fintype_card, card] at h
  let S := ∑ x : F, quadraticChar F (x*(x-1)*(x-t))
  change ((177147 : ℤ)+1-(177147+1+S))^2 ≤ 4*177147 at h
  change |S| ≤ 841
  clear_value S
  apply abs_le.mpr
  constructor <;> by_contra! large <;> nlinarith [show 0 ≤ (S-842)*(S+842) by
    first | exact mul_nonneg (by omega) (by omega) | exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)]

#print axioms discriminant
#print axioms elliptic
#print axioms point_count
#print axioms matrix_bound_of_point_count_hasse

end PaleyLegendre

namespace PaleyRowPattern

open Finset

def IsSign (a : ℤ) : Prop := a = 1 ∨ a = -1

/-- A row and its negative give the same three products against their first entry. -/
def countRows {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℤ) (c : Fin 4 → κ)
    (p q r : ℤ) : ℕ :=
  (univ.filter (fun i => A i (c 0)*A i (c 1) = p ∧ A i (c 0)*A i (c 2) = q ∧
    A i (c 0)*A i (c 3) = r)).card

private theorem factor (a b p : ℤ) (ha : IsSign a) (hb : IsSign b) (hp : IsSign p) :
    (if a*b = p then (2:ℤ) else 0) = 1 + p*(a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hp with rfl | rfl <;> decide

private theorem expand (a b c d p q r : ℤ) (ha : IsSign a) :
    (1+p*(a*b))*(1+q*(a*c))*(1+r*(a*d)) =
      1 + p*(a*b) + q*(a*c) + r*(a*d) + (p*q)*(b*c) + (p*r)*(b*d) + (q*r)*(c*d) +
      (p*q*r)*(a*b*c*d) := by
  rcases ha with rfl | rfl <;> ring

/-- The exact multiplicity of each of the eight antipodal patterns of any four
distinct columns of a sign matrix with orthogonal columns. -/
theorem multiplicity {ι κ : Type*} [Fintype ι] (A : Matrix ι κ ℤ)
    (hs : ∀ i j, IsSign (A i j)) (ho : ∀ j k, j ≠ k → ∑ i, A i j*A i k = 0)
    (c : Fin 4 → κ) (hc : Function.Injective c) (p q r : ℤ) (hp : IsSign p)
    (hq : IsSign q) (hr : IsSign r) : 8*(countRows A c p q r : ℤ) = Fintype.card ι +
    (p*q*r)*(∑ i, A i (c 0)*A i (c 1)*A i (c 2)*A i (c 3)) := by
  let a := fun i => A i (c 0)
  let b := fun i => A i (c 1)
  let d := fun i => A i (c 2)
  let e := fun i => A i (c 3)
  have row (i : ι) : 8*(if a i*b i=p ∧ a i*d i=q ∧ a i*e i=r then (1:ℤ) else 0) =
      (1+p*(a i*b i))*(1+q*(a i*d i))*(1+r*(a i*e i)) := by
    rw [← factor _ _ _ (hs i _) (hs i _) hp, ← factor _ _ _ (hs i _) (hs i _) hq,
      ← factor _ _ _ (hs i _) (hs i _) hr]
    dsimp only [a,b,d,e]
    by_cases x : A i (c 0)*A i (c 1)=p <;> by_cases y : A i (c 0)*A i (c 2)=q <;>
      by_cases z : A i (c 0)*A i (c 3)=r <;> simp [x,y,z]
  have pair (u v : Fin 4) (hne : u ≠ v) := ho (c u) (c v) (hc.ne hne)
  have expansion (i : ι) := expand (a i) (b i) (d i) (e i) p q r (hs i _)
  unfold countRows
  rw [natCast_card_filter, mul_sum]
  change (∑ i, 8*(if a i*b i=p ∧ a i*d i=q ∧ a i*e i=r then (1:ℤ) else 0)) = _
  simp only [row, expansion, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [a,b,d,e, pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
    pair 1 2 (by decide), pair 1 3 (by decide), pair 2 3 (by decide)]

open PaleyProjectiveQuartet

/-- In the field of order 177147 every antipodal pattern of every quartet occurs
at least 22039 times, whereas Shi and Tang's conjectured minimum is 22038. -/
theorem counterexample_of_hasse {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]
    (card : Fintype.card F = 177147)
    (hasse : ∀ (W : WeierstrassCurve F) [W.IsElliptic] [W.IsCharNeTwoNF],
      ((Nat.card F : ℤ)+1-(Nat.card W.toAffine.Point : ℤ))^2 ≤ 4*(Nat.card F : ℤ))
    (c : Fin 4 → Option F) (hc : Function.Injective c) (p q r : ℤ)
    (hp : IsSign p) (hq : IsSign q) (hr : IsSign r) :
    22039 ≤ countRows (fun x y => signEntry x y) c p q r := by
  have hfield : Fintype.card F % 4 = 3 := by rw [card]
  have hchar : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have signs (x y : Option F) : IsSign (signEntry x y) := by
    by_cases h : x = y
    · exact Or.inl (by simp [signEntry,h])
    · change signEntry x y = 1 ∨ signEntry x y = -1
      simp only [signEntry,h,↓reduceIte]
      have br : bracket (ray x) (ray y) = 0 ↔ x = y := by
        cases x <;> cases y <;> simp [ray, bracket, sub_eq_zero]
      exact quadraticChar_dichotomy fun hz => h (br.mp hz)
  have m := multiplicity (fun x y => signEntry x y) signs (paley_orthogonal_columns hfield hchar)
    c hc p q r hp hq hr
  have b := abs_le.mp (PaleyLegendre.matrix_bound_of_point_count_hasse card hasse c hc)
  have hs : IsSign (p*q*r) := by
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> norm_num [IsSign]
  rw [Fintype.card_option, card] at m
  have corr : matrixCorrelation c = ∑ x, signEntry x (c 0)*signEntry x (c 1)*
      signEntry x (c 2)*signEntry x (c 3) := by simp only [matrixCorrelation, Fin.prod_univ_four, signEntry]
  rw [corr] at b
  rcases hs with h | h <;> rw [h] at m <;> simp only [one_mul, neg_one_mul] at m <;> omega

section ConcreteField

local notation "K" => GaloisField 3 11

noncomputable local instance : Fintype K := Fintype.ofFinite _
noncomputable local instance : DecidableEq K := Classical.decEq _

/-- For the concrete Galois field, the value in the second branch of Shi and Tang's
Lemma 3 cannot occur as a pattern multiplicity. The sole input is Hasse's bound. -/
theorem conjectured_value_impossible_of_hasse
    (hasse : ∀ (W : WeierstrassCurve K) [W.IsElliptic] [W.IsCharNeTwoNF],
      ((Nat.card K : ℤ)+1-(Nat.card W.toAffine.Point : ℤ))^2 ≤ 4*(Nat.card K : ℤ)) :
    ¬ ∃ (c : Fin 4 → Option K) (_ : Function.Injective c) (p q r : ℤ),
      IsSign p ∧ IsSign q ∧ IsSign r ∧ countRows (fun x y => signEntry x y) c p q r =
        (177147-3)/8 - Nat.sqrt 177147 / 4 := by
  have card : Fintype.card K = 177147 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 11 (by decide)]
    norm_num
  rintro ⟨c,hc,p,q,r,hp,hq,hr,equal⟩
  have bound := counterexample_of_hasse card hasse c hc p q r hp hq hr
  have target : (177147-3)/8 - Nat.sqrt 177147 / 4 = 22038 := by norm_num
  omega

end ConcreteField

#print axioms multiplicity
#print axioms counterexample_of_hasse
#print axioms conjectured_value_impossible_of_hasse

end PaleyRowPattern
