module

public import Mathlib
public import «garcia-skew-p-groups».Proof
import all «garcia-skew-p-groups».Proof

public section

/-! The trace of an odd-dimensional operator whose square is a nonzero
scalar square. The projector onto one eigenspace supplies the integer. -/

namespace GarciaExponent

open LinearMap

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- If the only possible eigenvalues are r and -r, the trace in odd
dimension is an odd integral multiple of r. -/
theorem odd_trace (M : Module.End K V) (r : K) (hr : r ≠ 0)
    (square : M*M = (r*r) • 1) (dim : Odd (Module.finrank K V)) :
    ∃ u : ℤ, Odd u ∧ LinearMap.trace K V M = (u : K) * r := by
  classical
  let S := r⁻¹ • M
  have hS : S*S = 1 := by
    simp [S, smul_smul, square, hr]
  let P := (2 : K)⁻¹ • (S+1)
  have dbl : (S+1)*(S+1) = (2 : K) • (S+1) := by
    rw [add_mul, mul_add, hS, mul_one, one_mul, two_smul]
    abel
  have hp : IsIdempotentElem P := by
    change P*P = P
    calc
      P*P = ((2 : K)⁻¹ * 2⁻¹) • ((S+1)*(S+1)) := by
        simp only [P, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = P := by rw [dbl, smul_smul, mul_assoc]; simp [P]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hp).trace
  change LinearMap.trace K V ((2 : K)⁻¹ • (r⁻¹ • M+1)) =
    ((Module.finrank K (LinearMap.range P) : ℕ) : K) at ht
  simp only [map_smul, map_add, LinearMap.trace_one, smul_eq_mul] at ht
  let d := Module.finrank K (LinearMap.range P)
  change _ = (d : K) at ht
  refine ⟨2*(d : ℤ) - Module.finrank K V, ?_, ?_⟩
  · obtain ⟨k,hk⟩ := dim
    refine ⟨(d : ℤ) - k - 1, ?_⟩
    omega
  · push_cast
    field_simp [hr] at ht
    linear_combination ht

#print axioms odd_trace

end GarciaExponent

/-! Coefficient comparison for a polynomial at a primitive prime-power root.
The relative exponent is written as k+1 so the prime-order case is included. -/

namespace GarciaExponentCoefficient

open Polynomial Finset
open scoped Polynomial

private theorem geom_mul_coeff {R : Type*} [CommSemiring R] (P : R[X])
    {b p r t : ℕ} (hr : r < b) (ht : t < p) (degree : P.natDegree < b) :
    ((∑ i ∈ range p, X^(b*i)) * P).coeff (r+b*t) = P.coeff r := by
  rw [sum_mul, finsetSum_coeff, sum_eq_single t]
  · exact coeff_X_pow_mul P (b*t) r
  · intro i _ hn
    rw [coeff_X_pow_mul']
    rcases lt_or_gt_of_ne hn with h | h
    · have hbi := Nat.mul_le_mul_left b (show i+1 ≤ t by omega)
      rw [Nat.mul_succ] at hbi
      rw [ite_eq_left (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · have hbt := Nat.mul_le_mul_left b (show t+1 ≤ i by omega)
      rw [Nat.mul_succ] at hbt
      rw [ite_eq_right (by omega)]
  · simp [ht]

/-- Below degree p^(k+1), a multiple of its cyclotomic polynomial has
constant coefficients on each residue class modulo p^k inside that range. -/
theorem periodic_coeff {R : Type*} [CommRing R] [IsDomain R] (p k : ℕ)
    (hp : p.Prime) (F : R[X]) (degree : F.natDegree < p^(k+1))
    (divides : cyclotomic (p^(k+1)) R ∣ F)
    {r t : ℕ} (hr : r < p^k) (ht : t < p) :
    F.coeff (r+p^k*t) = F.coeff r := by
  obtain ⟨P, rfl⟩ := divides
  by_cases zero : P = 0
  · simp [zero]
  have nd := natDegree_mul (cyclotomic_ne_zero (p^(k+1)) R) zero
  rw [nd, natDegree_cyclotomic, Nat.totient_prime_pow_succ hp, pow_succ] at degree
  have split : p^k*p = p^k*(p-1)+p^k := by
    calc
      _ = p^k*((p-1)+1) := congrArg (p^k * ·) (by have := hp.pos; omega)
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  have small : P.natDegree < p^k := by omega
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  simp only [← pow_mul]
  rw [geom_mul_coeff P hr ht small]
  symm
  simpa only [Nat.mul_zero, add_zero] using
    geom_mul_coeff P hr (show 0 < p from hp.pos) small

/-- A primitive-root evaluation determines the entire residue-zero column. -/
theorem extract_multiple_at_root {L : Type*} [Field L] [CharZero L]
    (p k : ℕ) (hp : p.Prime) (z : L) (primitive : IsPrimitiveRoot z (p^(k+1)))
    (P S : ℤ[X]) (scale : ℤ) (pdeg : P.natDegree < p^(k+1))
    (sdeg : S.natDegree < p^(k+1)) (pzero : P.coeff 0 = 0) (szero : S.coeff 0 = 0)
    (value : aeval z P = (scale : L) * aeval z S) {t : ℕ} (ht : t < p) :
    P.coeff (p^k*t) = scale * S.coeff (p^k*t) := by
  let F := P - C scale * S
  have deg : F.natDegree < p^(k+1) :=
    (natDegree_sub_le _ _).trans_lt (max_lt pdeg ((natDegree_C_mul_le _ _).trans_lt sdeg))
  have vanishes : aeval z F = 0 := by simp [F, value]
  have dvd := minpoly.isIntegrallyClosed_dvd
    (primitive.isIntegral (pow_pos hp.pos (k+1))) vanishes
  rw [← cyclotomic_eq_minpoly primitive (pow_pos hp.pos (k+1))] at dvd
  have equal := periodic_coeff p k hp F deg dvd
    (r := 0) (t := t) (pow_pos hp.pos k) ht
  simpa [F, pzero, szero, sub_eq_zero] using equal

/-- In the quadratic Gauss polynomial the first nonconstant coefficient is one. -/
theorem extract_at_root {L : Type*} [Field L] [CharZero L]
    (p k : ℕ) (hp : p.Prime) (z : L) (primitive : IsPrimitiveRoot z (p^(k+1)))
    (P S : ℤ[X]) (scale : ℤ) (pdeg : P.natDegree < p^(k+1))
    (sdeg : S.natDegree < p^(k+1)) (pzero : P.coeff 0 = 0) (szero : S.coeff 0 = 0)
    (sone : S.coeff (p^k) = 1)
    (value : aeval z P = (scale : L) * aeval z S) :
    P.coeff (p^k) = scale := by
  simpa [sone] using extract_multiple_at_root p k hp z primitive P S scale
    pdeg sdeg pzero szero value hp.one_lt

private noncomputable def spaced (n b : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range n, monomial (b*i) (f i)

private theorem spaced_coeff (n b : ℕ) (hb : 0 < b) (f : ℕ → ℤ) {t : ℕ}
    (ht : t < n) : (spaced n b f).coeff (b*t) = f t := by
  rw [spaced, finsetSum_coeff, sum_eq_single t]
  · exact coeff_monomial_same _ _
  · intro i _ h
    apply coeff_monomial_of_ne
    exact fun eq => h (Nat.eq_of_mul_eq_mul_left hb eq.symm)
  · simp [ht]

private theorem spaced_degree (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (f : ℕ → ℤ) :
    (spaced n b f).natDegree < b*n := by
  have positive := Nat.mul_pos hb hn
  apply lt_of_le_of_lt (b := b*n-1) _ (by omega)
  refine natDegree_sum_le_of_forall_le (range n) _ fun i hi => ?_
  have h := Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hb
  exact (natDegree_monomial_le (f i)).trans (by omega)

/-- Direct form for the integer trace sums. Set chi to the quadratic character
at p and scale to u*p^a. Every multiple of p^k is identified, including zero. -/
theorem trace_coefficients {L : Type*} [Field L] [CharZero L]
    (p k : ℕ) (hp : p.Prime) (z : L) (primitive : IsPrimitiveRoot z (p^(k+1)))
    (c chi : ℕ → ℤ) (scale : ℤ) (c0 : c 0 = 0) (chi0 : chi 0 = 0)
    (value : (∑ i ∈ range (p^(k+1)), (c i : L)*z^i) =
      (scale : L) * ∑ j ∈ range p, (chi j : L)*z^(p^k*j))
    {t : ℕ} (ht : t < p) : c (p^k*t) = scale * chi t := by
  let q := p^(k+1)
  let b := p^k
  have hb : 0 < b := pow_pos hp.pos _
  have hq : 0 < q := pow_pos hp.pos _
  have qb : q = b*p := pow_succ p k
  have ip : b*t < q := qb ▸ Nat.mul_lt_mul_of_pos_left ht hb
  have pt (i : ℕ) (hi : i < q) : (spaced q 1 c).coeff i = c i := by
    simpa only [one_mul] using spaced_coeff q 1 Nat.zero_lt_one c hi
  have st {j : ℕ} (hj : j < p) : (spaced p b chi).coeff (b*j) = chi j :=
    spaced_coeff p b hb chi hj
  have cst : (spaced p b chi).coeff 0 = 0 := by
    simpa only [Nat.mul_zero, chi0] using st hp.pos
  have val : aeval z (spaced q 1 c) = (scale : L) * aeval z (spaced p b chi) := by
    simpa [spaced, q, b, aeval_monomial] using value
  have result := extract_multiple_at_root p k hp z primitive (spaced q 1 c)
    (spaced p b chi) scale (by simpa only [one_mul] using spaced_degree q 1 hq (by decide) c)
    (by rw [show p^(k+1) = b*p from qb]; exact spaced_degree p b hp.pos hb chi)
    ((pt 0 hq).trans c0) cst val ht
  change (spaced q 1 c).coeff (b*t) = scale * (spaced p b chi).coeff (b*t) at result
  rwa [pt _ ip, st ht] at result

#print axioms periodic_coeff
#print axioms extract_at_root
#print axioms trace_coefficients

end GarciaExponentCoefficient

/-! The quadratic Gauss sum in the finite coefficient convention of the
nonabelian exponent bound. The given primitive root may have any p-power
order, including p itself. -/

namespace GarciaQuadraticGauss

open Finset AddChar MulChar

noncomputable def gamma {L : Type*} [Field L] (p k : ℕ) [Fact p.Prime] (z : L) : L :=
  ∑ j ∈ range p, (legendreSym p j : L) * z^(p^k*j)

theorem gamma_sq {L : Type*} [Field L] [CharZero L] (p k : ℕ) [Fact p.Prime]
    (mod4 : p % 4 = 3) (z : L) (primitive : IsPrimitiveRoot z (p^(k+1))) :
    gamma p k z ^ 2 = -(p : L) := by
  have hp : p.Prime := Fact.out
  have hb := pow_pos hp.pos k
  have hpz : IsPrimitiveRoot (z^(p^k)) p := by
    have h := primitive.pow_of_dvd hb.ne' (pow_dvd_pow p (Nat.le_succ k))
    simpa only [pow_succ, Nat.mul_div_cancel_left _ hb] using h
  let ψ := zmodChar p hpz.pow_eq_one
  let χ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom L)
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hχ : χ ≠ 1 :=
    (ringHomComp_ne_one_iff (Int.castRingHom L).injective_int).mpr
      (quadraticChar_ne_one hchar)
  have hm : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_three_mod_four mod4]
  have sq := gaussSum_sq hχ ((quadraticChar_isQuadratic (ZMod p)).comp _)
    (zmodChar_primitive_of_primitive_root p hpz)
  have coeff : χ (-1) = -1 := by simp [χ, hm]
  rw [coeff, neg_one_mul, ZMod.card] at sq
  suffices h : gamma p k z = gaussSum χ ψ by rwa [h]
  let e : Fin p ≃ ZMod p :=
    { toFun := fun i => (i.val : ZMod p)
      invFun := fun x => ⟨x.val, x.val_lt⟩
      left_inv := fun i => Fin.ext (by simpa only [ZMod.val_natCast] using Nat.mod_eq_of_lt i.isLt)
      right_inv := ZMod.natCast_zmod_val }
  rw [gamma, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin p, χ (e i) * ψ (e i) := by
      apply sum_congr rfl
      intro i _
      simp [e, ψ, χ, legendreSym, zmodChar_apply', pow_mul]
    _ = _ := e.sum_comp (fun x => χ x * ψ x)

theorem scaled_gamma_sq {L : Type*} [Field L] [CharZero L] (p k a : ℕ) [Fact p.Prime]
    (mod4 : p % 4 = 3) (z : L) (primitive : IsPrimitiveRoot z (p^(k+1))) :
    ((p : L)^a * gamma p k z)^2 = -(p : L)^(2*a+1) := by
  rw [mul_pow, gamma_sq p k mod4 z primitive, ← pow_mul, pow_succ]
  ring

#print axioms gamma_sq
#print axioms scaled_gamma_sq

end GarciaQuadraticGauss

/-! The index bound from the two evaluations of the same character trace.
This part is independent of the construction of the representation. -/

namespace GarciaExponent

open Finset GarciaQuadraticGauss

/-- The coefficient at p^k has absolute value at least p^a. Multiplying
by the subgroup order and comparing exponents gives k+1 ≤ a+1. -/
theorem exponent_from_trace {L : Type*} [Field L] [CharZero L]
    (p k a m : ℕ) [Fact p.Prime] (index : m*p^(k+1) = p^(2*a+1))
    (z : L) (primitive : IsPrimitiveRoot z (p^(k+1))) (c : ℕ → ℤ)
    (c0 : c 0 = 0) (bound : (c (p^k)).natAbs ≤ m) (u : ℤ) (odd : Odd u)
    (value : (∑ j ∈ range (p^(k+1)), (c j : L)*z^j) =
      (u : L)*(p : L)^a*gamma p k z) : k+1 ≤ a+1 := by
  have hp : p.Prime := Fact.out
  have eq := GarciaExponentCoefficient.trace_coefficients p k hp z primitive c
    (fun j => legendreSym p j) (u*(p : ℤ)^a) c0 (by simp)
    (by simpa [gamma] using value) hp.one_lt
  have at_b : c (p^k) = u*(p : ℤ)^a := by simpa using eq
  rw [at_b, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at bound
  have un : u ≠ 0 := by obtain ⟨i, hi⟩ := odd; omega
  have one : 1 ≤ u.natAbs := Int.natAbs_pos.mpr un
  have lower : p^a ≤ m := (by simpa only [one_mul] using Nat.mul_le_mul_right (p^a) one :
    p^a ≤ u.natAbs * p^a).trans bound
  have size : p^(a+(k+1)) ≤ p^(2*a+1) := by
    rw [pow_add, ← index]
    exact Nat.mul_le_mul_right _ lower
  have exps := (pow_le_pow_iff_right₀ hp.one_lt).mp size
  omega

/-- If the odd-dimensional trace, its scalar square and its range-sum
description come from an operator, no multiplicity integer is required. -/
theorem exponent_from_operator_trace {L V : Type*} [Field L] [CharZero L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (p k a m : ℕ) [Fact p.Prime] (mod4 : p % 4 = 3)
    (index : m*p^(k+1) = p^(2*a+1)) (z : L) (primitive : IsPrimitiveRoot z (p^(k+1)))
    (c : ℕ → ℤ) (c0 : c 0 = 0) (bound : (c (p^k)).natAbs ≤ m)
    (M : Module.End L V) (dim : Module.finrank L V = m)
    (square : M*M = (-(p : L)^(2*a+1)) • 1)
    (value : (∑ j ∈ range (p^(k+1)), (c j : L)*z^j) = LinearMap.trace L V M) :
    k+1 ≤ a+1 := by
  let r : L := (p : L)^a * gamma p k z
  have rsq : r^2 = -(p : L)^(2*a+1) := scaled_gamma_sq p k a mod4 z primitive
  have pne : (p : L) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have rn : r ≠ 0 := by
    intro h
    have : -(p : L)^(2*a+1) = 0 := by rw [← rsq, h]; simp
    exact (neg_ne_zero.mpr (pow_ne_zero _ pne)) this
  have parity : Odd (Module.finrank L V) := by
    rw [dim]
    have hp : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three mod4)
    apply Odd.of_dvd_nat (show Odd (p^(2*a+1)) from hp.pow)
    exact ⟨p^(k+1), index.symm⟩
  obtain ⟨u, hu, trace⟩ := odd_trace M r rn (by rw [← pow_two r, rsq]; exact square) parity
  apply exponent_from_trace p k a m index z primitive c c0 bound u hu
  rw [value, trace, mul_assoc]

#print axioms exponent_from_trace
#print axioms exponent_from_operator_trace

end GarciaExponent

/-! The cyclic coset action written with the actual integer coefficients. -/

namespace GarciaExplicit

open Finset

variable {G K : Type*} [Group G] [Field K]

/-- Applying the group-ring action amounts to weighting each group action
    by its own coefficient. The sum runs over the full group. -/
theorem lift_eq_weighted_sum [Fintype G] (H : Subgroup G) (χ : H →* K)
    (T : MonoidAlgebra ℤ G) :
    MonoidAlgebra.lift ℤ (Module.End K ((G ⧸ H) → K)) G (GarciaAction.action H χ) T =
      ∑ g : G, (T.coeff g : K) • GarciaAction.action H χ g := by
  classical
  rw [MonoidAlgebra.lift_apply, T.coeff.sum_fintype
    (fun g b => b • GarciaAction.action H χ g) (fun _ => zero_smul _ _)]
  apply Finset.sum_congr rfl
  intro g _
  ext f i
  simp [zsmul_eq_mul]

/-- The explicit operator on the nontrivial character space squares to the
    negative group order, without any choice of a square root. -/
theorem explicit_square [Fintype G] (H : Subgroup G) (χ : H →* K)
    (nontriv : ∃ h : H, χ h ≠ 1) (T : MonoidAlgebra ℤ G)
    (square : T^2 = (∑ g : G, MonoidAlgebra.of ℤ G g) - (Fintype.card G : MonoidAlgebra ℤ G)) :
    (∑ g : G, (T.coeff g : K) • GarciaAction.action H χ g)^2 =
      (-(Fintype.card G : K)) • (1 : Module.End K ((G ⧸ H) → K)) := by
  let ρ := MonoidAlgebra.lift ℤ (Module.End K ((G ⧸ H) → K)) G (GarciaAction.action H χ)
  rw [← lift_eq_weighted_sum]
  change (ρ T)^2 = _
  have eq := congrArg ρ square
  simp only [map_pow, map_sub, map_sum, map_natCast] at eq
  have zero : (∑ g : G, ρ (MonoidAlgebra.of ℤ G g)) = 0 := by
    simpa only [ρ, MonoidAlgebra.lift_of] using GarciaAction.sum_action H χ nontriv
  rw [eq, zero, zero_sub]
  ext f i
  simp

section Coefficients

variable [DecidableEq G]

/-- The coefficient is the membership indicator minus its inverse indicator. -/
theorem signed_coeff (D : Finset G) (g : G) :
    (GarciaSquare.signed D).coeff g =
      (if g ∈ D then 1 else 0) - (if g⁻¹ ∈ D then 1 else 0) := by
  simp [GarciaSquare.signed, GarciaSquare.subset, GarciaSquare.opposite, MonoidAlgebra.coeff_sub,
    Finsupp.sub_apply, MonoidAlgebra.coeff_sum, Finsupp.single_apply, inv_eq_iff_eq_inv]

theorem signed_coeff_abs_le_one (D : Finset G) (g : G) : |(GarciaSquare.signed D).coeff g| ≤ 1 := by
  rw [signed_coeff]
  by_cases h : g ∈ D <;> by_cases h' : g⁻¹ ∈ D <;> simp [h,h']

theorem signed_coeff_one (D : Finset G) : (GarciaSquare.signed D).coeff 1 = 0 := by
  simp [signed_coeff]

/-- In particular the absolute sum of signs over any m coset representatives
    is at most m, even if the conjugates repeat. -/
theorem abs_sum_signed_coeff_le_card {ι : Type*} [Fintype ι] (D : Finset G) (f : ι → G) :
    |∑ i, (GarciaSquare.signed D).coeff (f i)| ≤ (Fintype.card ι : ℤ) := by
  calc
    _ ≤ ∑ i, |(GarciaSquare.signed D).coeff (f i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (1:ℤ) := Finset.sum_le_sum fun i _ => signed_coeff_abs_le_one D (f i)
    _ = _ := by simp

end Coefficients

#print axioms lift_eq_weighted_sum
#print axioms explicit_square
#print axioms signed_coeff
#print axioms signed_coeff_abs_le_one
#print axioms signed_coeff_one
#print axioms abs_sum_signed_coeff_le_card

end GarciaExplicit

/-! The restricted trace is a Fourier sum of conjugacy-class signs. -/

namespace GarciaExponent

variable {G K : Type*} [Group G] [Field K] (H : Subgroup G)

private noncomputable def coordinate (x : G) : H :=
  ⟨(QuotientGroup.mk x : G ⧸ H).out⁻¹*x, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩

private theorem rep_mul (j : G ⧸ H) (h : H) :
    (QuotientGroup.mk (j.out*h.val) : G ⧸ H) = j := by
  rw [QuotientGroup.mk_mul_of_mem _ h.property, QuotientGroup.out_eq']

private theorem coord_rep_mul (j : G ⧸ H) (h : H) : coordinate H (j.out*h.val) = h := by
  apply Subtype.ext
  change (QuotientGroup.mk (j.out*h.val) : G ⧸ H).out⁻¹*(j.out*h.val) = h.val
  rw [rep_mul]
  group

private noncomputable def enumerate : (G ⧸ H) × H ≃ G where
  toFun q := q.1.out*q.2.val
  invFun x := (QuotientGroup.mk x, coordinate H x)
  left_inv := by rintro ⟨j,h⟩; change (_, _) = (j,h); rw [rep_mul, coord_rep_mul]
  right_inv := by intro x; change _ * (_⁻¹*x) = x; group

variable (χ : H →* K)

private theorem block_action (i j : G ⧸ H) (h : H) (f : (G ⧸ H) → K) :
    GarciaAction.action H χ (i.out*(j.out*h.val)⁻¹) f i = χ h * f j := by
  change χ (coordinate H ((i.out*(j.out*h.val)⁻¹)⁻¹*i.out)) *
    f (QuotientGroup.mk ((i.out*(j.out*h.val)⁻¹)⁻¹*i.out)) = _
  have e : (i.out*(j.out*h.val)⁻¹)⁻¹*i.out = j.out*h.val := by group
  rw [e, rep_mul, coord_rep_mul]

/-- Each diagonal coefficient of a weighted action is a sum over the
cyclic subgroup, averaged over its conjugates when taking the trace. -/
theorem trace_on_cosets [Fintype G] [Fintype H] [Fintype (G ⧸ H)] (w : G → K) :
    LinearMap.trace K ((G ⧸ H) → K) (∑ g : G, w g • GarciaAction.action H χ g) =
      ∑ h : H, (∑ i : G ⧸ H, w (i.out * h.val⁻¹ * i.out⁻¹)) * χ h := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (G ⧸ H))]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr,
    LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let e := ((enumerate H).trans (Equiv.inv G)).trans (Equiv.mulLeft i.out)
  rw [← e.sum_comp (fun g => w g * (GarciaAction.action H χ g (Pi.basisFun K (G ⧸ H) i)) i)]
  rw [Fintype.sum_prod_type]
  change (∑ j : G ⧸ H, ∑ h : H, w (i.out*(j.out*h.val)⁻¹) *
    (GarciaAction.action H χ (i.out*(j.out*h.val)⁻¹) (Pi.basisFun K (G ⧸ H) i)) i) = _
  simp_rw [block_action, Pi.basisFun_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_eq_single i]
  · simp [mul_inv_rev, mul_assoc]
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

#print axioms trace_on_cosets

end GarciaExponent

namespace GarciaExponent

open Finset

variable {G : Type*} [Group G] [Fintype G]

def generator (g : G) : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩

/-- A faithful linear character exists on every finite cyclic subgroup.
The value at the generator is a primitive root of the precise element order. -/
theorem faithful_character (g : G) : ∃ χ : Subgroup.zpowers g →* ℂ,
    Function.Injective χ ∧ IsPrimitiveRoot (χ (generator g)) (orderOf g) := by
  classical
  let d := orderOf g
  have hd : d ≠ 0 := (orderOf_pos g).ne'
  let : NeZero d := ⟨hd⟩
  have prim := Complex.isPrimitiveRoot_exp d hd
  let e : Subgroup.zpowers g ≃* rootsOfUnity d ℂ :=
    mulEquivOfCyclicCardEq ((Nat.card_zpowers g).trans prim.card_rootsOfUnity.symm)
  let χ : Subgroup.zpowers g →* ℂ :=
    (Units.coeHom ℂ).comp ((rootsOfUnity d ℂ).subtype.comp e.toMonoidHom)
  have faithful : Function.Injective χ := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  refine ⟨χ, faithful, IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_injective χ faithful, ← Subgroup.orderOf_coe]
  rfl

variable (g : G) [Fintype (G ⧸ Subgroup.zpowers g)]

/-- These integral coefficients average the signs belonging to a conjugate
of an inverse power of the generator over the coset representatives. -/
noncomputable def traceCoeff (w : G → ℤ) (j : ℕ) : ℤ :=
  ∑ i : G ⧸ Subgroup.zpowers g, w (i.out * (g^j)⁻¹ * i.out⁻¹)

omit [Fintype G] in
theorem traceCoeff_zero (w : G → ℤ) (one : w 1 = 0) : traceCoeff g w 0 = 0 := by
  simp [traceCoeff, one]

omit [Fintype G] in
theorem traceCoeff_bound (w : G → ℤ) (bound : ∀ x, |w x| ≤ 1) (j : ℕ) :
    |traceCoeff g w j| ≤ (Fintype.card (G ⧸ Subgroup.zpowers g) : ℤ) := by
  unfold traceCoeff
  calc
    _ ≤ ∑ i : G ⧸ Subgroup.zpowers g, |w (i.out*(g^j)⁻¹*i.out⁻¹)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _i : G ⧸ Subgroup.zpowers g, (1 : ℤ) := Finset.sum_le_sum fun _ _ => bound _
    _ = _ := by simp

/-- The trace of the actual restricted group action, using indices from
zero through the element order minus one. -/
theorem trace_range (χ : Subgroup.zpowers g →* ℂ) (w : G → ℤ) :
    LinearMap.trace ℂ ((G ⧸ Subgroup.zpowers g) → ℂ)
      (∑ x : G, (w x : ℂ) • GarciaAction.action (Subgroup.zpowers g) χ x) =
    ∑ j ∈ range (orderOf g), (traceCoeff g w j : ℂ) * (χ (generator g))^j := by
  classical
  let := Fintype.ofFinite (Subgroup.zpowers g)
  rw [trace_on_cosets]
  let e := finEquivZPowers (isOfFinOrder_of_finite g)
  rw [← e.sum_comp (fun h => (∑ i : G ⧸ Subgroup.zpowers g, (w (i.out*h.val⁻¹*i.out⁻¹) : ℂ)) * χ h)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have eq : e i = (generator g)^i.val := by apply Subtype.ext; rfl
  rw [eq, map_pow]
  simp [traceCoeff, generator]

#print axioms faithful_character
#print axioms trace_range
#print axioms traceCoeff_bound

end GarciaExponent

namespace GarciaExponent

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-- Garcia's exponent question. In a group of order p^(2a+1) carrying a
skew Hadamard difference set the exponent divides p^(a+1). The hypotheses
are the skew partition and the uniform ordered-difference counts. -/
theorem exponent_of_skew_difference_set [DecidableEq G] (D : Finset G) (lam p a : ℕ)
    (hp : p.Prime) (card : Fintype.card G = p^(2*a+1))
    (identity : 1 ∉ D) (skew : ∀ g : G, g ≠ 1 → (g⁻¹ ∈ D ↔ g ∉ D))
    (overlap : ∀ g : G, g ≠ 1 → (D.filter fun y => g*y ∈ D).card = lam) :
    Monoid.exponent G ∣ p^(a+1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have vlarge : 1 < Fintype.card G := by rw [card]; exact Nat.one_lt_pow (by omega) hp.one_lt
  obtain ⟨v,kD⟩ := GarciaSquare.parameters_of_skew D lam vlarge.ne' identity skew overlap
  have vodd : Odd (p^(2*a+1)) := ⟨2*lam+1, by omega⟩
  have podd : Odd p := Odd.of_dvd_nat vodd (dvd_pow_self p (by omega))
  have mod4 : p%4=3 := by
    by_contra no
    have oddp := Nat.odd_iff.mp podd
    have one : p%4=1 := by omega
    have three : p^(2*a+1)%4=3 := by omega
    rw [Nat.pow_mod, one, one_pow] at three
    omega
  let T := GarciaSquare.signed D
  have signedSquare := GarciaSquare.signed_square D lam v kD identity skew overlap
  have pg : IsPGroup p G := IsPGroup.of_card ((Nat.card_eq_fintype_card).trans card)
  apply Monoid.exponent_dvd.mpr
  intro g
  obtain ⟨s, hs⟩ := pg.exists_orderOf_eq_pow g
  cases s with
  | zero => simp [hs]
  | succ k =>
    let H := Subgroup.zpowers g
    let := Fintype.ofFinite (G ⧸ H)
    let m := Fintype.card (G ⧸ H)
    have index : m*p^(k+1) = p^(2*a+1) := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [show Nat.card H = p^(k+1) from (Nat.card_zpowers g).trans hs] at h
      exact (show m*p^(k+1) = Nat.card G by simpa [m,Nat.card_eq_fintype_card] using h.symm).trans
        ((Nat.card_eq_fintype_card).trans card)
    obtain ⟨χ,inj,zprim⟩ := faithful_character g
    let z := χ (generator g)
    have primitive : IsPrimitiveRoot z (p^(k+1)) := hs ▸ zprim
    have nontriv : ∃ h : H, χ h ≠ 1 := by
      refine ⟨generator g, fun eq => ?_⟩
      have gone : g=1 := congrArg Subtype.val (inj (eq.trans χ.map_one.symm))
      have many : 1 < p^(k+1) := Nat.one_lt_pow (by omega) hp.one_lt
      rw [gone, orderOf_one] at hs
      omega
    let w : G → ℤ := fun x => T.coeff x
    let c := traceCoeff g w
    let M := ∑ x : G, (w x : ℂ) • GarciaAction.action H χ x
    have c0 : c 0 = 0 := traceCoeff_zero g w (GarciaExplicit.signed_coeff_one D)
    have bound : (c (p^k)).natAbs ≤ m := by
      have e := traceCoeff_bound g w (GarciaExplicit.signed_coeff_abs_le_one D) (p^k)
      exact_mod_cast (show ((c (p^k)).natAbs : ℤ) ≤ (m : ℤ) by simpa [Int.natCast_natAbs] using e)
    have square : M*M = (-(p : ℂ)^(2*a+1)) • 1 := by
      have e := GarciaExplicit.explicit_square H χ nontriv T signedSquare
      simpa only [pow_two,card,Nat.cast_pow] using e
    have value : (∑ j ∈ range (p^(k+1)), (c j : ℂ)*z^j) = LinearMap.trace ℂ ((G ⧸ H) → ℂ) M := by
      simpa only [hs] using (trace_range g χ w).symm
    have le := exponent_from_operator_trace p k a m mod4 index z primitive c c0 bound M
      (by simp [m]) square value
    rw [hs]
    exact pow_dvd_pow p le

#print axioms exponent_of_skew_difference_set

end GarciaExponent
