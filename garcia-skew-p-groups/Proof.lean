module

public import Mathlib

public section

/-! The signed square in the integral group ring, derived from the actual
skew partition and the constant difference multiplicities of a subset. -/

namespace GarciaSquare

open Finset
open scoped BigOperators
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

abbrev RingG (G : Type*) [Group G] := MonoidAlgebra ℤ G
noncomputable abbrev elt (g : G) : RingG G := MonoidAlgebra.of ℤ G g
noncomputable def allG : RingG G := ∑ g : G, elt g
noncomputable def subset (D : Finset G) : RingG G := ∑ x ∈ D, elt x
noncomputable def opposite (D : Finset G) : RingG G := ∑ x ∈ D, elt x⁻¹
noncomputable def signed (D : Finset G) : RingG G := subset D - opposite D

omit [Fintype G] in
private theorem coeff_elt (g x : G) : (elt g).coeff x = if g=x then 1 else 0 := by
  exact Finsupp.single_apply

omit [DecidableEq G] in
private theorem coeff_all (g : G) : (allG : RingG G).coeff g = 1 := by
  simp [allG, MonoidAlgebra.coeff_sum]

omit [Fintype G] in
private theorem coeff_subset (D : Finset G) (g : G) :
    (subset D).coeff g = if g ∈ D then 1 else 0 := by
  simp [subset, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

omit [Fintype G] in
private theorem coeff_opposite (D : Finset G) (g : G) :
    (opposite D).coeff g = if g⁻¹ ∈ D then 1 else 0 := by
  simp [opposite, MonoidAlgebra.coeff_sum, Finsupp.single_apply, inv_eq_iff_eq_inv]

omit [Fintype G] in
private theorem coeff_product (D : Finset G) (g : G) :
    (subset D * opposite D).coeff g = ((D.filter fun y => g*y ∈ D).card : ℤ) := by
  unfold subset opposite
  rw [mul_sum]
  simp only [sum_mul, ← map_mul, MonoidAlgebra.coeff_sum]
  simp [Finsupp.single_apply, mul_inv_eq_iff_eq_mul]

omit [DecidableEq G] in
private theorem all_invariant (g : G) :
    elt g * (allG : RingG G) = allG ∧ (allG : RingG G) * elt g = allG := by
  constructor
  · simpa only [allG, mul_sum, ← map_mul, Equiv.coe_mulLeft, elt] using
      Equiv.sum_comp (Equiv.mulLeft g) (elt (G:=G))
  · simpa only [allG, sum_mul, ← map_mul, Equiv.coe_mulRight, elt] using
      Equiv.sum_comp (Equiv.mulRight g) (elt (G:=G))

/-- The derived sign identity uses the difference convention xy⁻¹=g, or x=gy. -/
theorem signed_square (D : Finset G) (lam : ℕ) (groupOrder : Fintype.card G = 4*lam+3)
    (size : D.card = 2*lam+1) (identity : 1 ∉ D)
    (skew : ∀ g : G, g ≠ 1 → (g⁻¹ ∈ D ↔ g ∉ D))
    (overlap : ∀ g : G, g ≠ 1 → (D.filter fun y => g*y ∈ D).card = lam) :
    (signed D)^2 = (∑ g : G, MonoidAlgebra.of ℤ G g) - (Fintype.card G : RingG G) := by
  classical
  let B := subset D
  let C := opposite D
  let J : RingG G := allG
  have skew_sum : B+C = J-1 := by
    ext g
    change (subset D).coeff g + (opposite D).coeff g = (allG : RingG G).coeff g - (1 : RingG G).coeff g
    rw [coeff_subset, coeff_opposite, coeff_all]
    change _ = 1 - (elt (1:G)).coeff g
    rw [coeff_elt]
    by_cases one : g = 1
    · simp [one, identity]
    · by_cases mem : g ∈ D <;> simp [skew g one, mem, Ne.symm one]
  have product : B*C = (lam+1 : ℕ) + (lam : RingG G)*J := by
    ext g
    change (subset D * opposite D).coeff g = _
    rw [coeff_product]
    simp only [J, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_natCast,
      MonoidAlgebra.coeff_natCast_mul, coeff_all, mul_one, Finsupp.single_apply]
    by_cases one : g=1
    · simp [one, size]; ring
    · simp [Ne.symm one, overlap g one]
  have BJ : B*J = J*B := by
    change (∑ x ∈ D, elt x)*allG = allG*(∑ x ∈ D, elt x)
    simp only [sum_mul, mul_sum, (all_invariant _).1, (all_invariant _).2]
  have JJ : J*J = (Fintype.card G : RingG G)*J := by
    change (∑ g : G, elt g)*allG = _
    simp only [sum_mul, (all_invariant _).1, sum_const, card_univ, nsmul_eq_mul, J]
  change (B-C)^2 = J-(Fintype.card G : RingG G)
  have hC : C = J-1-B := by rw [← skew_sum]; abel
  rw [hC] at product ⊢
  rw [mul_sub, mul_sub, mul_one] at product
  rw [groupOrder] at JJ ⊢
  push_cast at JJ product ⊢
  linear_combination (norm := noncomm_ring) JJ - 4 * product + 2 * BJ
  norm_num [zsmul_eq_mul]

/-- The two numerical parameters follow by counting the skew partition and
the ordered pairs of distinct points of the difference set. -/
theorem parameters_of_skew (D : Finset G) (lam : ℕ) (nontrivial : Fintype.card G ≠ 1)
    (identity : 1 ∉ D) (skew : ∀ g : G, g ≠ 1 → (g⁻¹ ∈ D ↔ g ∉ D))
    (overlap : ∀ g : G, g ≠ 1 → (D.filter fun y => g*y ∈ D).card = lam) :
    Fintype.card G = 4*lam+3 ∧ D.card = 2*lam+1 := by
  classical
  let mark (g : G) : ℕ := if g ∈ D then 1 else 0
  have count_mark : ∑ g : G, mark g = D.card := by simp [mark]
  have inv_mark : ∑ g : G, mark g⁻¹ = D.card :=
    (Equiv.sum_comp (Equiv.inv G) mark).trans count_mark
  have skew_count : D.card+D.card+1 = Fintype.card G := by
    calc
      _ = (∑ g : G, mark g) + (∑ g : G, mark g⁻¹) + ∑ g : G, if g=1 then 1 else 0 := by
        rw [count_mark, inv_mark]; simp
      _ = ∑ _ : G, (1:ℕ) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro g _
        by_cases one : g=1
        · simp [one, mark, identity]
        · by_cases mem : g ∈ D <;> simp [one, mark, skew g one, mem]
      _ = _ := by simp
  have slices (g : G) : (D.filter fun y => g*y ∈ D).card = ∑ y ∈ D, mark (g*y) := by
    simp [mark]
  let hits (g : G) := (D.filter fun y => g*y ∈ D).card
  have pairs : ∑ g : G, hits g = D.card*D.card := by
    simp only [hits, slices]
    rw [sum_comm]
    have right (y : G) : ∑ g : G, mark (g*y) = D.card := by
      simpa only [Equiv.coe_mulRight] using
        (Equiv.sum_comp (Equiv.mulRight y) mark).trans count_mark
    simp [right]
  have outside : ∑ g ∈ (univ : Finset G).erase 1, hits g =
      ((univ : Finset G).erase 1).card * lam := by
    calc
      _ = ∑ _ ∈ (univ : Finset G).erase 1, lam :=
        sum_congr rfl (fun g hg => overlap g (ne_of_mem_erase hg))
      _ = _ := by simp
  have total : D.card + (Fintype.card G - 1)*lam = D.card*D.card := by
    have h := add_sum_erase (univ : Finset G) hits (mem_univ (1:G))
    rw [outside, pairs] at h
    simpa [hits] using h
  have pos : 0 < D.card := by omega
  have hminus : Fintype.card G-1 = D.card+D.card := by omega
  rw [hminus] at total
  have factored : D.card*(2*lam+1) = D.card*D.card := by
    rw [← total]; ring
  have size := Nat.eq_of_mul_eq_mul_left pos factored
  omega

#print axioms signed_square
#print axioms parameters_of_skew

end GarciaSquare

/-! A nontrivial cyclic character cuts the regular module down to one
coordinate per coset. The sum of the entire group acts as zero there. -/

namespace GarciaAction

open Finset

variable {G K : Type*} [Group G] [Field K] (H : Subgroup G) (χ : H →* K)

private noncomputable def coord (x : G) : H :=
  ⟨(QuotientGroup.mk x : G ⧸ H).out⁻¹*x, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩

private theorem coord_mul (x : G) (h : H) : coord H (x*h.val) = coord H x * h := by
  apply Subtype.ext
  change (QuotientGroup.mk (x*h.val) : G ⧸ H).out⁻¹*(x*h.val) =
    ((QuotientGroup.mk x : G ⧸ H).out⁻¹*x)*h.val
  rw [QuotientGroup.mk_mul_of_mem _ h.property, mul_assoc]

private noncomputable def lift (f : (G ⧸ H) → K) (x : G) : K :=
  χ (coord H x) * f (QuotientGroup.mk x)

private theorem twist (f : (G ⧸ H) → K) (x : G) (h : H) :
    lift H χ f (x*h.val) = χ h * lift H χ f x := by
  simp only [lift, coord_mul, map_mul, QuotientGroup.mk_mul_of_mem _ h.property]
  ring

private theorem lift_out (f : (G ⧸ H) → K) (i : G ⧸ H) : lift H χ f i.out = f i := by
  have h : coord H i.out = 1 := by
    apply Subtype.ext
    simp [coord]
  simp [lift, h]

private noncomputable def translate (g : G) : Module.End K ((G ⧸ H) → K) where
  toFun f i := lift H χ f (g⁻¹*i.out)
  map_add' f f' := by ext i; simp [lift, mul_add]
  map_smul' r f := by ext i; simp [lift]; ring

private theorem lift_translate (g : G) (f : (G ⧸ H) → K) (x : G) :
    lift H χ (translate H χ g f) x = lift H χ f (g⁻¹*x) := by
  let i := (QuotientGroup.mk x : G ⧸ H)
  have cancel : (g⁻¹*i.out)*(coord H x).val = g⁻¹*x := by simp [coord, i, mul_assoc]
  rw [← cancel, twist]
  rfl

noncomputable def action : G →* Module.End K ((G ⧸ H) → K) where
  toFun := translate H χ
  map_one' := by ext f i; change lift H χ f (1⁻¹*i.out) = f i; simp [lift_out]
  map_mul' g h := by
    ext f i
    change lift H χ f ((g*h)⁻¹*i.out) = lift H χ (translate H χ h f) (g⁻¹*i.out)
    rw [lift_translate, mul_inv_rev, mul_assoc]

variable [Fintype G]

/-- The group sum kills every nontrivial cyclic character component.
In fact this works for any subgroup carrying a nontrivial character. -/
theorem sum_action (nontriv : ∃ h : H, χ h ≠ 1) : ∑ g : G, action H χ g = 0 := by
  classical
  obtain ⟨h, hh⟩ := nontriv
  apply LinearMap.ext
  intro f
  funext i
  change (∑ g : G, translate H χ g) f i = 0
  simp only [LinearMap.sum_apply, Finset.sum_apply]
  change ∑ g : G, lift H χ f (g⁻¹*i.out) = 0
  let z := ∑ x : G, lift H χ f x
  have hz : z = 0 := by
    have E := Equiv.sum_comp (Equiv.mulRight (h.val)) (lift H χ f)
    change ∑ x : G, lift H χ f (x*h.val) = z at E
    simp only [twist, ← Finset.mul_sum] at E
    exact (mul_eq_zero.mp (show (χ h-1)*z = 0 by rw [sub_mul, one_mul, show χ h*z=z from E, sub_self])).resolve_left (sub_ne_zero.mpr hh)
  exact (Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight i.out)) (lift H χ f)).trans hz

/-- The image of a group-ring element whose square is the group sum minus
the group order is a square root of that negative scalar matrix. -/
theorem square_on_character [CharZero K] (nontriv : ∃ h : H, χ h ≠ 1)
    (T : MonoidAlgebra ℤ G)
    (square : T^2 = (∑ g : G, MonoidAlgebra.of ℤ G g) - (Fintype.card G : MonoidAlgebra ℤ G)) :
    ∃ M : Module.End K ((G ⧸ H) → K), M^2 = (-(Fintype.card G : K)) • 1 := by
  let ρ := MonoidAlgebra.lift ℤ (Module.End K ((G ⧸ H) → K)) G (action H χ)
  refine ⟨ρ T, ?_⟩
  have eq := congrArg ρ square
  simp only [map_pow, map_sub, map_sum, map_natCast] at eq
  have whole : (∑ g : G, ρ (MonoidAlgebra.of ℤ G g)) = 0 := by
    simpa only [ρ, MonoidAlgebra.lift_of] using sum_action H χ nontriv
  rw [eq, whole, zero_sub]
  ext f i
  simp

#print axioms sum_action
#print axioms square_on_character

end GarciaAction

/-! Determinants in odd dimension and rational cyclotomic fields with
coprime conductors, for García's Conjecture 2.9. -/

namespace GarciaSkew

open Module Polynomial IntermediateField IsCyclotomicExtension

private theorem square_of_odd_power {K : Type*} [Field K] {c b : K} {n : ℕ}
    (h : b^2 = c^n) (odd : Odd n) : ∃ x : K, x^2 = c := by
  by_cases zero : c = 0
  · exact ⟨0, by simp [zero]⟩
  obtain ⟨k, hk⟩ := odd
  refine ⟨b / c^k, ?_⟩
  rw [div_pow, h, hk, pow_succ, pow_mul, ← pow_mul]
  field_simp
  ring

/-- If a square matrix in odd dimension squares to cI, then c is a square. -/
theorem exists_sq_eq_of_matrix_sq {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (c : K) (h : M^2 = c • 1) (odd : Odd (Fintype.card ι)) :
    ∃ x : K, x^2 = c := by
  apply square_of_odd_power (b := M.det) _ odd
  simpa only [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one] using congrArg Matrix.det h

/-- Basis-free version for a linear endomorphism. -/
theorem exists_sq_eq_of_end_sq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (c : K) (h : T^2 = c • 1) (odd : Odd (finrank K V)) :
    ∃ x : K, x^2 = c := by
  apply square_of_odd_power (b := LinearMap.det T) _ odd
  simpa only [map_pow, LinearMap.det_smul, map_one, mul_one] using congrArg LinearMap.det h

/-- Cyclotomic fields with coprime conductors intersect in the ground field
    when all three relevant cyclotomic polynomials are irreducible. -/
theorem cyclotomic_inf_eq_bot_of_irreducible {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (A B : IntermediateField k Ω) (p l : ℕ) [NeZero p] [NeZero l]
    [IsCyclotomicExtension {p} k A] [IsCyclotomicExtension {l} k B] (cop : p.Coprime l)
    (ip : Irreducible (cyclotomic p k)) (il : Irreducible (cyclotomic l k))
    (ipl : Irreducible (cyclotomic (Nat.lcm p l) k)) :
    A ⊓ B = ⊥ := by
  let : FiniteDimensional k A := IsCyclotomicExtension.finiteDimensional {p} k A
  let : FiniteDimensional k B := IsCyclotomicExtension.finiteDimensional {l} k B
  apply IntermediateField.LinearDisjoint.inf_eq_bot
  apply IntermediateField.LinearDisjoint.of_finrank_sup
  apply le_antisymm (IntermediateField.finrank_sup_le A B)
  let f := IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left)
  let g := IntermediateField.inclusion (show B ≤ A ⊔ B from le_sup_right)
  have ha := (zeta_spec p k A).map_of_injective f.injective
  have hb := (zeta_spec l k B).map_of_injective g.injective
  have lower := ha.lcm_totient_le_finrank hb ipl
  rw [cop.lcm_eq_mul, Nat.totient_mul cop] at lower
  rw [IsCyclotomicExtension.finrank A ip, IsCyclotomicExtension.finrank B il]
  exact lower

attribute [-instance] DivisionRing.toRatAlgebra in
/-- Rational cyclotomic fields of coprime positive conductors intersect in ℚ. -/
theorem cyclotomic_inf_eq_bot {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (A B : IntermediateField ℚ Ω) (p l : ℕ) [NeZero p] [NeZero l]
    [IsCyclotomicExtension {p} ℚ A] [IsCyclotomicExtension {l} ℚ B] (cop : p.Coprime l) :
    A ⊓ B = ⊥ :=
  cyclotomic_inf_eq_bot_of_irreducible A B p l cop
    (cyclotomic.irreducible_rat (NeZero.pos p)) (cyclotomic.irreducible_rat (NeZero.pos l))
    (cyclotomic.irreducible_rat (Nat.lcm_pos (NeZero.pos p) (NeZero.pos l)))

attribute [-instance] DivisionRing.toRatAlgebra in
/-- A rational number having square roots in both abstract cyclotomic
fields of coprime conductors already has a rational square root. -/
theorem common_squares_descend (K L : Type*) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (p l : ℕ) [NeZero p] [NeZero l] [IsCyclotomicExtension {p} ℚ K]
    [IsCyclotomicExtension {l} ℚ L] (cop : p.Coprime l) (c : ℚ)
    (x : K) (hx : x^2 = algebraMap ℚ K c) (y : L) (hy : y^2 = algebraMap ℚ L c) :
    ∃ z : ℚ, z^2 = c := by
  let : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {p} ℚ K
  let : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {l} ℚ L
  let Ω := AlgebraicClosure ℚ
  let f : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let g : L →ₐ[ℚ] Ω := IsAlgClosed.lift
  let : IsCyclotomicExtension {p} ℚ f.fieldRange :=
    IsCyclotomicExtension.equiv {p} ℚ K f.equivFieldRange
  let : IsCyclotomicExtension {l} ℚ g.fieldRange :=
    IsCyclotomicExtension.equiv {l} ℚ L g.equivFieldRange
  have fx : (f x)^2 = algebraMap ℚ Ω c := by rw [← map_pow, hx, AlgHom.commutes]
  have gy : (g y)^2 = algebraMap ℚ Ω c := by rw [← map_pow, hy, AlgHom.commutes]
  have both : f x ∈ f.fieldRange ⊓ g.fieldRange := by
    refine ⟨⟨x,rfl⟩, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (fx.trans gy.symm) with same | opp
    · exact ⟨y, same.symm⟩
    · exact ⟨-y, (map_neg g y).trans opp.symm⟩
  rw [cyclotomic_inf_eq_bot f.fieldRange g.fieldRange p l cop] at both
  obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp both
  refine ⟨z, (algebraMap ℚ Ω).injective ?_⟩
  rw [map_pow, hz, fx]

/-- In particular a positive group order v cannot have −v square in both fields. -/
theorem no_common_negative_square (K L : Type*) [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (p l : ℕ) [NeZero p] [NeZero l] [IsCyclotomicExtension {p} ℚ K]
    [IsCyclotomicExtension {l} ℚ L] (cop : p.Coprime l) (v : ℕ) (hv : 0 < v) :
    ¬ ((∃ x : K, x^2 = -(v:K)) ∧ (∃ y : L, y^2 = -(v:L))) := by
  rintro ⟨⟨x,hx⟩, ⟨y,hy⟩⟩
  obtain ⟨z,hz⟩ := common_squares_descend K L p l cop (-(v:ℚ)) x (by simpa using hx) y
    (by simpa using hy)
  have pos : (0:ℚ) < v := by exact_mod_cast hv
  linarith [sq_nonneg z]

#print axioms exists_sq_eq_of_matrix_sq
#print axioms exists_sq_eq_of_end_sq
#print axioms cyclotomic_inf_eq_bot
#print axioms common_squares_descend
#print axioms no_common_negative_square

end GarciaSkew

namespace GarciaConjecture

attribute [local instance 2000] CyclotomicField.algebra

variable {G : Type*} [Group G] [Fintype G]

/-- Every prime divisor supplies a cyclotomic field in which the negative
group order is a square. The subgroup of order p need not be normal. -/
theorem square_at_prime (p : ℕ) (hp : p.Prime) (divides : p ∣ Fintype.card G)
    (odd : Odd (Fintype.card G)) (T : MonoidAlgebra ℤ G)
    (square : T^2 = (∑ g : G, MonoidAlgebra.of ℤ G g) - (Fintype.card G : MonoidAlgebra ℤ G)) :
    ∃ z : CyclotomicField p ℚ, z^2 = -(Fintype.card G : CyclotomicField p ℚ) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  let K := CyclotomicField p ℚ
  let : Algebra ℚ K := CyclotomicField.algebra p ℚ
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card (G := G) p divides
  let H := Subgroup.zpowers g
  let := Fintype.ofFinite (G ⧸ H)
  have cardH : Nat.card H = p := (Nat.card_zpowers g).trans hg
  have hroot := IsCyclotomicExtension.zeta_spec p ℚ K
  let e : H ≃* rootsOfUnity p K := mulEquivOfPrimeCardEq cardH hroot.card_rootsOfUnity
  let χ : H →* K := (Units.coeHom K).comp ((rootsOfUnity p K).subtype.comp e.toMonoidHom)
  have inj : Function.Injective χ := Units.val_injective.comp (Subtype.val_injective.comp e.injective)
  have nontriv : ∃ h : H, χ h ≠ 1 := by
    refine ⟨⟨g, Subgroup.mem_zpowers g⟩, ?_⟩
    intro eq
    have gone : g=1 := congrArg Subtype.val (inj (eq.trans χ.map_one.symm))
    rw [gone, orderOf_one] at hg
    exact hp.ne_one hg.symm
  obtain ⟨A, hA⟩ := GarciaAction.square_on_character H χ nontriv T square
  apply GarciaSkew.exists_sq_eq_of_end_sq A _ hA
  have split := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [← Nat.card_eq_fintype_card, split] at odd
  simpa only [Module.finrank_pi, Nat.card_eq_fintype_card] using (Nat.odd_mul.mp odd).1

/-- Garcia's Conjecture 2.9 from its literal ordered-difference counts. -/
theorem skew_hadamard_p_group [DecidableEq G] (D : Finset G) (lam : ℕ)
    (groupOrder : Fintype.card G = 4*lam+3) (size : D.card = 2*lam+1) (identity : 1 ∉ D)
    (skew : ∀ g : G, g ≠ 1 → (g⁻¹ ∈ D ↔ g ∉ D))
    (overlap : ∀ g : G, g ≠ 1 → (D.filter fun y => g*y ∈ D).card = lam) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  classical
  have vpos : 0<Fintype.card G := Fintype.card_pos
  have vlarge : Fintype.card G ≠ 1 := by omega
  have odd : Odd (Fintype.card G) := ⟨2*lam+1, by omega⟩
  have key := GarciaSquare.signed_square D lam groupOrder size identity skew overlap
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd vlarge
  have unique : IsPrimePow (Fintype.card G) := by
    apply isPrimePow_iff_unique_prime_dvd.mpr
    refine ⟨p, ⟨hp,hd⟩, ?_⟩
    rintro l ⟨hl,hlv⟩
    by_contra ne
    let : NeZero p := ⟨hp.ne_zero⟩
    let : NeZero l := ⟨hl.ne_zero⟩
    let : NeZero (p : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
    let : NeZero (l : ℚ) := ⟨by exact_mod_cast hl.ne_zero⟩
    exact GarciaSkew.no_common_negative_square (CyclotomicField p ℚ) (CyclotomicField l ℚ)
      p l ((Nat.coprime_primes hp hl).mpr (Ne.symm ne)) (Fintype.card G) vpos
      ⟨square_at_prime p hp hd odd _ key, square_at_prime l hl hlv odd _ key⟩
  obtain ⟨l,j,hl,_,val⟩ := (isPrimePow_nat_iff _).mp unique
  exact ⟨l,hl,IsPGroup.of_card (by rw [Nat.card_eq_fintype_card]; exact val.symm)⟩

#print axioms square_at_prime
#print axioms skew_hadamard_p_group

/-- The original definition suffices: ordinary ordered difference counts, and
exactly one member from each inverse pair away from the identity. The trivial
group, if admitted as a degenerate example, is also a p-group. -/
theorem of_skew_difference_set [DecidableEq G] (D : Finset G) (lam : ℕ)
    (identity : 1 ∉ D) (skew : ∀ g : G, g ≠ 1 → (g⁻¹ ∈ D ↔ g ∉ D))
    (overlap : ∀ g : G, g ≠ 1 → (D.filter fun y => g*y ∈ D).card = lam) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p G := by
  by_cases trivial : Fintype.card G = 1
  · exact ⟨2, Nat.prime_two, IsPGroup.of_card (n:=0) (by rw [Nat.card_eq_fintype_card,trivial,pow_zero])⟩
  · obtain ⟨v,k⟩ := GarciaSquare.parameters_of_skew D lam trivial identity skew overlap
    exact skew_hadamard_p_group D lam v k identity skew overlap

#print axioms of_skew_difference_set

end GarciaConjecture
