import Mathlib

set_option format.width 220

/-! Auxiliary formal results for the two ternary difference-set comparisons. -/

namespace ReeTitsInequivalence

/-- Distinct fixed-point counts modulo p prevent an equivalence of the
underlying finite types, even if that equivalence need not respect the actions. -/
theorem no_equiv_of_fixed_counts {p : ℕ} [Fact p.Prime]
    {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]
    [Finite A] [Finite B] (hG : IsPGroup p G)
    (h : ¬ Nat.card (MulAction.fixedPoints G A) ≡
      Nat.card (MulAction.fixedPoints G B) [MOD p]) : ¬ Nonempty (A ≃ B) := by
  rintro ⟨e⟩
  apply h
  calc
    Nat.card (MulAction.fixedPoints G A) ≡ Nat.card A [MOD p] :=
      (hG.card_modEq_card_fixedPoints A).symm
    _ = Nat.card B := Nat.card_congr e
    _ ≡ Nat.card (MulAction.fixedPoints G B) [MOD p] :=
      hG.card_modEq_card_fixedPoints B

#print axioms no_equiv_of_fixed_counts

end ReeTitsInequivalence

namespace ReeTitsInequivalence

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

/-- An induced linear embedding preserves and reflects membership. -/
def InducedEmbedding (K : Type*) [Field K] {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (S : Set V) (T : Set W) :=
  {f : V →ₗ[K] W // Function.Injective f ∧ ∀ x, x ∈ S ↔ f x ∈ T}

/-- A linear isomorphism of the target subsets acts by postcomposition.
It need not commute with any group acting on the targets. -/
def postcomposeEquiv (S : Set V) {T : Set W} {T' : Set U}
    (e : W ≃ₗ[K] U) (he : ∀ y, y ∈ T ↔ e y ∈ T') :
    InducedEmbedding K S T ≃ InducedEmbedding K S T' where
  toFun f := ⟨e.toLinearMap.comp f.1, e.injective.comp f.2.1,
    fun x => (f.2.2 x).trans (he _)⟩
  invFun f := ⟨e.symm.toLinearMap.comp f.1, e.symm.injective.comp f.2.1, fun x => by
    have h := he (e.symm (f.1 x))
    rw [e.apply_symm_apply] at h
    exact (f.2.2 x).trans h.symm⟩
  left_inv f := Subtype.ext (LinearMap.ext fun x => e.symm_apply_apply (f.1 x))
  right_inv f := Subtype.ext (LinearMap.ext fun x => e.apply_symm_apply (f.1 x))

variable {G : Type*} [Group G]

/-- The action on induced embeddings is given by postcomposition with a
linear representation preserving the target subset. -/
@[instance_reducible] def embeddingAction (S : Set V) (T : Set W) (ρ : G →* (W ≃ₗ[K] W))
    (stable : ∀ g w, w ∈ T ↔ ρ g w ∈ T) : MulAction G (InducedEmbedding K S T) where
  smul g := postcomposeEquiv S (ρ g) (stable g)
  one_smul f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ρ 1 (f.1 x) = f.1 x
    rw [map_one]
    rfl
  mul_smul g h f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ρ (g*h) (f.1 x) = ρ g (ρ h (f.1 x))
    rw [map_mul]
    rfl

/-- Fixed induced embeddings are exactly induced embeddings into a submodule
whose points are precisely the fixed vectors of the representation. -/
def fixedEmbeddingEquiv (S : Set V) (T : Set W) (ρ : G →* (W ≃ₗ[K] W))
    (stable : ∀ g w, w ∈ T ↔ ρ g w ∈ T) (B : Submodule K W)
    (fixed : ∀ w, w ∈ B ↔ ∀ g, ρ g w = w) :
    letI := embeddingAction S T ρ stable
    MulAction.fixedPoints G (InducedEmbedding K S T) ≃
      InducedEmbedding K S (B.subtype ⁻¹' T) := by
  letI := embeddingAction S T ρ stable
  refine
    { toFun := fun f => ⟨f.1.1.codRestrict B (fun x => ?_), ?_, f.1.2.2⟩
      invFun := fun f => ⟨⟨B.subtype.comp f.1, Subtype.val_injective.comp f.2.1, f.2.2⟩, ?_⟩
      left_inv := fun f => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun f => by apply Subtype.ext; rfl }
  · exact (fixed _).2 fun g => congrArg (fun u : InducedEmbedding K S T => u.1 x) (f.2 g)
  · intro x y h
    exact f.1.2.1 (congrArg Subtype.val h)
  · intro g
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact (fixed _).1 (f.1 x).property g

/-- For a p-group, the full induced-embedding count is congruent to the
count in the fixed submodule. -/
theorem embedding_card_modEq_restriction {p : ℕ} [Fact p.Prime]
    (hp : IsPGroup p G) (S : Set V) (T : Set W) (ρ : G →* (W ≃ₗ[K] W))
    (stable : ∀ g w, w ∈ T ↔ ρ g w ∈ T) (B : Submodule K W)
    (fixed : ∀ w, w ∈ B ↔ ∀ g, ρ g w = w) [Finite (InducedEmbedding K S T)] :
    Nat.card (InducedEmbedding K S T) ≡ Nat.card (InducedEmbedding K S (B.subtype ⁻¹' T)) [MOD p] := by
  let := embeddingAction S T ρ stable
  exact (hp.card_modEq_card_fixedPoints (InducedEmbedding K S T)).trans
    (Nat.card_congr (fixedEmbeddingEquiv S T ρ stable B fixed) ▸ Nat.ModEq.refl _)

#print axioms postcomposeEquiv
#print axioms fixedEmbeddingEquiv
#print axioms embedding_card_modEq_restriction

/-- The linear automorphism group of a subset. -/
def subsetStabilizer (S : Set V) : Subgroup (V ≃ₗ[K] V) where
  carrier := {e | ∀ x, x ∈ S ↔ e x ∈ S}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun ha hb x => (hb x).trans (ha _)
  inv_mem' := by
    intro a ha x
    change x ∈ S ↔ a.symm x ∈ S
    simpa using (ha (a.symm x)).symm

/-- On a finite vector space, an induced self-embedding is an automorphism. -/
noncomputable def selfEmbeddingEquivStabilizer [Finite V] (S : Set V) :
    InducedEmbedding K S S ≃ subsetStabilizer (K := K) S where
  toFun f := ⟨LinearEquiv.ofBijective f.1 ⟨f.2.1, Finite.surjective_of_injective f.2.1⟩, f.2.2⟩
  invFun e := ⟨e.1.toLinearMap, e.1.injective, e.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (LinearEquiv.ext fun _ => rfl)

/-- The acting prime need only miss the linear stabilizer of the reference
subset in the fixed space. -/
theorem no_equivalence_of_reference_stabilizer {p : ℕ} [Fact p.Prime]
    [Finite W] (hp : IsPGroup p G) (ρ : G →* (W ≃ₗ[K] W))
    (B : Submodule K W) (fixed : ∀ w, w ∈ B ↔ ∀ g, ρ g w = w)
    (T U : Set W) (hT : ∀ g w, w ∈ T ↔ ρ g w ∈ T) (hU : ∀ g w, w ∈ U ↔ ρ g w ∈ U)
    (prime : ¬ p ∣ Nat.card (subsetStabilizer (K := K) (B.subtype ⁻¹' T)))
    (different : ¬ ∃ e : B ≃ₗ[K] B, ∀ x : B, (x : W) ∈ T ↔ (e x : W) ∈ U) :
    ¬ ∃ e : W ≃ₗ[K] W, ∀ x, x ∈ T ↔ e x ∈ U := by
  classical
  let S := B.subtype ⁻¹' T
  let S' := B.subtype ⁻¹' U
  let : Finite (InducedEmbedding K S T) := Finite.of_injective
    (fun f : InducedEmbedding K S T => (f.1 : B → W))
    (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))
  let : Finite (InducedEmbedding K S U) := Finite.of_injective
    (fun f : InducedEmbedding K S U => (f.1 : B → W))
    (fun _ _ h => Subtype.ext (LinearMap.ext (congrFun h)))
  let : IsEmpty (InducedEmbedding K S S') :=
    ⟨fun f => different ⟨LinearEquiv.ofBijective f.1 ⟨f.2.1,Finite.surjective_of_injective f.2.1⟩,
      f.2.2⟩⟩
  rintro ⟨e,he⟩
  have hc : Nat.card (InducedEmbedding K S S) ≡ 0 [MOD p] := calc
    Nat.card (InducedEmbedding K S S) ≡ Nat.card (InducedEmbedding K S T) [MOD p] :=
      (embedding_card_modEq_restriction hp S T ρ hT B fixed).symm
    _ = Nat.card (InducedEmbedding K S U) := Nat.card_congr (postcomposeEquiv S e he)
    _ ≡ Nat.card (InducedEmbedding K S S') [MOD p] :=
      embedding_card_modEq_restriction hp S U ρ hU B fixed
    _ = 0 := Nat.card_of_isEmpty
  have div := Nat.modEq_zero_iff_dvd.mp hc
  rw [Nat.card_congr (selfEmbeddingEquivStabilizer (K := K) S)] at div
  exact prime div

/-- A sufficient hypothesis using only the order of the ambient linear group. -/
theorem no_equivalence_of_inequivalent_restrictions {p : ℕ} [Fact p.Prime]
    [Finite W] (hp : IsPGroup p G) (ρ : G →* (W ≃ₗ[K] W))
    (B : Submodule K W) (fixed : ∀ w, w ∈ B ↔ ∀ g, ρ g w = w)
    (T U : Set W) (hT : ∀ g w, w ∈ T ↔ ρ g w ∈ T) (hU : ∀ g w, w ∈ U ↔ ρ g w ∈ U)
    (prime : ¬ p ∣ Nat.card (B ≃ₗ[K] B))
    (different : ¬ ∃ e : B ≃ₗ[K] B, ∀ x : B, (x : W) ∈ T ↔ (e x : W) ∈ U) :
    ¬ ∃ e : W ≃ₗ[K] W, ∀ x, x ∈ T ↔ e x ∈ U :=
  no_equivalence_of_reference_stabilizer hp ρ B fixed T U hT hU
    (fun h => prime (h.trans (Subgroup.card_subgroup_dvd_card _))) different

#print axioms selfEmbeddingEquivStabilizer
#print axioms no_equivalence_of_reference_stabilizer
#print axioms no_equivalence_of_inequivalent_restrictions

section Moment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq K]

/-- Sum of outer products over the translated intersection D ∩ (D+t). -/
noncomputable def intersectionMoment (D : Finset (ι → K)) (t : ι → K) : Matrix ι ι K :=
  ∑ x ∈ D, if x - t ∈ D then Matrix.vecMulVec x x else 0

/-- The second moment transforms by matrix congruence for every shift. -/
theorem intersectionMoment_map (D : Finset (ι → K)) (t : ι → K)
    (e : (ι → K) ≃ₗ[K] (ι → K)) :
    intersectionMoment (D.map e.toEquiv.toEmbedding) (e t) =
      e.toLinearMap.toMatrix' * intersectionMoment D t * e.toLinearMap.toMatrix'.transpose := by
  classical
  simp only [intersectionMoment, Finset.sum_map, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  change (if e x - e t ∈ D.map e.toEquiv.toEmbedding then Matrix.vecMulVec (e x) (e x) else 0) = _
  by_cases h : x-t ∈ D
  · simp [h, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  · simp [h]

theorem intersectionMoment_rank_map (D : Finset (ι → K)) (t : ι → K)
    (e : (ι → K) ≃ₗ[K] (ι → K)) :
    (intersectionMoment (D.map e.toEquiv.toEmbedding) (e t)).rank = (intersectionMoment D t).rank := by
  let A := e.toLinearMap.toMatrix'
  have hA : IsUnit A.det := by
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    exact LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective)
  have ht : IsUnit A.transpose.det := by simpa using hA
  rw [intersectionMoment_map]
  exact (Matrix.rank_mul_eq_left_of_isUnit_det A.transpose (A * intersectionMoment D t) ht).trans
    (Matrix.rank_mul_eq_right_of_isUnit_det A (intersectionMoment D t) hA)

/-- For a finite coordinate field, the number of nonzero shifts giving any
specified rank is invariant under every linear equivalence. -/
theorem intersectionMoment_rank_count [Fintype K] (D : Finset (ι → K)) (r : ℕ)
    (e : (ι → K) ≃ₗ[K] (ι → K)) :
    (Finset.univ.filter fun t : ι → K =>
      t ≠ 0 ∧ (intersectionMoment (D.map e.toEquiv.toEmbedding) t).rank = r).card =
    (Finset.univ.filter fun t : ι → K => t ≠ 0 ∧ (intersectionMoment D t).rank = r).card := by
  classical
  symm
  apply Finset.card_bij' (fun t _ => e t) (fun u _ => e.symm u)
  · intro t ht
    simpa [intersectionMoment_rank_map] using ht
  · intro u hu
    obtain ⟨t,rfl⟩ := e.surjective u
    simpa [intersectionMoment_rank_map] using hu
  · intro t _
    exact e.symm_apply_apply t
  · intro u _
    exact e.apply_symm_apply u

#print axioms intersectionMoment_map
#print axioms intersectionMoment_rank_count

end Moment

end ReeTitsInequivalence

namespace ReeTitsInequivalence

open FiniteField Module Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In characteristic p, a p-power-order operator on a space of dimension p^b
has order dividing p^b. The kernel chain of T − 1 stabilizes by that dimension. -/
theorem prime_power_order_on_plane {p a b : ℕ} [Fact p.Prime] [CharP K p]
    [FiniteDimensional K V] (T : End K V) (hT : T ^ (p^a) = 1)
    (hdim : finrank K V = p^b) : T ^ (p^b) = 1 := by
  have hpos : 0 < finrank K V := hdim ▸ pow_pos (Fact.out : p.Prime).pos _
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  let : CharP (End K V) p := charP_of_injective_algebraMap' K p
  have hbig : (T - 1) ^ (p^a) = 0 := by
    rw [sub_pow_char_pow_of_commute p a (Commute.one_right _), hT, one_pow, sub_self]
  have hnil : (T - 1) ^ (p^b) = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ LinearMap.ker ((T - 1) ^ (p^a)) := by simp [hbig]
    change ((T - 1) ^ (p^b)) x = 0
    rw [← hdim]
    exact End.ker_pow_le_ker_pow_finrank (T - 1) (p^a) hx
  rw [sub_pow_char_pow_of_commute p b (Commute.one_right _), one_pow, sub_eq_zero] at hnil
  exact hnil

#print axioms prime_power_order_on_plane

variable {L : Type*} [Field L] [Algebra K L] [Fintype K] [Finite L]

/-- For a finite-field extension of p-power degree in characteristic p, every
Frobenius-stable plane of dimension p^b is the set of roots of X^(q^(p^b))−X. -/
theorem frobenius_plane_iff {p a b : ℕ} [Fact p.Prime] [CharP K p]
    (hdegree : finrank K L = p^a) (B : Submodule K L) (hdim : finrank K B = p^b)
    (stable : ∀ x ∈ B, x ^ Fintype.card K ∈ B) (x : L) :
    x ∈ B ↔ x ^ (Fintype.card K ^ (p^b)) = x := by
  classical
  let F := (frobeniusAlgHom K L).toLinearMap
  have hpow (n : ℕ) (z : L) : (F^n) z = z^(Fintype.card K ^ n) := by
    rw [pow_apply_eq_iterate]
    exact congrFun (pow_iterate (Fintype.card K) n) z
  have hF : F ^ (p^a) = 1 := by
    let : Fintype L := Fintype.ofFinite L
    ext z
    rw [hpow, ← hdegree, ← Module.card_eq_pow_finrank]
    exact FiniteField.pow_card z
  have stable' : ∀ z ∈ B, F z ∈ B := stable
  have hres : (F.restrict stable') ^ (p^a) = 1 := by
    ext z
    rw [End.pow_restrict]
    change (F ^ (p^a)) (↑z : L) = z
    rw [hF, one_apply_eq_self]
  have hfix := prime_power_order_on_plane (F.restrict stable') hres hdim
  have hs (z : L) (hz : z ∈ B) : z ^ (Fintype.card K ^ (p^b)) = z := by
    rw [← hpow]
    rw [End.pow_restrict] at hfix
    exact congrArg Subtype.val (LinearMap.congr_fun hfix (⟨z,hz⟩ : B))
  let : Fintype B := Fintype.ofFinite B
  let Z := (Finset.univ : Finset B).map (Function.Embedding.subtype fun y : L => y ∈ B)
  let P : L[X] := X ^ (Fintype.card K ^ (p^b)) - X
  have hgt : 1 < Fintype.card K ^ (p^b) :=
    Nat.one_lt_pow (pow_pos (Fact.out : p.Prime).pos b).ne' Fintype.one_lt_card
  have hP : P ≠ 0 := X_pow_sub_X_ne_zero hgt
  have memR (z : L) : z ∈ P.roots.toFinset ↔ z ^ (Fintype.card K ^ (p^b)) = z := by
    simp [P, Multiset.mem_toFinset, mem_roots hP, IsRoot, sub_eq_zero]
  have memZ (z : L) : z ∈ Z ↔ z ∈ B := by simp [Z]
  have sub : Z ⊆ P.roots.toFinset := fun z hz => (memR z).2 (hs z ((memZ z).1 hz))
  have eq : Z = P.roots.toFinset := Finset.eq_of_subset_of_card_le sub <| calc
    P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ = Fintype.card K ^ (p^b) := natDegree_X_pow_sub_X hgt
    _ = Z.card := by simp [Z, Module.card_eq_pow_finrank (K := K) (V := B), hdim]
  exact (memZ x).symm.trans (eq ▸ memR x)

#print axioms frobenius_plane_iff

/-- In a finite-field extension of degree p^a, there is exactly one subspace
of dimension p^b stable under the relative Frobenius for every b ≤ a.
It is the image of the intermediate field of that degree. -/
theorem existsUnique_frobenius_plane {p a b : ℕ} [Fact p.Prime] [CharP K p]
    (hdegree : finrank K L = p^a) (hle : b ≤ a) :
    ∃! B : Submodule K L, finrank K B = p^b ∧ ∀ x ∈ B, x ^ Fintype.card K ∈ B := by
  let : NeZero (p^b) := ⟨(pow_pos (Fact.out : p.Prime).pos b).ne'⟩
  let M := FiniteField.Extension K p (p^b)
  have hM : finrank K M = p^b := FiniteField.finrank_extension K p (p^b)
  obtain ⟨e⟩ : Nonempty (M →ₐ[K] L) := FiniteField.nonempty_algHom_of_finrank_dvd (by
    rw [hM, hdegree]
    exact Nat.pow_dvd_pow p hle)
  let B := LinearMap.range e.toLinearMap
  have hB : finrank K B = p^b := (LinearMap.finrank_range_of_inj e.injective).trans hM
  have hst : ∀ x ∈ B, x ^ Fintype.card K ∈ B := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z ^ Fintype.card K, map_pow e _ _⟩
  refine ⟨B, ⟨hB, hst⟩, ?_⟩
  rintro C ⟨hC,hcs⟩
  ext x
  exact (frobenius_plane_iff hdegree C hC hcs x).trans (frobenius_plane_iff hdegree B hB hst x).symm

#print axioms existsUnique_frobenius_plane

end ReeTitsInequivalence

namespace TernaryDicksonSeven

/-- The two consecutive pairs of moment constraints force the central coefficient to vanish. -/
theorem component_eq_zero {K : Type*} [Field K] (s a b c d : K)
    (hs : s ^ 2 = 1)
    (h₁ : b * (c - a - s*b) = 0) (h₂ : c * (b + s*a) = 0)
    (h₃ : c * (d - b - s*c) = 0) (h₄ : d * (c + s*b) = 0) : c = 0 := by
  by_contra hc
  have hba := (mul_eq_zero.mp h₂).resolve_left hc
  have hab : a + s*b = 0 := by linear_combination s * hba - a * hs
  have hbc : b*c = 0 := by linear_combination h₁ + b * hab
  have hb := (mul_eq_zero.mp hbc).resolve_right hc
  have hdc : d*c = 0 := by simpa [hb] using h₄
  have hd := (mul_eq_zero.mp hdc).resolve_right hc
  have hs' : s ≠ 0 := by
    intro hz
    simp [hz] at hs
  have hstep := (mul_eq_zero.mp h₃).resolve_left hc
  simp [hb, hd, hs', hc] at hstep

#print axioms component_eq_zero

end TernaryDicksonSeven

namespace TernaryQuarticGuard

def level : Fin 7 → ℤ := ![-2, -1, -2, -1, 0, -1, 0]

def coeff (s : Bool) (k : ℤ) : ZMod 3 :=
  let sign : ZMod 3 := if s then 1 else -1
  if k = 7 then 1 else if k = 5 ∨ k = 1 then -sign else if k = 3 then -1 else 0

def entry (s : Bool) (e : Fin 3) (i j : Fin 7) : ZMod 3 :=
  let k : ℤ := 1 + 3 * (j.val : ℤ) - (i.val : ℤ)
  if e = 0 then (if k = 0 then 1 else 0) else if e = 1 then coeff s k else
    ∑ d : Fin 8, coeff s (d.val : ℤ) * coeff s (k - (d.val : ℤ))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem valid_potential : ∀ (s : Bool) (e : Fin 3) (i j : Fin 7),
    entry s e i j ≠ 0 → level j - level i ≤ (e.val : ℤ) - 1 := by
  decide

/-- Equality in the sum around a closed walk forces every edge to be tight. -/
theorem all_steps_tight {ι : Type*} [Fintype ι] (actual bound : ι → ℤ)
    (hle : ∀ i, actual i ≤ bound i) (h : ∑ i, bound i = ∑ i, actual i) :
    ∀ i, actual i = bound i := by
  have sum_zero : ∑ i, (bound i - actual i) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ sub_nonneg.mpr (hle j))).mp sum_zero i (Finset.mem_univ i))).symm

/-- Exact contraction against the prescribed rank-one matrix at the guard. -/
theorem guarded_product {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (a c : ι) (L X Y : Matrix ι ι R) (l r : R)
    (hL : ∀ i, L c i = if i = c then l else 0)
    (hY : ∀ i, Y i a = if i = a then r else 0) :
    (Matrix.single a c (1:R) * ((L*X)*Y)).trace = l * X c a * r := by
  rw [Matrix.trace_single_mul, one_smul]
  simp [Matrix.mul_apply, hL, hY, ite_mul, mul_ite]

#print axioms valid_potential
#print axioms all_steps_tight
#print axioms guarded_product

end TernaryQuarticGuard

namespace SeventhDicksonScalars

variable {F : Type*} [Field F]

/-- Two equal nonzero moment ratios separated by two exponents force a square root of one. -/
theorem sq_of_equal_ratios {c r : F} {H : ℕ} (hr : r ≠ 0)
    (h : c ^ H = r) (h₂ : c ^ (H + 2) = r) : c ^ 2 = 1 := by
  have hc : c ^ H ≠ 0 := h ▸ hr
  apply mul_left_cancel₀ hc
  rw [← pow_add, h₂, mul_one, h]

/-- The three scalar ratios for maps between the two distinct seventh Dickson signs. -/
theorem opposite_impossible {c : F} {H : ℕ} (hne : (-1 : F) ≠ 1)
    (h : c ^ H = -1) (h₂ : c ^ (H + 2) = -1)
    (h₂₀ : c ^ (H + 20) = 1) : False := by
  have hs := sq_of_equal_ratios (neg_ne_zero.mpr one_ne_zero) h h₂
  have hpow : c ^ 20 = 1 := by
    calc c ^ 20 = (c ^ 2) ^ 10 := pow_mul c 2 10
         _ = 1 := by rw [hs, one_pow]
  rw [pow_add, hpow, mul_one, h] at h₂₀
  exact hne h₂₀

/-- For two identical families the two unit ratios force the identity scalar. -/
theorem same_scalar {c : F} {H : ℕ} (hodd : Odd H)
    (h : c ^ H = 1) (h₂ : c ^ (H + 2) = 1) : c = 1 := by
  rcases sq_eq_one_iff.mp (sq_of_equal_ratios one_ne_zero h h₂) with hc | hc
  · exact hc
  · rw [hc, hodd.neg_one_pow] at h
    exact hc.trans h

#print axioms opposite_impossible
#print axioms same_scalar

end SeventhDicksonScalars

namespace ReeTitsRigidity

/-- The alternating sum of all single anticommutator insertions. -/
def alternating {R : Type*} [Ring R] (X : R) : List R → R
  | [] => 0
  | A :: ws => (X * A + A * X) * ws.prod - A * alternating X ws

theorem insertion_cancellation {R : Type*} [Ring R] (X : R) (w : List R) :
    alternating X w = X*w.prod +
      (if w.length % 2 = 0 then -(w.prod*X) else w.prod*X) := by
  induction w with
  | nil => simp [alternating]
  | cons a w ih =>
    by_cases h : w.length % 2 = 0
    · have h' : (w.length + 1) % 2 ≠ 0 := by omega
      simp [alternating, ih, h, h']
      noncomm_ring
    · have h' : (w.length + 1) % 2 = 0 := by omega
      simp [alternating, ih, h, h']
      noncomm_ring

/-- An odd cyclic word doubles the insertion at its initial bond. -/
theorem odd_trace {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (X : Matrix ι ι R) (w : List (Matrix ι ι R)) (h : w.length % 2 ≠ 0) :
    (alternating X w).trace = 2 * (X*w.prod).trace := by
  rw [insertion_cancellation, ite_eq_right h, Matrix.trace_add, Matrix.trace_mul_comm w.prod X,
    two_mul]

/-- A two-term outer-product description off two rows and columns bounds rank by six. -/
theorem rank_at_most_six {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (a b : ι) (hab : a ≠ b) (u v p q : ι → K)
    (h : ∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b →
      A i j = u i * p j + v i * q j) : A.rank ≤ 6 := by
  let T : Matrix ι ι K := fun i j ↦ A i j - u i * p j - v i * q j
  let rowOutside (i : ι) : K := if i = a ∨ i = b then 0 else 1
  let C : Matrix ι (Fin 6) K := fun i ↦
    ![u i,v i,if i = a then 1 else 0,if i = b then 1 else 0,
      rowOutside i * T i a,rowOutside i * T i b]
  let D : Matrix (Fin 6) ι K := ![p,q,T a,T b,
    fun j ↦ if j = a then 1 else 0,fun j ↦ if j = b then 1 else 0]
  have factor : C * D = A := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases ia : i = a
    · subst i
      simp [Fin.sum_univ_succ, C,D,rowOutside,T,hab]
    by_cases ib : i = b
    · subst i
      simp [Fin.sum_univ_succ, C,D,rowOutside,T,hab.symm]
    by_cases ja : j = a
    · subst j
      simp [Fin.sum_univ_succ, C,D,rowOutside,T,ia,ib,hab]
    by_cases jb : j = b
    · subst j
      simp [Fin.sum_univ_succ, C,D,rowOutside,T,ia,ib,hab.symm]
    simp [Fin.sum_univ_succ, C,D,rowOutside,T,ia,ib,ja,jb,h i j ia ib ja jb]
  rw [← factor]
  exact (Matrix.rank_mul_le_left C D).trans (by simpa using C.rank_le_card_width)

#print axioms insertion_cancellation
#print axioms odd_trace
#print axioms rank_at_most_six

end ReeTitsRigidity
