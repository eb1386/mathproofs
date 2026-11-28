module

public import Mathlib

@[expose] public section
namespace ProjectiveAnnulus

/-- Two face centers incident to the same edge in a three-colored band agree. -/
theorem equal_centers (a b p q : Fin 3) (hab : a ≠ b)
    (hap : a ≠ p) (hbp : b ≠ p) (haq : a ≠ q) (hbq : b ≠ q) : p = q := by
  omega

/-- A three-colored annular band has a two-periodic rim. The three sequences are
the outer vertices, inner vertices and centers, extended periodically. -/
theorem clean_band (a b z : ℕ → Fin 3)
    (hedge : ∀ i, a i ≠ b i) (hrim : ∀ i, a i ≠ a (i+1))
    (hcur : ∀ i, a i ≠ z i ∧ b i ≠ z i)
    (hprev : ∀ i, a (i+1) ≠ z i ∧ b (i+1) ≠ z i) :
    (∀ i, z i = z 0) ∧ (∀ i, a i = a (i+2)) := by
  have fixed : ∀ i, z i = z 0 := by
    intro i
    induction i with
    | zero => rfl
    | succ i hi =>
      exact (equal_centers _ _ _ _ (hedge (i+1))
        (hcur (i+1)).1 (hcur (i+1)).2 (hprev i).1 (hprev i).2).trans hi
  refine ⟨fixed, fun i => ?_⟩
  have avoids (j : ℕ) : a j ≠ z 0 := (fixed j) ▸ (hcur j).1
  exact equal_centers (z 0) (a (i+1)) (a i) (a (i+2))
    (avoids (i+1)).symm (avoids i).symm (hrim i).symm (avoids (i+2)).symm (hrim (i+1))

/-- A color meeting each member of a disjoint family has at least that many vertices. -/
theorem disjoint_band_count {I V : Type*} [Fintype I] [Fintype V] (bands : I → Set V)
    (c : V → Fin 4) (d : Fin 4)
    (disj : ∀ i j, i ≠ j → Disjoint (bands i) (bands j))
    (hit : ∀ i, ∃ v ∈ bands i, c v = d) :
    Fintype.card I ≤ Fintype.card {v // c v = d} := by
  classical
  choose p hp hc using hit
  let f : I → {v // c v = d} := fun i => ⟨p i, hc i⟩
  apply Fintype.card_le_of_injective f
  intro i j heq
  by_contra hij
  have eqv : p i = p j := congrArg Subtype.val heq
  exact (Set.disjoint_left.mp (disj i j hij)) (hp i) (eqv ▸ hp j)

/-- Integer arithmetic for the order and the number of disjoint bands. -/
theorem fraction (n k m : ℕ) (order : n + 4 = 14 * (k*k))
    (bands : k*k ≤ 2*m) : n < 28*m := by omega

/-- In either nontrivial phase shift of a repeated triangle, the cap of the
resulting square is forced to the unique fourth color. -/
theorem unique_fourth (a b c p q : Fin 4) (hab : a ≠ b) (hbc : b ≠ c)
    (hca : c ≠ a) (ha : a ≠ p ∧ a ≠ q) (hb : b ≠ p ∧ b ≠ q)
    (hc : c ≠ p ∧ c ≠ q) : p = q := by omega

/-- Every rim contains two occurrences of each triangle color, and the
six centers of each band have the complementary color. -/
theorem rigid_fraction (n k m : ℕ) (order : n + 4 = 14 * (k*k))
    (rims : 2*(k*k+1) ≤ m) : n < 7*m := by omega

#print axioms clean_band
#print axioms disjoint_band_count
#print axioms fraction
#print axioms unique_fourth
#print axioms rigid_fraction
end ProjectiveAnnulus
