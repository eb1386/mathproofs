module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Tactic
@[expose] public section

namespace CompleteLatinLayer
open Finset

/-- The successor graph of a fixed treatment has no clique larger than the
number of colors in any proper coloring. -/
theorem successor_color_bound {V : Type*} {k c : ℕ} (adj : V → V → Prop)
    (color : V → Fin c) (valid : ∀ x y, adj x y → color x ≠ color y)
    (clique : Fin k → V) (edges : ∀ i j, i ≠ j → adj (clique i) (clique j)) :
    k ≤ c := by
  have inj : Function.Injective (color ∘ clique) := by
    intro i j eq
    by_contra ne
    exact valid _ _ (edges _ _ ne) eq
  simpa using Fintype.card_le_of_injective _ inj

private theorem two_others {q : ℕ} (F : Fin q → Fin q)
    (cap : ∀ b, (univ.filter fun u => F u = b).card ≤ 2)
    {x y z : Fin q} (xy : x ≠ y) (xz : x ≠ z)
    (ey : F y = F x) (ez : F z = F x) : y = z := by
  by_contra yz
  have sub : ({x,y,z} : Finset (Fin q)) ⊆ univ.filter (fun u => F u = F x) := by
    intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp_all
  have h := (card_le_card sub).trans (cap (F x))
  simp [xy,xz,yz] at h

/-- A transversal with k+1 points, covered pairwise by k parallel classes
with line size at most two, meets every line in zero or two points. -/
theorem zero_or_two {k : ℕ} (tag : Fin k → Fin (k+1) → Fin (k+1))
    (covers : ∀ x y, x ≠ y → ∃ i, tag i y = tag i x)
    (cap : ∀ i b, (univ.filter fun u => tag i u = b).card ≤ 2)
    (i : Fin k) (b : Fin (k+1)) :
    (univ.filter fun u => tag i u = b).card = 0 ∨
      (univ.filter fun u => tag i u = b).card = 2 := by
  classical
  by_contra! bad
  have one : (univ.filter fun u => tag i u = b).card = 1 := by
    have := cap i b
    omega
  obtain ⟨x, hx, unique⟩ := card_eq_one_iff_existsUnique.mp one
  choose which hit using fun y : Fin k => covers x (x.succAbove y) (x.ne_succAbove y)
  have inj : Function.Injective which := by
    intro u v eq
    apply Fin.succAbove_right_injective (p := x)
    exact two_others (tag (which u)) (cap (which u)) (x.ne_succAbove u)
      (x.ne_succAbove v) (hit u) (by simpa only [eq] using hit v)
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj i
  have hx' := (mem_filter.mp hx).2
  have hy := hit v
  rw [hv, hx'] at hy
  exact x.succAbove_ne v (unique _ (mem_filter.mpr ⟨mem_univ _,hy⟩))

theorem even_of_covered_transversal {k : ℕ} (tag : Fin k → Fin (k+1) → Fin (k+1))
    (covers : ∀ x y, x ≠ y → ∃ i, tag i y = tag i x)
    (cap : ∀ i b, (univ.filter fun u => tag i u = b).card ≤ 2)
    (i : Fin k) : 2 ∣ k+1 := by
  let f := tag i
  have each (b : Fin (k+1)) : 2 ∣ (univ.filter fun u => f u = b).card := by
    rcases zero_or_two tag covers cap i b with h | h <;> simp [f,h]
  have total := Finset.dvd_sum (s := univ) (fun b _ => each b)
  have hz := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin (k+1))) univ f
  rw [hz] at total
  simpa using total

/-- A complete set of k MOLS of side k+1 covers every pair of different
cells on a transversal. Latin rows are encoded as permutations of z. -/
theorem complete_seed_covers {k : ℕ}
    (L : Fin k → Fin (k+1) → Equiv.Perm (Fin (k+1)))
    (column : ∀ i z, Function.Injective (fun x => L i x z))
    (orthog : ∀ i j, i ≠ j → ∀ x z y w,
      L i x z = L i y w → L j x z = L j y w → x = y)
    (F : Equiv.Perm (Fin (k+1))) (x y : Fin (k+1)) (hxy : x ≠ y) :
    ∃ i, L i y (F y) = L i x (F x) := by
  classical
  let m (i : Fin k) := (L i y).symm (L i x (F x))
  have hit (i : Fin k) : L i y (m i) = L i x (F x) := (L i y).apply_symm_apply _
  have no (i : Fin k) : m i ≠ F x := by
    intro h
    exact hxy ((column i (F x)) (by simpa [h] using (hit i).symm))
  choose idx hi using fun i => Fin.exists_succAbove_eq (no i)
  have inj : Function.Injective idx := by
    intro i j h
    by_contra ij
    have same : m i = m j := by rw [← hi i, ← hi j, h]
    exact hxy (orthog i j ij x (F x) y (m i) (hit i).symm
      (by simpa only [same] using (hit j).symm))
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq (show F y ≠ F x from F.injective.ne hxy.symm)
  obtain ⟨i,hi'⟩ := Finite.surjective_of_injective inj v
  have eq : m i = F y := by rw [← hi i, hi', hv]
  exact ⟨i, by simpa only [eq] using hit i⟩

/-- If every pair of existing Latin squares is orthogonal on this one
layer, even order is necessary for one additional two-layer treatment. -/
theorem complete_first_layer_requires_even {k : ℕ} (hk : 0 < k)
    (L : Fin k → Fin (k+1) → Equiv.Perm (Fin (k+1)))
    (column : ∀ i z, Function.Injective (fun x => L i x z))
    (orthog : ∀ i j, i ≠ j → ∀ x z y w,
      L i x z = L i y w → L j x z = L j y w → x = y)
    (symbolGraph : Equiv.Perm (Fin (k+1)))
    (cap : ∀ i b, (univ.filter fun u => L i u (symbolGraph u) = b).card ≤ 2) :
    2 ∣ k+1 :=
  even_of_covered_transversal (fun i u => L i u (symbolGraph u))
    (complete_seed_covers L column orthog symbolGraph) cap ⟨0,hk⟩

#print axioms successor_color_bound
#print axioms zero_or_two
#print axioms complete_first_layer_requires_even
end CompleteLatinLayer
