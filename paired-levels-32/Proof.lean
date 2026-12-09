module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.FinCases
@[expose] public section

namespace PairedThirtyTwo
open Finset

abbrev Design (m : ℕ) := Fin m → Fin 32 → Fin 4 × Fin 2

def mixed {m} (D : Design m) (i j : Fin m) (r : Fin 32) : Fin 4 × Fin 2 × Fin 4 :=
  ((D i r).1, (D i r).2, (D j r).1)

def Strength {m} (D : Design m) : Prop :=
  ∀ i j, i ≠ j → ∀ x, (univ.filter (fun r => mixed D i j r = x)).card = 1

theorem mixed_injective {m} {D : Design m} (h : Strength D) {i j : Fin m} (hij : i ≠ j) :
    Function.Injective (mixed D i j) := by
  intro a b hab
  obtain ⟨w, _, hw⟩ := card_eq_one_iff_existsUnique.mp (h i j hij (mixed D i j b))
  exact (hw a (mem_filter.mpr ⟨mem_univ _, hab⟩)).trans
    (hw b (mem_filter.mpr ⟨mem_univ _, rfl⟩)).symm

/-- Two rows sharing both coarse entries must differ in the first fine entry. -/
theorem fine_ne {m} {D : Design m} (h : Strength D) {i j : Fin m} (hij : i ≠ j)
    {a b : Fin 32} (hab : a ≠ b) (hi : (D i a).1 = (D i b).1)
    (hj : (D j a).1 = (D j b).1) : (D i a).2 ≠ (D i b).2 := by
  intro e
  exact hab (mixed_injective h hij (by simp only [mixed, hi, e, hj]))

/-- The two ordered grid conditions provide coordinates (a,t,b) on the rows.
In these coordinates the second fine bit is t plus a bit depending on (a,b). -/
theorem anchor_normal_form {m} {D : Design m} (h : Strength D) {i j : Fin m}
    (hij : i ≠ j) :
    ∃ e : Fin 32 ≃ (Fin 4 × Fin 2 × Fin 4), (∀ r, e r = mixed D i j r) ∧
      ∃ s : Fin 4 → Fin 4 → Fin 2, ∀ a t b, (D j (e.symm (a,t,b))).2 = s a b + t := by
  have onto : Function.Surjective (mixed D i j) := by
    intro x
    obtain ⟨r, hr, _⟩ := card_eq_one_iff_existsUnique.mp (h i j hij x)
    exact ⟨r, (mem_filter.mp hr).2⟩
  let e := Equiv.ofBijective (mixed D i j) ⟨mixed_injective h hij, onto⟩
  refine ⟨e, fun _ => rfl, fun a b => (D j (e.symm (a,0,b))).2, ?_⟩
  intro a t b
  let r := fun v : Fin 2 => e.symm (a,v,b)
  have counts (v : Fin 2) : mixed D i j (r v) = (a,v,b) := e.apply_symm_apply _
  have first (v : Fin 2) : (D i (r v)).1 = a := congrArg Prod.fst (counts v)
  have second (v : Fin 2) : (D j (r v)).1 = b := congrArg (fun z => z.2.2) (counts v)
  have distinct : r 0 ≠ r 1 := by
    intro he
    have values := (counts 0).symm.trans ((congrArg (mixed D i j) he).trans (counts 1))
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun z => z.2.1) values)
  have different := fine_ne h hij.symm distinct ((second 0).trans (second 1).symm)
    ((first 0).trans (first 1).symm)
  have toggle : ∀ p q : Fin 2, p ≠ q → q = p + 1 := by decide
  fin_cases t
  · exact (by decide : ∀ p : Fin 2, p = p + 0) _
  · exact toggle _ _ different

/-- Inside a coarse fiber, three different rows cannot share another coarse
coordinate along each of the three pairs. The other coordinate may vary by pair. -/
theorem no_fiber_triangle {m} {D : Design m} (h : Strength D) (i : Fin m)
    {a b c : Fin 32} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (iab : (D i a).1 = (D i b).1) (ibc : (D i b).1 = (D i c).1)
    (edgeAB : ∃ j, i ≠ j ∧ (D j a).1 = (D j b).1)
    (edgeBC : ∃ j, i ≠ j ∧ (D j b).1 = (D j c).1)
    (edgeCA : ∃ j, i ≠ j ∧ (D j c).1 = (D j a).1) : False := by
  obtain ⟨j,hj,x⟩ := edgeAB
  obtain ⟨k,hk,y⟩ := edgeBC
  obtain ⟨l,hl,z⟩ := edgeCA
  have u := fine_ne h hj ab iab x
  have v := fine_ne h hk bc ibc y
  have w := fine_ne h hl ca (iab.trans ibc).symm z
  have binary : ∀ a b c : Fin 2, a ≠ b → b ≠ c → c ≠ a → False := by decide
  exact binary _ _ _ u v w

/-- At most four other rows in a coarse fiber can share an additional coordinate
with its fixed row. They must all lie in the opposite fine half. -/
theorem fiber_degree_le_four {m} {D : Design m} (h : Strength D) {i k : Fin m}
    (hik : i ≠ k) (r : Fin 32) :
    (univ.filter fun x => x ≠ r ∧ (D i x).1 = (D i r).1 ∧
      ∃ j, i ≠ j ∧ (D j x).1 = (D j r).1).card ≤ 4 := by
  classical
  let S := univ.filter fun x => x ≠ r ∧ (D i x).1 = (D i r).1 ∧
    ∃ j, i ≠ j ∧ (D j x).1 = (D j r).1
  have half {x} (hx : x ∈ S) :
      (D i x).1 = (D i r).1 ∧ (D i x).2 ≠ (D i r).2 := by
    obtain ⟨hr, hc, j, hj, hh⟩ := (mem_filter.mp hx).2
    exact ⟨hc, fine_ne h hj hr hc hh⟩
  have other : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
  have inj : (S : Set (Fin 32)).InjOn (fun x => (D k x).1) := by
    intro x hx y hy hxy
    obtain ⟨cx, fx⟩ := half hx
    obtain ⟨cy, fy⟩ := half hy
    apply mixed_injective h hik
    exact Prod.ext (cx.trans cy.symm) (Prod.ext (other _ _ _ fx fy) hxy)
  have le := card_le_card_of_injOn (t := (univ : Finset (Fin 4)))
    (fun x => (D k x).1) (fun _ _ => mem_univ _) inj
  exact le.trans_eq (by decide)

-- In GF(4), the element represented by 2 satisfies X² = X + 1.
def mulFour (s y : ℕ) : ℕ :=
  let xy := if y < 2 then 2*y else (2*(y%2)) ^^^ 3
  match s with
  | 0 => 0
  | 1 => y
  | 2 => xy
  | _ => y ^^^ xy

def exampleDesign (i : Fin 5) (r : Fin 32) : Fin 4 × Fin 2 :=
  let x := r.val / 8
  let y := (r.val / 2) % 4
  let c := if i.val = 4 then y else x ^^^ (mulFour i.val y)
  (⟨c%4, Nat.mod_lt _ (by decide)⟩, ⟨r.val%2, Nat.mod_lt _ (by decide)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem five_factors_fit : Strength exampleDesign := by
  unfold Strength
  decide +kernel

#print axioms mixed_injective
#print axioms fine_ne
#print axioms anchor_normal_form
#print axioms no_fiber_triangle
#print axioms fiber_degree_le_four
#print axioms five_factors_fit
end PairedThirtyTwo

namespace ThirtyTwoMixed

open Finset

abbrev Coarse (m : ℕ) := Fin m → Fin 32 → Fin 4
abbrev Fine (m : ℕ) := Fin m → Fin 32 → Fin 2

/-- All two-column, four-by-four grids contain exactly two rows per cell. -/
def CoarseBalanced {m} (D : Coarse m) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ x y : Fin 4,
    (univ.filter (fun r => D i r = x ∧ D j r = y)).card = 2

/-- This single column's coarse and fine bits give singleton cells against every
other coarse column. Other fine columns play no role in this proposition. -/
def Refines {m} (D : Coarse m) (F : Fine m) (i : Fin m) : Prop :=
  ∀ j : Fin m, i ≠ j → ∀ x : Fin 4, ∀ t : Fin 2, ∀ y : Fin 4,
    (univ.filter (fun r => D i r = x ∧ F i r = t ∧ D j r = y)).card = 1

/-- The scalar product of two five-bit binary vectors. -/
def dot (r mask : ℕ) : ℕ :=
  let z := r &&& mask
  (z + z / 2 + z / 4 + z / 8 + z / 16) % 2

def pair (r p q : ℕ) : Fin 4 := Fin.ofNat 4 (dot r p + 2 * dot r q)

def sevenCoarse (i : Fin 7) (r : Fin 32) : Fin 4 :=
  let rows := #[(8,16), (1,2), (21,26), (29,22), (25,10), (9,18), (14,17)]
  let (p, q) := rows[i.val]!
  pair r.val p q

def sevenFine (i : Fin 7) (r : Fin 32) : Fin 2 :=
  let mask := #[4, 4, 0, 0, 20, 12, 0][i.val]!
  Fin.ofNat 2 (1 + dot r.val mask)

def nineCoarse (i : Fin 9) (r : Fin 32) : Fin 4 :=
  if i.val = 0 then Fin.ofNat 4 ((r.val % 8) / 2)
  else
    let t := i.val - 1
    let xt := if t < 4 then 2*t else (2*t) ^^^ 11
    pair r.val (8 + t) (16 + xt)

def nineFine (_ : Fin 9) (r : Fin 32) : Fin 2 := Fin.ofNat 2 r.val

set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem seven_coarse_balanced : CoarseBalanced sevenCoarse := by
  unfold CoarseBalanced
  decide +kernel

theorem four_refinements_at_seven :
    ∀ i : Fin 7, (i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) → Refines sevenCoarse sevenFine i := by
  unfold Refines
  decide +kernel

theorem nine_coarse_balanced : CoarseBalanced nineCoarse := by
  unfold CoarseBalanced
  decide +kernel

theorem one_refinement_at_nine : Refines nineCoarse nineFine 0 := by
  unfold Refines
  decide +kernel

#print axioms seven_coarse_balanced
#print axioms four_refinements_at_seven
#print axioms nine_coarse_balanced
#print axioms one_refinement_at_nine

end ThirtyTwoMixed
