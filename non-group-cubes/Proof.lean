import Mathlib

namespace NonGroup15

abbrev Point := Fin 15

def applyMatrix (matrix v : Nat) : Nat :=
  let part (i : Nat) := if v.testBit i then (matrix >>> (4*i)) % 16 else 0
  part 0 ^^^ part 1 ^^^ part 2 ^^^ part 3

def pencil (x : Nat) : Nat :=
  (if x.testBit 0 then 0x8421 else 0) ^^^ (if x.testBit 1 then 0x3842 else 0) ^^^
  (if x.testBit 2 then 0x125c else 0) ^^^ (if x.testBit 3 then 0x4186 else 0)

def cube (x y z : Point) : Bool :=
  let v := applyMatrix (pencil (x.val+1)) (y.val+1) &&& (z.val+1)
  (v + (v >>> 1) + (v >>> 2) + (v >>> 3)) % 2 == 0

def line (axis : Fin 3) (i j k : Point) : Bool :=
  match axis with
  | 0 => cube k i j
  | 1 => cube i k j
  | 2 => cube i j k

/-- A table satisfies the quadrangle criterion when the first three matching
corners of two rectangles determine the fourth. -/
def Quadrangle {P S : Type*} (L : P → P → S) : Prop :=
  ∀ a b c d e f g h,
    L a c = L e g → L b c = L f g → L a d = L e h → L b d = L f h

theorem groupQuadrangle {G P S : Type*} [Group G] (rows cols : P → G)
    (label : G → S) (inj : Function.Injective label) :
    Quadrangle (fun x y => label (rows x * cols y)) := by
  intro a b c d e f g h hc hr hd
  apply congrArg label
  have hc' := inj hc
  have hr' := inj hr
  have hd' := inj hd
  calc
    rows b * cols d =
      (rows b * cols c) * (rows a * cols c)⁻¹ * (rows a * cols d) := by group
    _ = (rows f * cols g) * (rows e * cols g)⁻¹ * (rows e * cols h) := by
      rw [hr', hc', hd']
    _ = rows f * cols h := by group

theorem transposeQuadrangle {P S : Type*} {L : P → P → S} (q : Quadrangle L) :
    Quadrangle (fun x y => L y x) :=
  fun a b c d e f g h hc hr hd => q c d a b g h e f hc hd hr

theorem no_line_quadrangle (axis : Fin 3) : ¬Quadrangle (line axis) := by
  intro q
  fin_cases axis
  · have bad := q 0 7 7 0 1 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : line 0 7 0 ≠ line 0 0 1) bad
  · have bad := q 0 3 7 8 1 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : line 1 3 8 ≠ line 1 0 1) bad
  · have bad := q 0 5 1 3 1 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : line 2 5 3 ≠ line 2 0 1) bad

/-- Blocks of a symmetric design separate the ordinary products, even after
an arbitrary relabeling of the block indices. -/
theorem labels_injective {P G : Type*} [Fintype P] [DecidableEq G] (blocks : P → Finset G)
    {k lam : ℕ} (distinct : k ≠ lam)
    (degrees : ∀ u, (Finset.univ.filter (fun i => u ∈ blocks i)).card = k)
    (pairs : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun i => u ∈ blocks i ∧ v ∈ blocks i)).card = lam) :
    Function.Injective (fun (u : G) (i : P) => decide (u ∈ blocks i)) := by
  intro u v same
  by_contra ne
  have both : ∀ i, u ∈ blocks i ↔ v ∈ blocks i := by
    intro i
    simpa using congrFun same i
  have h := pairs u v ne
  simp only [← both, and_self] at h
  exact distinct ((degrees u).symm.trans h)

theorem no_presentation {P G : Type*} [Fintype P] [Group G] [DecidableEq G]
    {k lam : ℕ} (distinct : k ≠ lam)
    (L : P → P → P → Bool) (fails : ¬Quadrangle L)
    (rows cols : P → G) (blocks : P → Finset G)
    (degrees : ∀ u, (Finset.univ.filter (fun i => u ∈ blocks i)).card = k)
    (pairs : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun i => u ∈ blocks i ∧ v ∈ blocks i)).card = lam)
    (swap : Bool) :
    ¬∀ i j z, L i j z = decide
      ((if swap then cols j * rows i else rows i * cols j) ∈ blocks z) := by
  intro eqn
  apply fails
  let label := fun (u : G) (i : P) => decide (u ∈ blocks i)
  have inj : Function.Injective label := labels_injective blocks distinct degrees pairs
  cases swap
  · have same : L = fun i j => label (rows i * cols j) := by
      funext i j z
      exact eqn i j z
    rw [same]
    exact groupQuadrangle rows cols label inj
  · have same : L = fun i j => label (cols j * rows i) := by
      funext i j z
      exact eqn i j z
    rw [same]
    exact transposeQuadrangle (groupQuadrangle cols rows label inj)

/-- Every independent coordinate relabeling is absorbed into the blocks and
the two ordinary maps. Swapping the ordinary axes transposes the table. -/
theorem not_a_group_cube {G : Type*} [Group G] [DecidableEq G]
    (rows cols : Point → G) (blocks : Point → Finset G)
    (degrees : ∀ u, (Finset.univ.filter (fun i => u ∈ blocks i)).card = 7)
    (pairs : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun i => u ∈ blocks i ∧ v ∈ blocks i)).card = 3)
    (axis : Fin 3) (swap : Bool) :
    ¬∀ i j k, line axis i j k = decide
      ((if swap then cols j * rows i else rows i * cols j) ∈ blocks k) :=
  no_presentation (by decide : 7 ≠ 3) _ (no_line_quadrangle axis) rows cols blocks
    degrees pairs swap

#print axioms groupQuadrangle
#print axioms no_line_quadrangle
#print axioms not_a_group_cube


end NonGroup15

namespace NonGroup31

abbrev Point := Fin 31

def applyMatrix (matrix v : Nat) : Nat :=
  let part (i : Nat) := if v.testBit i then (matrix >>> (5*i)) % 32 else 0
  part 0 ^^^ part 1 ^^^ part 2 ^^^ part 3 ^^^ part 4

/-- The binary Knuth multiplication in the power basis of X⁵+X²+1. -/
def pencil (x : Nat) : Nat :=
  (if x.testBit 0 then 0x1d1d0c1 else 0) ^^^ (if x.testBit 1 then 0x5a2086 else 0) ^^^
  (if x.testBit 2 then 0xaac114 else 0) ^^^ (if x.testBit 3 then 0x1955683 else 0) ^^^
  (if x.testBit 4 then 0xdca8bd else 0)

def cube (x y z : Point) : Bool :=
  let v := applyMatrix (pencil (x.val+1)) (y.val+1) &&& (z.val+1)
  (v + (v >>> 1) + (v >>> 2) + (v >>> 3) + (v >>> 4)) % 2 == 0

def line (axis : Fin 3) (i j k : Point) : Bool :=
  match axis with
  | 0 => cube k i j
  | 1 => cube i k j
  | 2 => cube i j k

set_option maxHeartbeats 0 in
theorem no_line_quadrangle (axis : Fin 3) : ¬NonGroup15.Quadrangle (line axis) := by
  intro q
  fin_cases axis
  · have bad := q 0 17 7 30 1 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : line 0 17 30 ≠ line 0 0 1) bad
  · have bad := q 0 17 7 30 1 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : line 1 17 30 ≠ line 1 0 1) bad
  · have bad := q 0 17 1 10 1 0 0 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact (by decide +kernel : line 2 17 10 ≠ line 2 0 1) bad

theorem not_a_group_cube {G : Type*} [Group G] [DecidableEq G]
    (rows cols : Point → G) (blocks : Point → Finset G)
    (degrees : ∀ u, (Finset.univ.filter (fun i => u ∈ blocks i)).card = 15)
    (pairs : ∀ u v, u ≠ v →
      (Finset.univ.filter (fun i => u ∈ blocks i ∧ v ∈ blocks i)).card = 7)
    (axis : Fin 3) (swap : Bool) :
    ¬∀ i j k, line axis i j k = decide
      ((if swap then cols j * rows i else rows i * cols j) ∈ blocks k) :=
  NonGroup15.no_presentation (by decide : 15 ≠ 7) _ (no_line_quadrangle axis) rows cols
    blocks degrees pairs swap


#print axioms not_a_group_cube
end NonGroup31

namespace NonGroupSlice

/-- The support of an actual Boolean row. -/
def support {n : ℕ} (row : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun x => row x

/-- The block and pair axioms, stated directly in terms of marked points. -/
def Design {n : ℕ} (a : Fin n → Fin n → Bool) (k lam : ℕ) : Prop :=
  (∀ i, (support (a i)).card = k) ∧
  ∀ i j, i ≠ j → (support (a i) ∩ support (a j)).card = lam

def onePlaneTest {n : ℕ} (a : Fin n → Fin n → Bool) (k lam : ℕ) : Bool :=
  let rows := List.ofFn (fun i => support (a i))
  rows.all (fun r => r.card == k) &&
    decide (rows.Pairwise (fun r s => (r ∩ s).card = lam))

theorem test_sound {n : ℕ} (a : Fin n → Fin n → Bool) (k lam : ℕ)
    (h : onePlaneTest a k lam = true) : Design a k lam := by
  simp only [onePlaneTest, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.pairwise_ofFn] at h
  refine ⟨fun i => h.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩), ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with l|r
  · exact h.2 l
  · simpa [Finset.inter_comm] using h.2 r

end NonGroupSlice

namespace NonGroup15

def plane (axis : Fin 3) (frozen : Point) (transpose : Bool) (i j : Point) : Bool :=
  if transpose then line axis i frozen j else line axis frozen i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem design_axioms (axis : Fin 3) (frozen : Point) (transpose : Bool) :
    NonGroupSlice.Design (plane axis frozen transpose) 7 3 := by
  apply NonGroupSlice.test_sound
  fin_cases axis <;> fin_cases frozen <;> cases transpose <;> decide +kernel

#print axioms design_axioms

end NonGroup15

namespace NonGroup31

def plane (axis : Fin 3) (frozen : Point) (transpose : Bool) (i j : Point) : Bool :=
  if transpose then line axis i frozen j else line axis frozen i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem design_axioms (axis : Fin 3) (frozen : Point) (transpose : Bool) :
    NonGroupSlice.Design (plane axis frozen transpose) 15 7 := by
  apply NonGroupSlice.test_sound
  fin_cases axis <;> fin_cases frozen <;> cases transpose <;> decide +kernel

#print axioms design_axioms

end NonGroup31
