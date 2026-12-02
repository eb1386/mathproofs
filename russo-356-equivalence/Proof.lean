module

public import Mathlib

public section

/-! Four-row product counts are invariants of signed row/column equivalence.
The counting statements apply to any integer matrix. The disjointness check
at the end concerns the supplied integers, whose connection to the eleven
order-356 matrices is checked by the separate enumerations. -/

namespace RussoFourRows

open Finset

variable {R C R' C' : Type*}

/-- The usual Hadamard equivalence operations with arbitrary permutations and
independent signs for every row and every column. Integer units are ±1. -/
@[ext] structure SignedRelabeling (A : Matrix R C ℤ) (B : Matrix R' C' ℤ) where
  rows : R ≃ R'
  cols : C ≃ C'
  rowSign : R → ℤˣ
  colSign : C → ℤˣ
  entries : ∀ i j, B (rows i) (cols j) = (rowSign i : ℤ) * (colSign j : ℤ) * A i j

/-- Sum the columnwise products of the rows in an unordered subset. -/
def productSum [Fintype C] (A : Matrix R C ℤ) (S : Finset R) : ℤ :=
  ∑ j, ∏ i ∈ S, A i j

/-- Each unordered four-element subset of the row indices is counted once. -/
def countFour [Fintype R] [Fintype C] (A : Matrix R C ℤ) (P : ℤ → Prop)
    [DecidablePred P] : ℕ :=
  ((univ.powersetCard 4).filter (fun S => P |productSum A S|)).card

private theorem sign_four (u : ℤˣ) : (u : ℤ)^4 = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num

private theorem sign_abs (u : ℤˣ) : |(u : ℤ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num

variable {A : Matrix R C ℤ} {B : Matrix R' C' ℤ}

/-- Column signs occur four times. The remaining product of row signs is
constant across all columns, so taking absolute values removes it. -/
theorem abs_productSum [Fintype C] [Fintype C']
    (e : SignedRelabeling A B) (S : Finset R) (four : S.card = 4) :
    |productSum B (S.map e.rows.toEmbedding)| = |productSum A S| := by
  have term (j : C) :
      (∏ i ∈ S.map e.rows.toEmbedding, B i (e.cols j)) =
        (∏ i ∈ S, (e.rowSign i : ℤ)) * ∏ i ∈ S, A i j := by
    simp only [Finset.prod_map,Equiv.toEmbedding_apply,e.entries,Finset.prod_mul_distrib,
      Finset.prod_const,four,sign_four,mul_one]
  have sum :
      productSum B (S.map e.rows.toEmbedding) =
        (∏ i ∈ S, (e.rowSign i : ℤ)) * productSum A S := by
    unfold productSum
    rw [← e.cols.sum_comp (fun j => ∏ i ∈ S.map e.rows.toEmbedding, B i j)]
    simp_rw [term]
    rw [Finset.mul_sum]
  rw [sum,abs_mul,Finset.abs_prod]
  simp [sign_abs]

/-- Per-subset membership in any absolute-value bin, including a tail bin,
is preserved in both directions. -/
theorem four_bin_iff [Fintype C] [Fintype C'] (e : SignedRelabeling A B)
    (P : ℤ → Prop) (S : Finset R) (four : S.card = 4) :
    P |productSum A S| ↔ P |productSum B (S.map e.rows.toEmbedding)| := by
  rw [abs_productSum e S four]

/-- Signed row and column equivalence preserves every four-row bin count. -/
theorem countFour_eq [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (e : SignedRelabeling A B) (P : ℤ → Prop) [DecidablePred P] :
    countFour A P = countFour B P := by
  classical
  apply Finset.card_equiv e.rows.finsetCongr
  intro S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and,Equiv.finsetCongr_apply,card_map]
  by_cases four : S.card = 4
  · simp only [four,true_and]
    exact four_bin_iff e P S four
  · simp [four]

/-- Transposition exchanges the row and column transformations. -/
def SignedRelabeling.transpose (e : SignedRelabeling A B) :
    SignedRelabeling A.transpose B.transpose where
  rows := e.cols
  cols := e.rows
  rowSign := e.colSign
  colSign := e.rowSign
  entries := by
    intro i j
    simpa only [Matrix.transpose_apply,mul_comm (e.colSign i : ℤ)] using e.entries j i

/-- Allowing transpose exchanges the two oriented counts, or preserves
both of them. The test works for any choice of absolute-value predicate. -/
theorem counts_up_to_transpose [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (P : ℤ → Prop) [DecidablePred P]
    (h : Nonempty (SignedRelabeling A B) ∨ Nonempty (SignedRelabeling A B.transpose)) :
    (countFour A P = countFour B P ∧ countFour A.transpose P = countFour B.transpose P) ∨
    (countFour A P = countFour B.transpose P ∧ countFour A.transpose P = countFour B P) := by
  rcases h with same|swapped
  · obtain ⟨e⟩ := same
    exact Or.inl ⟨countFour_eq e P,countFour_eq e.transpose P⟩
  · obtain ⟨e⟩ := swapped
    exact Or.inr ⟨countFour_eq e P,countFour_eq e.transpose P⟩

/-- One observed row count suffices to rule out both orientations if it
differs from both the row count and the column count of the other matrix. -/
theorem inequivalent_of_two_mismatches [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (P : ℤ → Prop) [DecidablePred P]
    (rows : countFour A P ≠ countFour B P)
    (cols : countFour A P ≠ countFour B.transpose P) :
    ¬ (Nonempty (SignedRelabeling A B) ∨ Nonempty (SignedRelabeling A B.transpose)) := by
  intro equiv
  rcases counts_up_to_transpose P equiv with h|h
  · exact rows h.1
  · exact cols h.1

/-- Count the four-row subsets in the bin that contain a specified row. -/
def rootCount [Fintype R] [Fintype C] [DecidableEq R] (A : Matrix R C ℤ)
    (P : ℤ → Prop) [DecidablePred P] (i : R) : ℕ :=
  ((univ.powersetCard 4).filter (fun S => i ∈ S ∧ P |productSum A S|)).card

/-- Relabeling sends the signature of a distinguished row to the signature
of its image row. Applying this to the transpose gives column covariance. -/
theorem rootCount_eq [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    [DecidableEq R] [DecidableEq R'] (e : SignedRelabeling A B)
    (P : ℤ → Prop) [DecidablePred P] (i : R) :
    rootCount A P i = rootCount B P (e.rows i) := by
  classical
  apply Finset.card_equiv e.rows.finsetCongr
  intro S
  simp only [mem_filter,mem_powersetCard,subset_univ,true_and,Equiv.finsetCongr_apply,card_map,
    mem_map_equiv,Equiv.symm_apply_apply]
  by_cases four : S.card = 4
  · rw [abs_productSum e S four]
  · simp [four]

/-- If every row and every column is identified by two rooted bin counts, a
signed automorphism fixes their indices. Nonvanishing entries then force
all row and column signs to agree on one global sign. -/
theorem automorphism_rigidity [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    [Nonempty R] [Nonempty C] (e : SignedRelabeling A A)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (rows : Function.Injective fun i => (rootCount A P i,rootCount A Q i))
    (cols : Function.Injective fun j => (rootCount A.transpose P j,rootCount A.transpose Q j))
    (full : ∀ i j, A i j ≠ 0) :
    (∀ i, e.rows i = i) ∧ (∀ j, e.cols j = j) ∧
    ∃ s : ℤˣ, (∀ i, e.rowSign i = s) ∧ (∀ j, e.colSign j = s) := by
  have rfix (i : R) : e.rows i = i :=
    rows (Prod.ext (rootCount_eq e P i).symm (rootCount_eq e Q i).symm)
  have cfix (j : C) : e.cols j = j :=
    cols (Prod.ext (rootCount_eq e.transpose P j).symm (rootCount_eq e.transpose Q j).symm)
  have agree (i : R) (j : C) : e.rowSign i = e.colSign j := by
    have equation := e.entries i j
    rw [rfix,cfix] at equation
    have signs : (1 : ℤ) = (e.rowSign i : ℤ)*(e.colSign j : ℤ) :=
      mul_right_cancel₀ (full i j) (by simpa only [one_mul] using equation)
    rcases Int.units_eq_one_or (e.rowSign i) with h₁|h₁ <;>
      rcases Int.units_eq_one_or (e.colSign j) with h₂|h₂ <;>
      rw [h₁,h₂] at signs ⊢ <;> norm_num at signs
  obtain ⟨i₀⟩ := ‹Nonempty R›
  obtain ⟨j₀⟩ := ‹Nonempty C›
  exact ⟨rfix,cfix,e.rowSign i₀,fun i => (agree i j₀).trans (agree i₀ j₀).symm,
    fun j => (agree i₀ j).symm⟩

/-- Simultaneously changing every row and every column by the same sign
preserves any matrix, with no injectivity or nonzero-entry assumption. -/
def globalSign (A : Matrix R C ℤ) (s : ℤˣ) : SignedRelabeling A A where
  rows := Equiv.refl _
  cols := Equiv.refl _
  rowSign := fun _ => s
  colSign := fun _ => s
  entries := by
    intro i j
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp

/-- When the two signatures are injective, each signed automorphism is
precisely one of the two constant relabelings. -/
theorem automorphism_eq_global [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    [Nonempty R] [Nonempty C] (e : SignedRelabeling A A)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (rows : Function.Injective fun i => (rootCount A P i,rootCount A Q i))
    (cols : Function.Injective fun j => (rootCount A.transpose P j,rootCount A.transpose Q j))
    (full : ∀ i j, A i j ≠ 0) : e = globalSign A 1 ∨ e = globalSign A (-1) := by
  obtain ⟨rf,cf,s,rs,cs⟩ := automorphism_rigidity e P Q rows cols full
  have eq : e = globalSign A s :=
    SignedRelabeling.ext (Equiv.ext rf) (Equiv.ext cf) (funext rs) (funext cs)
  rcases Int.units_eq_one_or s with rfl|rfl
  · exact Or.inl eq
  · exact Or.inr eq

/-- The row, column count pairs transcribed from the independent enumerations,
in Russo's input order. Lean checks that these 22 literal integers are distinct. -/
theorem reported_tail_counts_distinct :
    ([186,188,187,192,280,284,154,153,220,217,230,226,210,207,237,228,
      121,130,167,156,196,200] : List ℕ).Nodup := by decide +kernel

#print axioms abs_productSum
#print axioms four_bin_iff
#print axioms countFour_eq
#print axioms counts_up_to_transpose
#print axioms inequivalent_of_two_mismatches
#print axioms rootCount_eq
#print axioms automorphism_rigidity
#print axioms automorphism_eq_global
#print axioms reported_tail_counts_distinct

/-- A third bin resolves ties for some of the extra representatives. -/
theorem fixed_by_three_bins [Fintype R] [Fintype C] [DecidableEq R]
    (e : SignedRelabeling A A) (P Q S : ℤ → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred S]
    (unique : Function.Injective fun i =>
      (rootCount A P i, rootCount A Q i, rootCount A S i)) :
    ∀ i, e.rows i = i := by
  intro i
  exact unique (Prod.ext (rootCount_eq e P i).symm
    (Prod.ext (rootCount_eq e Q i).symm (rootCount_eq e S i).symm))

#print axioms fixed_by_three_bins

end RussoFourRows

/-! Bordering and deleting one index of a skew sign matrix. Orthogonality
is needed to compute tournament degrees, but the isomorphism and rigidity
arguments below use only the signs and the skew relation off the diagonal. -/

namespace RussoTournament

open RussoFourRows

variable {V W : Type*}

/-- The sign and skew hypotheses on a skew Hadamard matrix. -/
structure SkewSigns (V : Type*) where
  entry : Matrix V V ℤˣ
  diag : ∀ i, entry i i = 1
  opposite : ∀ {i j}, i ≠ j → entry j i = -(entry i j)

def SkewSigns.matrix (H : SkewSigns V) : Matrix V V ℤ := fun i j => H.entry i j

abbrev Remaining (p : V) := {i : V // i ≠ p}

/-- Conjugate the matrix by the diagonal of signs in row p. -/
def normalized (H : SkewSigns V) (p i j : V) : ℤˣ :=
  H.entry p i * H.entry p j * H.entry i j

def Beats (H : SkewSigns V) (p : V) (i j : Remaining p) : Prop :=
  i ≠ j ∧ normalized H p i.val j.val = 1

structure CoreIso (H : SkewSigns V) (p : V) (J : SkewSigns W) (q : W) where
  vertices : Remaining p ≃ Remaining q
  beats_iff : ∀ i j, Beats H p i j ↔ Beats J q (vertices i) (vertices j)

private theorem sign_sq (s : ℤˣ) : s*s = 1 := by
  rcases Int.units_eq_one_or s with rfl|rfl <;> simp

private theorem sign_eq (s t : ℤˣ) (one : s=1 ↔ t=1) : s=t := by
  rcases Int.units_eq_one_or s with hs|hs <;> rcases Int.units_eq_one_or t with ht|ht <;>
    rw [hs,ht] at one ⊢ <;> norm_num at one

private theorem normalized_diag (H : SkewSigns V) (p i : V) : normalized H p i i = 1 := by
  rw [normalized,H.diag,mul_one,sign_sq]

private theorem normalized_border_row (H : SkewSigns V) (p i : V) : normalized H p p i = 1 := by
  rw [normalized,H.diag,one_mul,sign_sq]

private theorem normalized_border_col (H : SkewSigns V) {p i : V} (h : i ≠ p) :
    normalized H p i p = -1 := by
  rw [normalized,H.diag,mul_one,H.opposite h.symm,mul_neg,sign_sq]

variable {H : SkewSigns V} {J : SkewSigns W} {p : V} {q : W}

/-- The original tournament predicate determines every normalized core entry,
including the fixed diagonal. -/
theorem CoreIso.core_entry (e : CoreIso H p J q) (i j : Remaining p) :
    normalized H p i j = normalized J q (e.vertices i) (e.vertices j) := by
  by_cases same : i=j
  · subst j
    rw [normalized_diag,normalized_diag]
  · exact sign_eq _ _ (by simpa [Beats,same] using e.beats_iff i j)

noncomputable def CoreIso.extend (e : CoreIso H p J q) : V ≃ W := by
  classical
  exact (Equiv.optionSubtypeNe p).symm.trans (e.vertices.optionCongr.trans (Equiv.optionSubtypeNe q))

theorem CoreIso.extend_border (e : CoreIso H p J q) : e.extend p = q := by
  classical
  simp [CoreIso.extend]

theorem CoreIso.extend_vertex (e : CoreIso H p J q) (i : Remaining p) :
    e.extend i.val = (e.vertices i).val := by
  classical
  simp [CoreIso.extend,Equiv.optionSubtypeNe_symm_of_ne i.property]

theorem CoreIso.normalized_entry (e : CoreIso H p J q) (i j : V) :
    normalized H p i j = normalized J q (e.extend i) (e.extend j) := by
  by_cases hi : i=p
  · subst i
    rw [e.extend_border,normalized_border_row,normalized_border_row]
  by_cases hj : j=p
  · subst j
    rw [e.extend_border,normalized_border_col H hi,normalized_border_col J]
    exact fun eq => hi (e.extend.injective (eq.trans e.extend_border.symm))
  have eq := e.core_entry ⟨i,hi⟩ ⟨j,hj⟩
  simpa only [← e.extend_vertex] using eq

private theorem undo_switch (a b c d v w : ℤˣ) (h : a*b*v=c*d*w) : w=(a*c)*(b*d)*v := by
  calc
    w = ((c*d)*(c*d))*w := by rw [sign_sq,one_mul]
    _ = (c*d)*(c*d*w) := mul_assoc _ _ _
    _ = (c*d)*(a*b*v) := by rw [← h]
    _ = (a*c)*(b*d)*v := by ac_rfl

/-- A tournament isomorphism extends, including its specified action on the
deleted index, to a signed equivalence of the original integer matrices. -/
noncomputable def CoreIso.signed (e : CoreIso H p J q) : SignedRelabeling H.matrix J.matrix where
  rows := e.extend
  cols := e.extend
  rowSign := fun i => H.entry p i * J.entry q (e.extend i)
  colSign := fun j => H.entry p j * J.entry q (e.extend j)
  entries := by
    intro i j
    have h := undo_switch _ _ _ _ _ _ (e.normalized_entry i j)
    exact congrArg Units.val h

theorem CoreIso.signed_border (e : CoreIso H p J q) : e.signed.rows p = q ∧ e.signed.cols p = q :=
  ⟨e.extend_border,e.extend_border⟩

/-- Inequivalent parent matrices have nonisomorphic tournaments at every
pair of distinguished indices. -/
theorem no_iso_of_inequivalent (h : ¬Nonempty (SignedRelabeling H.matrix J.matrix)) :
    ¬Nonempty (CoreIso H p J q) := fun ⟨e⟩ => h ⟨e.signed⟩

/-- Within a parent matrix whose signed automorphisms fix the row indices,
both the deleted vertex and every remaining vertex are fixed. -/
theorem border_and_vertices_fixed {p q : V} (e : CoreIso H p H q)
    (rigid : ∀ t : SignedRelabeling H.matrix H.matrix, ∀ i, t.rows i=i) :
    p=q ∧ ∀ i : Remaining p, (e.vertices i).val = i.val := by
  exact ⟨(rigid e.signed p).symm.trans e.extend_border,
    fun i => (e.extend_vertex i).symm.trans (rigid e.signed i.val)⟩

/-- Injectivity of two rooted four-row counts is alone sufficient for the
vertex rigidity required by the bordering argument. -/
theorem fixed_of_rooted_counts [Fintype V] [DecidableEq V] {p q : V} (e : CoreIso H p H q)
    (P Q : ℤ → Prop) [DecidablePred P] [DecidablePred Q]
    (rows : Function.Injective fun i => (rootCount H.matrix P i,rootCount H.matrix Q i)) :
    p=q ∧ ∀ i : Remaining p, (e.vertices i).val = i.val :=
  border_and_vertices_fixed e (fun t i =>
    rows (Prod.ext (rootCount_eq t P i).symm (rootCount_eq t Q i).symm))

def SkewSigns.transpose (H : SkewSigns V) : SkewSigns V where
  entry := H.entry.transpose
  diag := H.diag
  opposite := fun h => H.opposite h.symm

/-- At the same distinguished index, transposing the parent reverses every
game of the tournament. -/
theorem transpose_beats_iff (H : SkewSigns V) (p : V) (i j : Remaining p) :
    Beats H.transpose p i j ↔ Beats H p j i := by
  change (i ≠ j ∧ H.entry i p * H.entry j p * H.entry j i = 1) ↔
    (j ≠ i ∧ H.entry p j * H.entry p i * H.entry j i = 1)
  rw [H.opposite i.property.symm,H.opposite j.property.symm,neg_mul_neg,
    mul_comm (H.entry p i) (H.entry p j)]
  exact and_congr_left' ne_comm

#print axioms CoreIso.core_entry
#print axioms CoreIso.signed
#print axioms CoreIso.signed_border
#print axioms no_iso_of_inequivalent
#print axioms border_and_vertices_fixed
#print axioms fixed_of_rooted_counts
#print axioms transpose_beats_iff

end RussoTournament

/-! The six symbols for the upper triangular blocks of the centered array.
Each symbol records a sequence name, its sign, and whether its argument
is x+y or -(x+y). Only distinct block indices occur in the six comparisons. -/

namespace GsFourTemplates

def perms3 : Array (Array Nat) := #[
  #[0,1,2],#[0,2,1],#[1,0,2],
  #[1,2,0],#[2,0,1],#[2,1,0]]
def perms4 : Array (Array Nat) := #[
  #[0,1,2,3],#[0,1,3,2],#[0,2,1,3],#[0,2,3,1],
  #[0,3,1,2],#[0,3,2,1],#[1,0,2,3],#[1,0,3,2],
  #[1,2,0,3],#[1,2,3,0],#[1,3,0,2],#[1,3,2,0],
  #[2,0,1,3],#[2,0,3,1],#[2,1,0,3],#[2,1,3,0],
  #[2,3,0,1],#[2,3,1,0],#[3,0,1,2],#[3,0,2,1],
  #[3,1,0,2],#[3,1,2,0],#[3,2,0,1],#[3,2,1,0]]

def edges : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

def symbol (order : Array Nat) (signs directions i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  let k := (a ^^^ b) - 1
  let negative := ((a == 1 && b == 2) || (a == 2 && b == 3)) ^^
                  (i > j) ^^ signs.testBit k
  let backwards := (a == 0) ^^ directions.testBit k
  4 * order[k]! + 2 * negative.toNat + backwards.toNat

/-- Six orders of the three sequences, eight signs, eight directions. -/
def template (n : Fin 384) : List Nat :=
  edges.map fun (i,j) => symbol perms3[n.val / 64]! (n.val / 8 % 8) (n.val % 8) i j

/-- Start with the deposited array or its B-reversal, optionally transposed.
Transposition followed by the change of all coordinates x to -x toggles
all three off-diagonal signs and all three argument directions. -/
def representative (r : Fin 4) (i j : Nat) : Nat :=
  let transpose := r.val % 2 = 1
  let flip := r.val / 2
  symbol #[0,1,2] (if transpose then 7 else 0)
    (if transpose then 7 ^^^ flip else flip) i j

def relabel (r : Fin 4) (p : Fin 24) (s : Fin 8) : List Nat :=
  let order := perms4[p.val]!
  let neg (i : Nat) := (i != 0) && s.val.testBit (i-1)
  edges.map fun (i,j) =>
    representative r order[i]! order[j]! ^^^ (if neg i != neg j then 2 else 0)

-- One (representative, permutation, sign vector) witness per template.
private def witnesses : Array Nat := #[
  0,384,574,190,515,131,61,445,635,251,325,709,376,760,582,198,
  632,248,326,710,379,763,581,197,3,387,573,189,512,128,62,446,
  638,254,320,704,381,765,579,195,5,389,571,187,518,134,56,440,
  6,390,568,184,517,133,59,443,637,253,323,707,382,766,576,192,
  628,244,369,753,330,714,591,207,9,393,524,140,567,183,50,434,
  10,394,527,143,564,180,49,433,631,247,370,754,329,713,588,204,
  12,396,521,137,562,178,55,439,625,241,372,756,335,719,586,202,
  626,242,375,759,332,716,585,201,15,399,522,138,561,177,52,436,
  657,300,273,684,362,599,746,215,17,556,401,172,490,87,106,471,
  18,559,402,175,489,84,105,468,658,303,274,687,361,596,745,212,
  20,553,404,169,495,82,111,466,660,297,276,681,367,594,751,210,
  663,298,279,682,364,593,748,209,23,554,407,170,492,81,108,465,
  24,547,485,94,408,163,101,478,664,291,357,606,280,675,741,222,
  667,288,358,605,283,672,742,221,27,544,486,93,411,160,102,477,
  669,294,352,603,285,678,736,219,29,550,480,91,413,166,96,475,
  30,549,483,88,414,165,99,472,670,293,355,600,286,677,739,216,
  32,510,416,126,541,67,157,451,645,347,261,731,312,614,696,230,
  646,344,262,728,315,613,699,229,35,509,419,125,542,64,158,448,
  640,350,256,734,317,611,701,227,37,507,421,123,536,70,152,454,
  38,504,422,120,539,69,155,453,643,349,259,733,318,608,702,224,
  650,340,305,623,266,724,689,239,41,503,530,76,425,119,146,460,
  42,500,529,79,426,116,145,463,649,343,306,620,265,727,690,236,
  44,498,535,73,428,114,151,457,655,337,308,618,271,721,692,234,
  652,338,311,617,268,722,695,233,47,497,532,74,431,113,148,458]

private def repFor (n : Fin 384) : Fin 4 :=
  ⟨(witnesses[n.val]! / 192) % 4, Nat.mod_lt _ (by decide)⟩
private def permFor (n : Fin 384) : Fin 24 :=
  ⟨(witnesses[n.val]! / 8) % 24, Nat.mod_lt _ (by decide)⟩
private def signsFor (n : Fin 384) : Fin 8 :=
  ⟨witnesses[n.val]! % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem coverage : ∀ n : Fin 384,
    relabel (repFor n) (permFor n) (signsFor n) = template n := by decide +kernel

theorem every_template_is_represented (n : Fin 384) :
    ∃ (r : Fin 4) (p : Fin 24) (s : Fin 8), relabel r p s = template n :=
  ⟨repFor n,permFor n,signsFor n,coverage n⟩

theorem permutations_valid :
    (perms3.toList.Nodup ∧ perms3.size = 6 ∧ ∀ p ∈ perms3.toList,
      p.size = 3 ∧ p.toList.Nodup ∧ ∀ i ∈ p.toList, i < 3) ∧
    (perms4.toList.Nodup ∧ perms4.size = 24 ∧ ∀ p ∈ perms4.toList,
      p.size = 4 ∧ p.toList.Nodup ∧ ∀ i ∈ p.toList, i < 4) := by decide +kernel

-- Finite inputs from the two profile enumerations. Their derivation from
-- the sign matrices is checked by the separate exact verifier.
theorem reported_class_counts_distinct :
    ([217102731,217096202,217100829,217113092,
      217020316,217033518,217041173,217024258,
      217090523,217097645,217097639,217089874,
      217097027,217093688,217102267,217087540,
      217080709,217093801,217089963,217074269,
      217058406,217055516,217066830,217071275,
      217104254,217101049,217076997,217084251,
      217109407,217085205,217064852,217089837,
      216970589,216993711,217009180,216995017,
      217033793,217038308,217031998,217026007,
      217021787,217049049,217023638,217009236] : List Nat).Nodup := by decide +kernel

#print axioms every_template_is_represented
#print axioms permutations_valid
#print axioms reported_class_counts_distinct

end GsFourTemplates
