module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic
@[expose] public section

namespace TwoAnchorMoments
open Finset

abbrev Row (C f : ℕ) := Fin (C^2*f)
abbrev Full (C f : ℕ) := Fin C × Fin f

def Grid {R A B : Type*} [Fintype R] [DecidableEq A] [DecidableEq B]
    (X : R → A) (Y : R → B) (u : ℕ) : Prop :=
  ∀ a b, (univ.filter fun r => (X r,Y r) = (a,b)).card = u

structure Design (C f k : ℕ) where
  left : Row C f → Full C f
  right : Row C f → Full C f
  extra : Fin k → Row C f → Fin C
  left_right : Grid left (fun r => (right r).1) 1
  right_left : Grid right (fun r => (left r).1) 1
  extra_left : ∀ i, Grid (extra i) left 1
  extra_right : ∀ i, Grid (extra i) right 1
  coarse_pairs : ∀ i j, i ≠ j → Grid (extra i) (extra j) f

private def hit {A : Type*} [DecidableEq A] (x y : A) : ℤ := if x = y then 1 else 0

private theorem weighted {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {X : R → A} {Y : R → B} {u : ℕ}
    (h : Grid X Y u) (v : A → ℤ) (w : B → ℤ) :
    ∑ r, v (X r)*w (Y r) = (u : ℤ) * (∑ a, v a) * ∑ b, w b := by
  let g := fun r => (X r,Y r)
  let weight := fun y : A × B => v y.1 * w y.2
  calc
    _ = ∑ y : A × B, (u : ℤ) * weight y := by
      change ∑ r, weight (g r) = _
      rw [← sum_fiberwise' univ g weight]
      refine sum_congr rfl ?_
      rintro ⟨a,b⟩ _
      simp only [g, sum_const, h a b, nsmul_eq_mul]
    _ = _ := by
      rw [← mul_sum, Fintype.sum_prod_type]
      simp only [weight, ← mul_sum, ← sum_mul, mul_assoc]

private theorem unique {R A B : Type*} [Fintype R] [DecidableEq A] [DecidableEq B]
    {X : R → A} {Y : R → B} (h : Grid X Y 1) {r s : R}
    (hx : X r = X s) (hy : Y r = Y s) : r = s := by
  obtain ⟨w,_,hw⟩ := card_eq_one_iff_existsUnique.mp (h (X s) (Y s))
  exact (hw r (mem_filter.mpr ⟨mem_univ _,Prod.ext hx hy⟩)).trans
    (hw s (mem_filter.mpr ⟨mem_univ _,rfl⟩)).symm

/-- The integer coincidence inequality after removing the reference row and
the two disjoint sets of rows sharing one of its full anchor levels. -/
theorem residual_integer_bound {C f k : ℕ} (D : Design C f k) (s : Row C f) (j : ℤ) :
    0 ≤ ((f : ℤ)-1)*k*(k-1) - 2*j*(C*(f : ℤ)-1)*k +
      j*(j+1)*((C : ℤ)^2*f-2*C+1) := by
  classical
  let e := fun (i : Fin k) (r : Row C f) => hit (D.extra i r) (D.extra i s)
  let h := fun r => ∑ i, e i r
  let L := fun r => hit (D.left r) (D.left s)
  let B := fun r => hit (D.right r) (D.right s)
  let d := fun r => hit r s
  have ei (i : Fin k) : ∑ r, e i r = (C : ℤ)*f := by
    simpa [e,hit,Full] using weighted (D.extra_left i)
      (fun x => hit x (D.extra i s)) (fun _ => 1)
  have ep (i l : Fin k) : ∑ r, e i r * e l r =
      (if l = i then (C : ℤ)*f-f else 0) + f := by
    by_cases eq : l = i
    · subst l
      have id (r : Row C f) : e i r * e i r = e i r := by
        dsimp [e,hit]
        split <;> norm_num
      simp [id,ei]
    · simpa [e,hit,eq] using weighted (D.coarse_pairs i l (Ne.symm eq))
        (fun x => hit x (D.extra i s)) (fun x => hit x (D.extra l s))
  have h1 : ∑ r, h r = k*((C : ℤ)*f) := by
    simp only [h]
    rw [sum_comm]
    simp [ei]
  have h2 : ∑ r, (h r)^2 = (k : ℤ)*C*f + k*(k-1)*f := by
    calc
      _ = ∑ i, ∑ l, ∑ r, e i r * e l r := by
        simp only [h, sq, sum_mul, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => mul_comm _ _
      _ = _ := by simp [ep,sum_add_distrib]; ring
  have lcard : ∑ r, L r = C := by
    simpa [L,hit] using weighted D.left_right (fun x => hit x (D.left s)) (fun _ => 1)
  have bcard : ∑ r, B r = C := by
    simpa [B,hit] using weighted D.right_left (fun x => hit x (D.right s)) (fun _ => 1)
  have dcard : ∑ r, d r = 1 := by simp [d,hit]
  have pnonneg (x : ℤ) : 0 ≤ (x-j)*(x-j-1) := by
    by_cases hx : x ≤ j
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have point (r : Row C f) :
      (k-j)*(k-j-1)*d r + j*(j+1)*(L r + B r - 2*d r) ≤
      (h r-j)*(h r-j-1) := by
    by_cases rs : r = s
    · subst r
      simp [d,L,B,h,e,hit]
    · have dr : d r = 0 := by simp [d,hit,rs]
      by_cases left : D.left r = D.left s
      · have right : D.right r ≠ D.right s :=
          fun hr => rs (unique D.left_right left (congrArg Prod.fst hr))
        have none (i : Fin k) : D.extra i r ≠ D.extra i s :=
          fun he => rs (unique (D.extra_left i) he left)
        simp [dr,L,B,h,e,hit,left,right,none]
        nlinarith
      · by_cases right : D.right r = D.right s
        · have none (i : Fin k) : D.extra i r ≠ D.extra i s :=
            fun he => rs (unique (D.extra_right i) he right)
          simp [dr,L,B,h,e,hit,left,right,none]
          nlinarith
        · simpa [dr,L,B,hit,left,right] using pnonneg (h r)
  have total := sum_le_sum (s := univ) (fun r _ => point r)
  have expand (r : Row C f) : (h r-j)*(h r-j-1) = (h r)^2-(2*j+1)*h r + j*(j+1) := by ring
  simp only [expand,sum_sub_distrib,sum_add_distrib,← mul_sum,dcard,lcard,bcard,h1,h2,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Row] at total
  push_cast at total
  nlinarith

def restrict {C f k t : ℕ} (D : Design C f k) (keep : Fin t ↪ Fin k) : Design C f t where
  left := D.left
  right := D.right
  extra i := D.extra (keep i)
  left_right := D.left_right
  right_left := D.right_left
  extra_left i := D.extra_left (keep i)
  extra_right i := D.extra_right (keep i)
  coarse_pairs i l hil := D.coarse_pairs (keep i) (keep l) (keep.injective.ne hil)

/-- At two fine levels the deficit below twice the coarse alphabet has
triangular number at least C−1, irrespective of how the anchor splits align. -/
theorem binary_deficit {C k : ℕ} (D : Design C 2 k) (hC : 0 < C) :
    2*((C : ℤ)-1) ≤ (2*(C : ℤ)-k)*(2*(C : ℤ)-k-1) := by
  let s : Row C 2 := ⟨0, by positivity⟩
  have h := residual_integer_bound D s 1
  push_cast at h
  nlinarith

theorem order_eight_no_twelve (D : Design 8 2 12) : False := by
  have h := residual_integer_bound D 0 1
  norm_num at h

theorem order_eight_le_eleven {k : ℕ} (D : Design 8 2 k) : k ≤ 11 := by
  by_contra! too_many
  exact order_eight_no_twelve (restrict D (Fin.castLEEmb (by omega)))

#print axioms residual_integer_bound
#print axioms binary_deficit
#print axioms order_eight_no_twelve
#print axioms order_eight_le_eleven
end TwoAnchorMoments

namespace MorganUddinEight
open TwoAnchorMoments Finset
abbrev Run := Row 8 2

/-- Entries at symbol zero. Each row lists eight columns in each of two layers. -/
def seeds : Nat → Array Nat
  | 0 => #[0, 1, 2, 3, 4, 5, 6, 7, 1, 0, 3, 2, 5, 4, 7, 6]
  | 1 => #[0, 2, 4, 6, 3, 1, 7, 5, 4, 6, 0, 2, 7, 5, 3, 1]
  | 2 => #[0, 3, 6, 5, 7, 4, 1, 2, 5, 6, 3, 0, 2, 1, 4, 7]
  | 3 => #[0, 4, 3, 7, 6, 2, 5, 1, 6, 2, 5, 1, 0, 4, 3, 7]
  | 4 => #[0, 5, 1, 4, 2, 7, 3, 6, 7, 2, 6, 3, 5, 0, 4, 1]
  | 5 => #[0, 6, 7, 1, 5, 3, 2, 4, 2, 4, 5, 3, 7, 1, 0, 6]
  | 6 => #[0, 7, 5, 2, 1, 6, 4, 3, 3, 4, 6, 1, 2, 5, 7, 0]
  | 7 => #[0, 1, 4, 5, 6, 7, 2, 3, 0, 1, 4, 5, 6, 7, 2, 3]
  | 8 => #[0, 3, 7, 4, 1, 2, 6, 5, 0, 3, 7, 4, 1, 2, 6, 5]
  | 9 => #[0, 5, 2, 7, 3, 6, 1, 4, 0, 5, 2, 7, 3, 6, 1, 4]
  | 10 => #[0, 7, 1, 6, 4, 3, 5, 2, 0, 7, 1, 6, 4, 3, 5, 2]
  | _ => #[]
def witness (i : Fin 11) (r : Run) : Fin 8 := Fin.ofNat 8 (r.val % 8 ^^^ (seeds i.val)[r.val/8]!)

/-- Runs are encoded by 64 times the layer plus 8 times the grid row plus the grid column. -/
def axisX (r : Run) : Full 8 2 := (Fin.ofNat 8 (r.val/8), Fin.ofNat 2 (r.val/64))
def axisZ (r : Run) : Full 8 2 := (Fin.ofNat 8 r.val, Fin.ofNat 2 (r.val/64))

/-- The original two-layer formulation: Latin rows and columns in each of the two
squares, with every ordered treatment-symbol pair occurring twice on superposition. -/
def IsCollection {k : ℕ} (D : Fin k → Run → Fin 8) : Prop :=
  (∀ i, Grid (D i) axisX 1 ∧ Grid (D i) axisZ 1) ∧
  ∀ i j, i ≠ j → Grid (D i) (D j) 2

private theorem flip_grid {R A B : Type*} [Fintype R] [DecidableEq A] [DecidableEq B]
    {X : R → A} {Y : R → B} {n : ℕ} (h : Grid X Y n) : Grid Y X n := by
  intro b a
  simpa only [Prod.mk.injEq, and_comm] using h a b

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem axes_grid :
    Grid axisX (fun r => (axisZ r).1) 1 ∧ Grid axisZ (fun r => (axisX r).1) 1 := by
  unfold Grid
  decide +kernel

private theorem witness_latin :
    ∀ i : Fin 11, Grid (witness i) axisX 1 ∧ Grid (witness i) axisZ 1 := by
  unfold Grid
  decide +kernel

private theorem witness_pairs :
    ∀ i j : Fin 11, i < j → Grid (witness i) (witness j) 2 := by
  unfold Grid
  decide +kernel

theorem witness_is_collection : IsCollection witness := by
  refine ⟨witness_latin, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact witness_pairs i j h
  · exact flip_grid (witness_pairs j i h)

def asDesign {k : ℕ} {D : Fin k → Run → Fin 8} (h : IsCollection D) : Design 8 2 k where
  left := axisX
  right := axisZ
  extra := D
  left_right := axes_grid.1
  right_left := axes_grid.2
  extra_left i := (h.1 i).1
  extra_right i := (h.1 i).2
  coarse_pairs := h.2

/-- Exactly eleven pairs of order-eight Latin squares can be orthogonal
on superposition, in the sense of Morgan and Uddin. -/
theorem maximum_orthogonal_collection :
    IsGreatest {k : ℕ | ∃ D : Fin k → Run → Fin 8, IsCollection D} 11 :=
  ⟨⟨witness,witness_is_collection⟩, fun _ ⟨_,h⟩ => order_eight_le_eleven (asDesign h)⟩

/-- The same maximum when two full grid axes can split their coarse labels independently. -/
theorem maximum_two_anchor_count :
    IsGreatest {k : ℕ | Nonempty (Design 8 2 k)} 11 :=
  ⟨⟨asDesign witness_is_collection⟩, fun _ ⟨D⟩ => order_eight_le_eleven D⟩

#print axioms witness_is_collection
#print axioms maximum_orthogonal_collection
#print axioms maximum_two_anchor_count
end MorganUddinEight
