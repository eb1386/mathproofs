import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! Finite-field coefficient arithmetic and period certificates for the
four-layer binomials. The parity formula and the APN classification are
mathematical inputs to this coefficient calculation. -/

namespace FourLayer

abbrev Exponent := Fin 15
def primitive (j : Exponent) : Prop := j.val.Coprime 15
instance (j : Exponent) : Decidable (primitive j) := inferInstanceAs (Decidable (j.val.Coprime 15))

/-- Coefficients of 1,t,t²,t³ in the quotient by t⁴+t+1. -/
structure Word where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq

def plus (x y : Word) : Word :=
  ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d⟩

def timesT (w : Word) : Word := ⟨w.d, xor w.a w.d, w.b, w.c⟩

def powerWord : ℕ → Word
  | 0 => ⟨true, false, false, false⟩
  | n + 1 => timesT (powerWord n)

def traceWord (n : ℕ) : Word :=
  plus (powerWord n) (plus (powerWord (n * 2)) (plus (powerWord (n * 4)) (powerWord (n * 8))))

def logA (j : Exponent) : Exponent :=
  match j.val with
  | 1 => 7 | 2 => 14 | 4 => 13 | 7 => 12
  | 8 => 11 | 11 => 6 | 13 => 3 | 14 => 9 | _ => 0

def logB (j : Exponent) : Exponent := logA j + 2 * j

/-- Check independently that the two logs encode the two absolute traces
plus the common summand z+1/z at every primitive exponent. -/
theorem wordTables :
    ∀ j : Exponent, primitive j →
      let v := plus (powerWord j.val) (powerWord (15 - j.val))
      powerWord (logA j).val = plus (traceWord j.val) v ∧
      powerWord (logB j).val = plus (traceWord (15 - j.val)) v := by decide +kernel

section Field

variable {K : Type*} [Field K] [CharP K 2]

def bit (v : Bool) : K := if v then 1 else 0
def evalWord (t : K) (w : Word) : K :=
  bit w.a + bit w.b * t + bit w.c * t ^ 2 + bit w.d * t ^ 3

private theorem bit_xor (x y : Bool) : bit (K := K) (xor x y) = bit x + bit y := by
  cases x <;> cases y <;> simp [bit, CharTwo.add_self_eq_zero]

private theorem eval_plus (t : K) (x y : Word) :
    evalWord t (plus x y) = evalWord t x + evalWord t y := by
  simp only [evalWord, plus, bit_xor]
  ring

private theorem eval_next (t : K) (ht : t ^ 4 = t + 1) (w : Word) :
    evalWord t (timesT w) = evalWord t w * t := by
  simp only [evalWord, timesT, bit_xor]
  calc
    _ = bit w.a * t + bit w.b * t ^ 2 + bit w.c * t ^ 3 + bit w.d * (t + 1) := by ring
    _ = _ := by rw [← ht]; ring

private theorem eval_power (t : K) (ht : t ^ 4 = t + 1) (n : ℕ) :
    evalWord t (powerWord n) = t ^ n := by
  induction n with
  | zero => simp [powerWord, evalWord, bit]
  | succ n ih => rw [powerWord, eval_next t ht, ih, pow_succ]

def trace16 (z : K) : K := z + (z ^ 2 + (z ^ 4 + z ^ 8))

private theorem eval_trace (t : K) (ht : t ^ 4 = t + 1) (n : ℕ) :
    evalWord t (traceWord n) = trace16 (t ^ n) := by
  simp only [traceWord, eval_plus, eval_power t ht, trace16, pow_mul]

/-- The concrete bit computation interprets correctly in any binary field
containing this primitive root, including any larger coefficient field. -/
theorem coefficientValues (t : K) (ht : t ^ 4 = t + 1) (h15 : t ^ 15 = 1)
    (j : Exponent) (hj : primitive j) :
    let z := t ^ j.val
    t ^ (logA j).val = trace16 z + (z + z⁻¹) ∧
    t ^ (logB j).val = trace16 z⁻¹ + (z + z⁻¹) := by
  have hinv : t ^ (15 - j.val) = (t ^ j.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel j.isLt.le, h15]
  obtain ⟨ha, hb⟩ := wordTables j hj
  constructor
  · simpa only [eval_plus, eval_power t ht, eval_trace t ht, hinv] using congrArg (evalWord t) ha
  · simpa only [eval_plus, eval_power t ht, eval_trace t ht, hinv] using congrArg (evalWord t) hb

end Field

structure State where
  j : Exponent
  invert : Bool
  a : Exponent
  b : Exponent
  deriving DecidableEq

def initial (j : Exponent) : State := ⟨j, false, 0, 0⟩
def step (f : Exponent) (s : State) : State :=
  ⟨f * s.j, !s.invert, logA s.j - s.a, logB s.j - s.b⟩

def run (f : Exponent) : ℕ → State → State
  | 0, s => s
  | n + 1, s => run f n (step f s)

def period (f : Exponent) : ℕ :=
  match f.val with
  | 1 => 2 | 4 => 10 | 11 | 14 => 30 | 2 | 7 | 8 | 13 => 12 | _ => 0

theorem nonUnitExits :
    ∀ f j : Exponent, primitive j → ¬ primitive f → ¬ primitive (step f (initial j)).j := by
  decide +kernel

theorem returns :
    ∀ f j : Exponent, primitive f → primitive j →
      run f (period f) (initial j) = initial j := by decide +kernel

/-- For unit phases other than 1 there is no shorter period for any input
coefficient pair: the coset changes or a nonidentity scalar multiplies one
coefficient without inverting it. Phase 1 is an involution with possible fixed points. -/
theorem minimal :
    ∀ f j : Exponent, f ≠ 1 → primitive f → primitive j → ∀ r : Fin 30,
      0 < r.val → r.val < period f →
      let s := run f r.val (initial j)
      s.j ≠ j ∨ (s.invert = false ∧ (s.a ≠ 0 ∨ s.b ≠ 0)) := by decide +kernel

section Evaluation

variable {G : Type*} [CommGroup G]

def evalState (p : Exponent → G) (s : State) (a b : G) : G × G :=
  (p s.a * (if s.invert then a⁻¹ else a), p s.b * (if s.invert then b⁻¹ else b))

theorem eval_step (p : Exponent → G)
    (hsub : ∀ i j : Exponent, p (i - j) = p i / p j)
    (f : Exponent) (s : State) (a b : G) :
    evalState p (step f s) a b =
      (p (logA s.j) / (evalState p s a b).1, p (logB s.j) / (evalState p s a b).2) := by
  obtain ⟨j, inv, i, k⟩ := s
  cases inv <;> simp [step, evalState, hsub, div_eq_mul_inv, mul_comm, mul_left_comm]

theorem root_sub (t : G) (ht : t ^ 15 = 1) (i j : Exponent) :
    t ^ (i - j).val = t ^ i.val / t ^ j.val := by
  have powers : (i - j).val + j.val = i.val ∨
      (i - j).val + j.val = 15 + i.val := by
    exact (by decide +kernel : ∀ i j : Exponent, (i - j).val + j.val = i.val ∨
      (i - j).val + j.val = 15 + i.val) i j
  calc
    t ^ (i - j).val = (t ^ (i - j).val * t ^ j.val) / t ^ j.val := by simp
    _ = t ^ i.val / t ^ j.val := by
      rw [← pow_add]
      rcases powers with h | h
      · rw [h]
      · rw [h, pow_add, ht, one_mul]

/-- For the coefficient units the ratio B/A is z². -/
theorem coefficientRatio (t : G) (ht : t ^ 15 = 1) (j : Exponent) :
    t ^ (logB j).val / t ^ (logA j).val = (t ^ j.val) ^ 2 := by
  rw [← root_sub t ht, ← pow_mul]
  have h := (by decide +kernel : ∀ j : Exponent,
    j.val * 2 = (logB j - logA j).val ∨ j.val * 2 = 15 + (logB j - logA j).val) j
  rcases h with h | h
  · rw [h]
  · rw [h, pow_add, ht, one_mul]

end Evaluation

#print axioms wordTables
#print axioms coefficientValues
#print axioms nonUnitExits
#print axioms returns
#print axioms minimal
#print axioms eval_step
#print axioms root_sub
#print axioms coefficientRatio

end FourLayer
