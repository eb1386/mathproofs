import Mathlib

namespace CyclicHadamard9215

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

structure Column where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
deriving DecidableEq, Repr

def Column.norm (v : Column) := v.a^2 + v.b^2 + v.c^2 + v.d^2 + v.e^2

def Column.total (v : Column) := v.a + v.b + v.c + v.d + v.e

def alphabet : List ℤ := [-11,-7,-5,-1,1,5,7,11]

def columns : List Column :=
  (alphabet.flatMap fun a => alphabet.flatMap fun b => alphabet.flatMap fun c =>
    alphabet.map fun d => (⟨a,b,c,d,-1-a-b-c-d⟩ : Column)).filter
    (fun v => decide (v.e ∈ alphabet ∧ v.norm ≤ 154))

theorem mem_columns (v : Column) (a : v.a ∈ alphabet) (b : v.b ∈ alphabet)
    (c : v.c ∈ alphabet) (d : v.d ∈ alphabet) (e : v.e ∈ alphabet)
    (s : v.total = -1) (q : v.norm ≤ 154) : v ∈ columns := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨v.a,a,List.mem_flatMap.mpr ⟨v.b,b,
    List.mem_flatMap.mpr ⟨v.c,c,List.mem_map.mpr ⟨v.d,d,?_⟩⟩⟩⟩, by simp [e,q]⟩
  have h : -1-v.a-v.b-v.c-v.d=v.e := by unfold Column.total at s; omega
  cases v
  simp_all

/-- Integer correlation sum for shift (0,1) on the doubled orbits of C5 × C97. -/
def lag0 (u v : Column) : ℤ :=
  2*(19:ℤ)*u.a + 2*(19:ℤ)*u.b + 2*(19:ℤ)*u.c + 2*(19:ℤ)*u.d +
  2*(19:ℤ)*u.e + 23*u.a*u.a + 48*u.a*v.a + 3*u.b*u.b +
  14*u.b*u.c + 14*u.b*u.d + 12*u.b*u.e + 14*u.b*v.b +
  10*u.b*v.c + 16*u.b*v.d + 8*u.b*v.e + 3*u.c*u.c +
  12*u.c*u.d + 14*u.c*u.e + 16*u.c*v.b + 14*u.c*v.c +
  8*u.c*v.d + 10*u.c*v.e + 3*u.d*u.d + 14*u.d*u.e +
  10*u.d*v.b + 8*u.d*v.c + 14*u.d*v.d + 16*u.d*v.e +
  3*u.e*u.e + 8*u.e*v.b + 16*u.e*v.c + 10*u.e*v.d +
  14*u.e*v.e + 24*v.a*v.a + 8*v.b*v.b + 10*v.b*v.c +
  10*v.b*v.d + 12*v.b*v.e + 8*v.c*v.c + 12*v.c*v.d +
  10*v.c*v.e + 8*v.d*v.d + 10*v.d*v.e + 8*v.e*v.e

/-- Integer correlation sum for shift (1,1) on the doubled orbits of C5 × C97. -/
def lag1 (u v : Column) : ℤ :=
  2*(19:ℤ)*u.a + 2*(19:ℤ)*u.b + 2*(19:ℤ)*u.c + 2*(19:ℤ)*u.d +
  2*(19:ℤ)*u.e + 9*u.a*u.b + 14*u.a*u.c + 14*u.a*u.d +
  9*u.a*u.e + 11*u.a*v.b + 13*u.a*v.c + 13*u.a*v.d +
  11*u.a*v.e + 7*u.b*u.b + 11*u.b*u.c + 5*u.b*u.d +
  7*u.b*u.e + 14*u.b*v.a + 6*u.b*v.b + 8*u.b*v.c +
  8*u.b*v.d + 12*u.b*v.e + 3*u.c*u.c + 10*u.c*u.d +
  5*u.c*u.e + 10*u.c*v.a + 8*u.c*v.b + 11*u.c*v.c +
  8*u.c*v.d + 11*u.c*v.e + 3*u.d*u.d + 11*u.d*u.e +
  10*u.d*v.a + 11*u.d*v.b + 8*u.d*v.c + 11*u.d*v.d +
  8*u.d*v.e + 7*u.e*u.e + 14*u.e*v.a + 12*u.e*v.b +
  8*u.e*v.c + 8*u.e*v.d + 6*u.e*v.e + 13*v.a*v.b +
  11*v.a*v.c + 11*v.a*v.d + 13*v.a*v.e + 4*v.b*v.b +
  8*v.b*v.c + 11*v.b*v.d + 8*v.b*v.e + 4*v.c*v.c +
  10*v.c*v.d + 11*v.c*v.e + 4*v.d*v.d + 8*v.d*v.e +
  4*v.e*v.e

private def compatible (u v : Column) : Bool :=
  decide (u.a+v.a = -2) && decide (u.norm+v.norm=154) &&
  decide (lag0 u v = -19) && decide (lag1 u v = -19)

private theorem certificate : columns.all (fun u => columns.all (fun v => !compatible u v)) = true := by
  decide +kernel

/-- Exhaustion of the projected moment and two exact correlation equations. -/
theorem no_compatible_pair (u v : Column) (hu : u ∈ columns) (hv : v ∈ columns)
    (center : u.a+v.a = -2) (energy : u.norm+v.norm=154)
    (first : lag0 u v = -19) (second : lag1 u v = -19) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp certificate u hu) v hv
  simp [compatible,center,energy,first,second] at h

#print axioms no_compatible_pair

end CyclicHadamard9215
