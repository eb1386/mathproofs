module

public import Mathlib

@[expose] public section

namespace DaoNairCubic

abbrev Vertex := Fin 6
abbrev VertexSet := Finset Vertex

/-- The three disjoint pairs have labels 01, 23 and 45. -/
def hasPair (s : VertexSet) : Prop :=
  (0 ∈ s ∧ 1 ∈ s) ∨ (2 ∈ s ∧ 3 ∈ s) ∨ (4 ∈ s ∧ 5 ∈ s)

instance (s : VertexSet) : Decidable (hasPair s) := by unfold hasPair; infer_instance

def Generator (s : VertexSet) : Prop := s.card = 3 ∧ hasPair s

instance (s : VertexSet) : Decidable (Generator s) := by unfold Generator; infer_instance

def Face (s : VertexSet) : Prop := s.card ≤ 2 ∨ ¬hasPair s

instance (s : VertexSet) : Decidable (Face s) := by unfold Face; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

/-- These are exactly the faces of the Stanley–Reisner complex of the twelve triples. -/
theorem faces_and_generators :
    (Finset.univ.filter Generator).card = 12 ∧
    ∀ s : VertexSet, Face s ↔ ∀ g : VertexSet, Generator g → ¬g ⊆ s := by
  decide

/-- Every variable is supported and satisfies the original exchange test. -/
theorem all_six_good : ∀ x : Vertex,
    (∃ g : VertexSet, Generator g ∧ x ∈ g) ∧
    ∀ g : VertexSet, Generator g → x ∉ g →
      ∃ y ∈ g, Generator (insert x (g.erase y)) := by
  decide

/-- The integral coefficient of the increasingly oriented triangle. -/
def cycle (s : VertexSet) : ℤ :=
  if s.card = 3 ∧ ¬hasPair s then
    (-1) ^ (s.filter (fun v => v.val % 2 = 1)).card
  else 0

/-- Incidence sign for deleting x from the increasing orientation of s ∪ {x}. -/
def boundaryAt (chain : VertexSet → ℤ) (s : VertexSet) : ℤ :=
  ∑ x ∈ Finset.univ \ s,
    (-1) ^ (s.filter (fun v => v < x)).card * chain (insert x s)

/-- The cycle has a unit coefficient, is supported on faces, and has zero boundary.
No face has four vertices, so there is no simplicial 3-chain that could bound it. -/
theorem integral_top_cycle :
    cycle {0, 2, 4} = 1 ∧
    (∀ s : VertexSet, cycle s ≠ 0 → s.card = 3 ∧ Face s) ∧
    (∀ edge : VertexSet, edge.card = 2 → boundaryAt cycle edge = 0) ∧
    ∀ s : VertexSet, Face s → s.card ≤ 3 := by
  decide

#print axioms faces_and_generators
#print axioms all_six_good
#print axioms integral_top_cycle

end DaoNairCubic
