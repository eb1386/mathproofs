import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

namespace EsperetStehlik

open SimpleGraph

abbrev V := Fin 7

/-- The five branch vertices are 0 through 4. Edge 01 is replaced by 0-5-6-1. -/
def graph : SimpleGraph V := .fromRel fun x y =>
  (x < y ∧ y.val < 5 ∧ (x ≠ 0 ∨ y ≠ 1)) ∨
  (x = 0 ∧ y = 5) ∨ (x = 5 ∧ y = 6) ∨ (x = 1 ∧ y = 6)

instance : DecidableRel graph.Adj := fun _ _ => by unfold graph; infer_instance

abbrev valid (s : Finset V) {k : Nat} (c : V → Fin k) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, graph.Adj x y → c x ≠ c y

theorem colorableOn (s : Finset V) {k : Nat} (c : V → Fin k) (h : valid s c) :
    (graph.induce (s : Set V)).Colorable k :=
  ⟨Coloring.mk (fun x => c x.1) (fun {x y} hxy => h x x.2 y y.2 hxy)⟩

theorem colorsOn (s : Finset V) (h : (graph.induce (s : Set V)).Colorable 2) :
    ∃ c : V → Fin 2, valid s c := by
  obtain ⟨f⟩ := h
  refine ⟨fun x => if hx : x ∈ s then f ⟨x, hx⟩ else 0, ?_⟩
  intro x hx y hy hxy
  simp only [dite_eq_left hx, dite_eq_left hy]
  exact f.valid (show (graph.induce (s : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)

def fourColors : V → Fin 4 := ![0, 0, 1, 2, 3, 1, 2]

theorem chromatic : graph.chromaticNumber = 4 := by
  apply (chromaticNumber_eq_iff_colorable_not_colorable (G := graph) (n := 3)).mpr
  constructor
  · exact ⟨Coloring.mk fourColors (by decide)⟩
  · rintro ⟨f⟩
    have hBound : ∀ c : Fin 4 → Fin 3, ¬ Function.Injective c := by decide
    let pick : Fin 4 → V := ![0, 2, 3, 4]
    have hClique : ∀ i j : Fin 4, i ≠ j → graph.Adj (pick i) (pick j) := by decide
    exact hBound (fun i => f (pick i)) (fun i j eq => by
      by_contra ne
      exact f.valid (hClique i j ne) eq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partition_certificate :
    ∀ s : Finset V, ∃ c : V → Fin 2, valid s c ∨ valid sᶜ c := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem deletion_certificate :
    ∀ s : Finset V, s.card ≤ 2 → ∀ c : V → Fin 2, ¬ valid sᶜ c := by decide

theorem no_small_transversal (s : Finset V) (hs : s.card ≤ 2) :
    ¬ (graph.induce (sᶜ : Finset V)).IsBipartite := by
  intro hb
  obtain ⟨c, hc⟩ := colorsOn sᶜ hb
  exact deletion_certificate s hs c hc

theorem three_deletions : ∃ s : Finset V, s.card = 3 ∧
    (graph.induce (sᶜ : Finset V)).IsBipartite := by
  refine ⟨{2, 3, 4}, by decide, colorableOn _ (k := 2) ![0,1,0,0,0,1,0] ?_⟩
  decide

theorem odd_walk_forbids_bipartite {u : V} (p : graph.Walk u u)
    (ho : Odd p.length) (s : Finset V) (hs : ∀ i ∈ p.support, i ∈ s) :
    ¬ (graph.induce (s : Set V)).IsBipartite := by
  intro h
  have he := isBipartite_iff_forall_walk_even_length.mp h _ (p.induce (s : Set V) hs)
  rw [Walk.length_induce] at he
  exact (Nat.not_even_iff_odd.mpr ho) he

theorem odd_walks_intersect {u v : V} (p : graph.Walk u u) (q : graph.Walk v v)
    (hp : Odd p.length) (hq : Odd q.length) :
    ¬ Disjoint p.support.toFinset q.support.toFinset := by
  intro hd
  obtain ⟨c, hc | hc⟩ := partition_certificate p.support.toFinset
  · exact odd_walk_forbids_bipartite p hp _ (by simp) (colorableOn _ c hc)
  · apply odd_walk_forbids_bipartite q hq _ _ (colorableOn _ c hc)
    intro x hx
    exact Finset.mem_compl.mpr (fun hx' =>
      Finset.disjoint_left.mp hd hx' (List.mem_toFinset.mpr hx))

/-- The extension proposed after the proof of Theorem 1.2.
For integer deletion counts the real bound equals its floor as an upper bound. -/
def ProposedExtension : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), G.chromaticNumber = 4 →
    (∀ {u v} (p : G.Walk u u) (q : G.Walk v v), p.IsCycle → q.IsCycle →
      Odd p.length → Odd q.length → ¬ Disjoint p.support.toFinset q.support.toFinset) →
    ∃ s : Finset (Fin n), (s.card : ℝ) ≤ (1 + Real.sqrt (16*(n:ℝ)-15))/4 ∧
      (G.induce (sᶜ : Finset (Fin n))).IsBipartite

theorem counterexample : ¬ ProposedExtension := by
  intro h
  obtain ⟨s, hsize, hb⟩ := h 7 graph chromatic
    (fun p q _ _ hp hq => odd_walks_intersect p q hp hq)
  have hroot : Real.sqrt 97 < 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlower : 3 ≤ s.card := by
    by_contra! hsmall
    exact no_small_transversal s (by omega) hb
  norm_num at hsize
  have hcast : (3:ℝ) ≤ s.card := by exact_mod_cast hlower
  linarith

#print axioms counterexample
#print axioms three_deletions

end EsperetStehlik
