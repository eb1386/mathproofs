import Mathlib

namespace EightPointAntipodes

abbrev Point := Fin 8
abbrev Block := Finset Point

structure AdditiveTwo (I : Block → Prop) : Prop where
  hereditary : ∀ {s t}, s ⊆ t → I t → I s
  augment : ∀ {s t}, I s → I t → s.card + 2 ≤ t.card →
    ∃ x ∈ t, x ∉ s ∧ I (insert x s)

def Active (I : Block → Prop) (s : Block) : Prop := s.card = 3 ∧ I s ∧ I sᶜ

def Fourth (I : Block → Prop) (s : Block) (x : Point) : Prop :=
  x ∉ s ∧ I (insert x s) ∧ I (insert x s)ᶜ

theorem active_compl_card {I s} (h : Active I s) : sᶜ.card = 5 := by
  rw [Finset.card_compl, h.1]
  decide

theorem fourth_outside {I} (hI : AdditiveTwo I) {s t} (hs : Active I s)
    (ht : Active I t) : ∃ x, Fourth I s x ∧ x ∉ t := by
  obtain ⟨x, hx, hxs, hix⟩ := hI.augment hs.2.1 ht.2.2
    (by rw [hs.1, active_compl_card ht])
  refine ⟨x, ⟨hxs, hix, hI.hereditary ?_ hs.2.2⟩, Finset.mem_compl.mp hx⟩
  exact Finset.compl_subset_compl.mpr (Finset.subset_insert _ _)

theorem fourth_of_disjoint {I} (hI : AdditiveTwo I) {s t} (hs : Active I s)
    (ht : Active I t) (hd : Disjoint s t) {x : Point} (hxs : x ∉ s) (hxt : x ∉ t) :
    Fourth I s x := by
  refine ⟨hxs, hI.hereditary ?_ ht.2.2,
    hI.hereditary (Finset.compl_subset_compl.mpr (Finset.subset_insert _ _)) hs.2.2⟩
  intro y hy
  apply Finset.mem_compl.mpr
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact hxt
  · exact Finset.disjoint_left.mp hd hy

theorem singleton_fourth_absent {I} (hI : AdditiveTwo I) {s t} (hs : Active I s)
    (ht : Active I t) {z : Point} (only : ∀ x, Fourth I s x → x = z) : z ∉ t := by
  obtain ⟨x, hx, hxt⟩ := fourth_outside hI hs ht
  exact (only x hx) ▸ hxt

#print axioms active_compl_card
#print axioms fourth_outside
#print axioms fourth_of_disjoint
#print axioms singleton_fourth_absent

end EightPointAntipodes
