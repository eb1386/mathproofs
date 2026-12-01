module

public import Mathlib

@[expose] public section

namespace DicksonSevenEven

def potential : Fin 13 → ℤ := ![-2,-1,-2,-1,0,-1,0,0,0,0,0,0,0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem digit_step : ∀ (i j : Fin 13) (u v w : Fin 3),
    7 * (u.val : ℤ) + 5 * v.val + w.val + i.val = 1 + 3 * j.val →
      1 + potential j - potential i ≤ (u.val : ℤ) + v.val + w.val := by
  decide

theorem closed_carries {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (c : ι → Fin 13) (u v w : ι → Fin 3)
    (step : ∀ i, 7 * ((u i).val : ℤ) + 5 * (v i).val + (w i).val + (c i).val =
        1 + 3 * (c (next i)).val) :
    (Fintype.card ι : ℤ) ≤ ∑ i, ((u i).val + (v i).val + (w i).val : ℤ) := by
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ ↦ digit_step (c i) (c (next i)) (u i) (v i) (w i) (step i))
  have permuted : (∑ i, potential (c (next i))) = ∑ i, potential (c i) :=
    Equiv.sum_comp next (fun i ↦ potential (c i))
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, permuted] using bound

#print axioms digit_step
#print axioms closed_carries

end DicksonSevenEven
