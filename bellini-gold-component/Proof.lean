import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace HermitianFour

open Module
section Dimension
variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

theorem intersection_bound (G S V : Submodule K E) :
    finrank K ↥(G ⊓ S) + finrank K ↥(S ⊓ V) ≤
      finrank K S + finrank K ↥(G ⊓ V) := by
  have hs : (G ⊓ S) ⊔ (S ⊓ V) ≤ S := sup_le inf_le_right inf_le_left
  have hi : (G ⊓ S) ⊓ (S ⊓ V) ≤ G ⊓ V :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add (Submodule.finrank_mono hs) (Submodule.finrank_mono hi)

theorem switch_reduction (G S V : Submodule K E)
    (dim : finrank K S = 10) (neighbor : finrank K ↥(G ⊓ S) = 9)
    (near : 7 ≤ finrank K ↥(S ⊓ V)) (newSpace : finrank K ↥(G ⊓ V) ≤ 6) :
    finrank K ↥(G ⊓ V) = 6 ∧ finrank K ↥(S ⊓ V) = 7 := by
  have := intersection_bound G S V
  omega

variable {I : Type*} (V : I → Submodule K E)

def step (a b : I) : Prop := 7 ≤ finrank K ↥(V a ⊓ V b)

/-- A finite exclusion at the center suffices for paths of arbitrary length. -/
theorem component (dim : ∀ a, finrank K (V a) = 10) (g : I)
    (exclude : ∀ b, 6 ≤ finrank K ↥(V g ⊓ V b) → 9 ≤ finrank K ↥(V g ⊓ V b))
    (x : I) :
    Relation.ReflTransGen (step V) g x ↔ 9 ≤ finrank K ↥(V g ⊓ V x) := by
  constructor
  · intro path
    induction path with
    | refl =>
      rw [inf_idem, dim]
      decide
    | @tail b c _ last ih =>
      apply exclude
      have := intersection_bound (V g) (V b) (V c)
      have hd := dim b
      unfold step at last
      omega
  · intro near
    exact Relation.ReflTransGen.single (show step V g x from le_trans (by decide : 7 ≤ 9) near)

theorem complete_component (dim : ∀ a, finrank K (V a) = 10) (g : I)
    (exclude : ∀ b, 6 ≤ finrank K ↥(V g ⊓ V b) → 9 ≤ finrank K ↥(V g ⊓ V b))
    (x y : I) (hx : Relation.ReflTransGen (step V) g x)
    (hy : Relation.ReflTransGen (step V) g y) :
    8 ≤ finrank K ↥(V x ⊓ V y) := by
  have h₁ := (component V dim g exclude x).mp hx
  have h₂ := (component V dim g exclude y).mp hy
  have hd := dim g
  have h := intersection_bound (V x) (V g) (V y)
  rw [inf_comm (V x) (V g)] at h
  omega
end Dimension

section Projection
variable {X Y : Type*}

theorem exact_intersection [Zero Y] (U G V : Set X) (q : X → Y)
    (uG : U ⊆ G) (uV : U ⊆ V) (ker : ∀ x, q x = 0 ↔ x ∈ G) :
    V ∩ G = U ↔ ∀ x ∈ V, x ∉ U → q x ≠ 0 := by
  constructor
  · intro eq x hx hxu zero
    exact hxu (eq ▸ (show x ∈ V ∩ G from ⟨hx, (ker x).mp zero⟩))
  · intro good
    apply Set.Subset.antisymm
    · intro x hx
      by_contra hu
      exact good x hx.1 hu ((ker x).mpr hx.2)
    · exact fun _ hx => ⟨uV hx, uG hx⟩

theorem unique_hit (killed : Set X) (q : X → Y) :
    killed.Subsingleton ↔ (q '' killed).Subsingleton ∧
      ∀ a, (killed ∩ {x | q x = a}).Subsingleton := by
  constructor
  · intro h
    constructor
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact congrArg q (h hx hy)
    · intro a x hx y hy
      exact h hx.1 hy.1
  · rintro ⟨images,fibers⟩ x hx y hy
    have e : q x = q y := images ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact fibers (q y) ⟨hx,e⟩ ⟨hy,rfl⟩
end Projection

section Lines
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

theorem pair_collision (q : X →+ Y) (x d : X) :
    q x = q (x+d) ↔ q d = 0 := by
  rw [map_add]
  constructor
  · intro h
    exact add_left_cancel (show q x + q d = q x + 0 by rw [← h, add_zero])
  · intro h
    rw [h, add_zero]

theorem line_test (q : X →+ Y) (x y : X) :
    (q x = 0 ∧ q y = 0) ↔ (q x = 0 ∧ q (x+y) = 0) := by
  rw [map_add]
  constructor <;> rintro ⟨h,k⟩ <;> exact ⟨h, by simpa [h] using k⟩
end Lines

theorem orbit_arithmetic :
    15 * 53743987 = 1023 * 788035 ∧
    341 + 8 * 682 + 92 * 1705 + 15713 * 3410 = 53743987 ∧
    1 + 8 + 92 + 15713 = 15814 ∧
    3 * 788035 - 3 * 10795 + 127 = 2331847 ∧
    1 + 341 + 57970 + 1623160 = 1681472 := by decide

#print axioms intersection_bound
#print axioms switch_reduction
#print axioms component
#print axioms complete_component
#print axioms exact_intersection
#print axioms unique_hit
#print axioms pair_collision
#print axioms line_test
#print axioms orbit_arithmetic

end HermitianFour
