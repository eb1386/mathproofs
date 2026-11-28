import Mathlib

/-! A pair of aligned coordinates in a three-variable difference cube recovers
the group multiplication and the distinguished subset. Fibers may have the
free coordinate on either side of the pair. Reversed pairs are interpreted
in the opposite group. -/

namespace DifferenceCube

variable {G H : Type*} [Group G] [Group H]

/-- Distinct group labels give distinct subsets of the remaining coordinate. -/
def Separates (P : H → H → Prop) : Prop :=
  ∀ u v, (∀ z, P u z ↔ P v z) → u = v

theorem recover_product
    (S : G → G → Prop) (T : H → H → Prop) (sep : Separates T)
    (a b c : G ≃ H)
    (h : ∀ x y z, S (x * y) z ↔ T (a x * b y) (c z)) :
    ∃ f : G ≃* H, (∀ x, a x = a 1 * f x) ∧
                     (∀ y, b y = f y * b 1) := by
  have table (x y : G) : a x * b y = a (x * y) * b 1 := by
    apply sep
    intro u
    obtain ⟨z, rfl⟩ := c.surjective u
    simpa using (h x y z).symm.trans (by simpa using h (x * y) 1 z)
  let e : G ≃ H := a.trans (Equiv.mulLeft (a 1)⁻¹)
  have fa (x : G) : a x = a 1 * e x := by
    change a x = a 1 * ((a 1)⁻¹ * a x)
    simp
  have fb (y : G) : b y = e y * b 1 := by
    apply mul_left_cancel (a := a 1)
    rw [← mul_assoc, ← fa]
    simpa using table 1 y
  have mul (x y : G) : e (x * y) = e x * e y := by
    have eq := table x y
    rw [fa x, fb y, fa (x * y)] at eq
    simpa [mul_assoc] using (mul_right_cancel (b := b 1)
      (show (a 1 * (e x * e y)) * b 1 = (a 1 * e (x * y)) * b 1 by
        simpa [mul_assoc] using eq)).symm
  exact ⟨{ toEquiv := e, map_mul' := mul }, fa, fb⟩

/-- The subset is determined up to two-sided translation. Conjugating by
the right translate turns this into the usual one-sided equivalence. -/
theorem recover_subset
    (D : Set G) (E : Set H) (S : G → G → Prop) (T : H → H → Prop)
    (sep : Separates T) (a b c : G ≃ H)
    (h : ∀ x y z, S (x * y) z ↔ T (a x * b y) (c z))
    (s1 : ∀ x, S x 1 ↔ x ∈ D) (l r : H)
    (t1 : ∀ x, T x (c 1) ↔ l * x * r ∈ E) :
    ∃ (f : G ≃* H) (k : H), ∀ x, x ∈ D ↔ k * f x ∈ E := by
  obtain ⟨f, ha, _⟩ := recover_product S T sep a b c h
  let v := b 1 * r
  let i : H ≃* H := MulAut.conj v⁻¹
  refine ⟨f.trans i, l * a 1 * v, ?_⟩
  intro x
  have eq := (s1 x).symm.trans ((by simpa using h x 1 1 : S x 1 ↔ _).trans (t1 _))
  rw [ha x] at eq
  simpa [i, v, MulAut.conj_apply, mul_assoc] using eq

#print axioms recover_product
#print axioms recover_subset

/-- A nonempty proper difference set with off-diagonal left intersections λ
has no repeated left fibers. The analogous assertion on the right is dual. -/
theorem separates_left_of_difference [DecidableEq H] (E : Finset H) (lam : ℕ)
    (lt : lam < E.card)
    (diff : ∀ g : H, g ≠ 1 → (E.filter (fun t => g * t ∈ E)).card = lam) :
    Separates (fun u z : H => u * z ∈ E) := by
  intro u v same
  by_contra ne
  have ng : v * u⁻¹ ≠ 1 := by
    intro bad
    apply ne
    simpa using (congrArg (fun x => x * u) bad).symm
  have all : E.filter (fun t => v * u⁻¹ * t ∈ E) = E := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    have yes : u * (u⁻¹ * t) ∈ E := by simpa using ht
    simpa [mul_assoc] using (same (u⁻¹ * t)).mp yes
  have count := diff _ ng
  rw [all] at count
  omega

theorem separates_right_of_difference [DecidableEq H] (E : Finset H) (lam : ℕ)
    (lt : lam < E.card)
    (diff : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam) :
    Separates (fun u z : H => z * u ∈ E) := by
  intro u v same
  by_contra ne
  have ng : u⁻¹ * v ≠ 1 := by
    intro bad
    apply ne
    simpa using (congrArg (fun x => u * x) bad).symm
  have all : E.filter (fun t => t * (u⁻¹ * v) ∈ E) = E := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    have yes : (t * u⁻¹) * u ∈ E := by simpa using ht
    simpa [mul_assoc] using (same (t * u⁻¹)).mp yes
  have count := diff _ ng
  rw [all] at count
  omega

/-- Whether the free coordinate precedes the adjacent pair. -/
def line (S : Set G) (first : Bool) (t z : G) : Prop :=
  (if first then z * t else t * z) ∈ S

def EquivalentSets (D : Set G) (E : Set H) : Prop :=
  ∃ (f : G ≃* H) (k : H), ∀ x, x ∈ D ↔ k * f x ∈ E

theorem aligned (D : Set G) (E : Set H) (s t : Bool) (a b c : G ≃ H)
    (sep : Separates (line E t))
    (h : ∀ x y z, line D s (x * y) z ↔ line E t (a x * b y) (c z)) :
    EquivalentSets D E := by
  apply recover_subset D E (line D s) (line E t) sep a b c h
      (by intro x; cases s <;> simp [line]) (if t then c 1 else 1) (if t then 1 else c 1)
  intro x
  cases t <;> simp [line]

/-- The usual ordered three-axis isotopy recovers equivalence of finite
difference sets, here expressed by the actual target intersection condition. -/
theorem isotopic_three [DecidableEq H] (D : Set G) (E : Finset H) (lam : ℕ)
    (lt : lam < E.card)
    (diff : ∀ g : H, g ≠ 1 → (E.filter (fun t => g * t ∈ E)).card = lam)
    (a b c : G ≃ H) (h : ∀ x y z, x * y * z ∈ D ↔ a x * b y * c z ∈ E) :
    EquivalentSets D (E : Set H) :=
  aligned D (E : Set H) false false a b c
    (by simpa [Separates, line] using separates_left_of_difference E lam lt diff)
    (by simpa [line] using h)

#print axioms isotopic_three

def inverseSet (E : Set H) : Set H := {x | x⁻¹ ∈ E}

def inverted (a : G ≃ H) : G ≃ H where
  toFun x := (a x)⁻¹
  invFun x := a.symm x⁻¹
  left_inv x := by simp
  right_inv x := by simp

theorem separates_inverse (E : Set H) (sep : ∀ t, Separates (line E t)) :
    ∀ t, Separates (line (inverseSet E) t) := by
  intro t u v same
  apply inv_injective
  cases t
  · apply sep true
    intro z
    simpa [line, inverseSet] using same z⁻¹
  · apply sep false
    intro z
    simpa [line, inverseSet] using same z⁻¹

inductive AxisOrder where
  | xyz | xzy | yxz | yzx | zxy | zyx

def AxisOrder.word (p : AxisOrder) (x y z : H) : H :=
  match p with
  | .xyz => x * y * z
  | .xzy => x * z * y
  | .yxz => y * x * z
  | .yzx => y * z * x
  | .zxy => z * x * y
  | .zyx => z * y * x

/-- All six orders of the three independently relabeled coordinates. -/
theorem paratopic_three (D : Set G) (E : Set H) (sep : ∀ t, Separates (line E t))
    (a b c : G ≃ H) (p : AxisOrder)
    (h : ∀ x y z, x * y * z ∈ D ↔ p.word (a x) (b y) (c z) ∈ E) :
    EquivalentSets D E ∨ EquivalentSets D (inverseSet E) := by
  have si := separates_inverse E sep
  cases p
  case xyz =>
    left
    apply aligned D E false false a b c (sep false)
    simpa [line, AxisOrder.word] using h
  case xzy =>
    right
    apply aligned D (inverseSet E) true false (inverted b) (inverted c) (inverted a) (si false)
    intro y z x
    simpa [line, AxisOrder.word, inverseSet, inverted, mul_assoc] using h x y z
  case yxz =>
    right
    apply aligned D (inverseSet E) false true (inverted a) (inverted b) (inverted c) (si true)
    intro x y z
    simpa [line, AxisOrder.word, inverseSet, inverted, mul_assoc] using h x y z
  case yzx =>
    left
    apply aligned D E true false b c a (sep false)
    intro y z x
    simpa [line, AxisOrder.word, mul_assoc] using h x y z
  case zxy =>
    left
    apply aligned D E false true a b c (sep true)
    intro x y z
    simpa [line, AxisOrder.word, mul_assoc] using h x y z
  case zyx =>
    right
    apply aligned D (inverseSet E) false false (inverted a) (inverted b) (inverted c) (si false)
    intro x y z
    simpa [line, AxisOrder.word, inverseSet, inverted, mul_assoc] using h x y z

theorem paratopic_three_difference [DecidableEq H] (D : Set G) (E : Finset H) (lam : ℕ)
    (lt : lam < E.card)
    (leftCount : ∀ g : H, g ≠ 1 → (E.filter (fun t => g * t ∈ E)).card = lam)
    (rightCount : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam)
    (a b c : G ≃ H) (p : AxisOrder)
    (h : ∀ x y z, x * y * z ∈ D ↔ p.word (a x) (b y) (c z) ∈ E) :
    EquivalentSets D (E : Set H) ∨ EquivalentSets D (inverseSet (E : Set H)) := by
  apply paratopic_three D (E : Set H) _ a b c p h
  intro t
  cases t
  · simpa [Separates, line] using separates_left_of_difference E lam lt leftCount
  · simpa [Separates, line] using separates_right_of_difference E lam lt rightCount

#print axioms paratopic_three_difference

/-- Arbitrarily many independently relabeled axes. Fixing every variable
after the first three leaves only a constant suffix in the target product. -/
theorem isotopic_all_dimensions [DecidableEq H] (m : ℕ) (D : Set G) (E : Finset H)
    (lam : ℕ) (lt : lam < E.card)
    (diff : ∀ g : H, g ≠ 1 → (E.filter (fun t => g * t ∈ E)).card = lam)
    (a : Fin (m+3) → G ≃ H)
    (h : ∀ v : Fin (m+3) → G,
      (List.ofFn v).prod ∈ D ↔ (List.ofFn (fun i => a i (v i))).prod ∈ E) :
    EquivalentSets D (E : Set H) := by
  let tail := (List.ofFn (fun i : Fin m => a i.succ.succ.succ 1)).prod
  let c := (a (0 : Fin (m+1)).succ.succ).trans (Equiv.mulRight tail)
  apply isotopic_three D E lam lt diff (a 0) (a (0 : Fin (m+2)).succ) c
  intro x y z
  have step := h (Fin.cons x (Fin.cons y (Fin.cons z (fun _ => 1))))
  simpa [List.ofFn_succ, c, tail, mul_assoc] using step

#print axioms isotopic_all_dimensions

private def tag {m : ℕ} : Fin (m+3) → Option (Fin 3) :=
  Fin.cons (some 0) (Fin.cons (some 1) (Fin.cons (some 2) (fun _ => none)))

private def selection {m : ℕ} (v : Fin 3 → G) (i : Fin (m+3)) : G :=
  (tag i).elim 1 v

private def evalGroup {ι : Type*} (w : List ι) (a : ι → G ≃ H) (t : ι → Option (Fin 3))
    (v : Fin 3 → G) : H := (w.map (fun i => a i ((t i).elim 1 v))).prod

private def evalLabels (labels : List (Fin 3 × (G ≃ H))) (v : Fin 3 → G) : H :=
  (labels.map (fun x => x.2 (v x.1))).prod

/-- Freeze the unselected coordinates and absorb their constants into
neighboring coordinate bijections in the original, possibly permuted, word. -/
private theorem compress {ι : Type*} (w : List ι) (a : ι → G ≃ H) (t : ι → Option (Fin 3)) :
    ∃ (b : H) (l : List (Fin 3 × (G ≃ H))),
      l.map Prod.fst = w.filterMap t ∧ ∀ v, evalGroup w a t v = b * evalLabels l v := by
  induction w with
  | nil => exact ⟨1, [], rfl, by simp [evalGroup, evalLabels]⟩
  | cons i w ih =>
    obtain ⟨b, l, tags, vals⟩ := ih
    have step (v : Fin 3 → G) :
        evalGroup (i :: w) a t v = a i ((t i).elim 1 v) * evalGroup w a t v := by
      simp [evalGroup]
    cases ht : t i with
    | none =>
      exact ⟨a i 1 * b, l, by simp [ht, tags], by simp [step, ht, vals, mul_assoc]⟩
    | some j =>
      refine ⟨1, (j, (a i).trans (Equiv.mulRight b)) :: l, by simp [ht, tags], ?_⟩
      intro v
      simp [step, ht, vals, evalLabels, mul_assoc]

omit [Group G] in
private theorem three_labels (l : List (Fin 3 × (G ≃ H))) (off : H)
    (hp : (l.map Prod.fst).Perm [0,1,2]) :
    ∃ (a b c : G ≃ H) (p : AxisOrder), ∀ v : Fin 3 → G,
      off * evalLabels l v = p.word (a (v 0)) (b (v 1)) (c (v 2)) := by
  have size : l.length = 3 := by simpa using hp.length_eq
  have split : ∃ x y z, l = [x,y,z] := ⟨_, _, _, l.eq_getElem_of_length_eq_three size⟩
  obtain ⟨⟨i, a⟩, ⟨j, b⟩, ⟨k, c⟩, rfl⟩ := split
  let a' := a.trans (Equiv.mulLeft off)
  have he (v : Fin 3 → G) :
      off * evalLabels [(i,a),(j,b),(k,c)] v = a' (v i) * b (v j) * c (v k) := by
    simp [a', evalLabels, mul_assoc]
  have hd := hp.nodup_iff.mpr (by decide)
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_true,
    not_or] at hd
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all only [Fin.isValue, not_true_eq_false,
    and_false, false_and] <;> first
    | exact ⟨a', b, c, .xyz, fun _ => rfl⟩
    | exact ⟨a', c, b, .xzy, fun _ => rfl⟩
    | exact ⟨b, a', c, .yxz, fun _ => rfl⟩
    | exact ⟨c, a', b, .yzx, fun _ => rfl⟩
    | exact ⟨b, c, a', .zxy, fun _ => rfl⟩
    | exact ⟨c, b, a', .zyx, fun _ => rfl⟩

/-- Any permutation of all axes is specified by the reordered list of their
indices. The conclusion reconstructs the distinguished subset up to inversion. -/
theorem paratopic_all_dimensions (m : ℕ) (D : Set G) (E : Set H)
    (sep : ∀ t, Separates (line E t)) (a : Fin (m+3) → G ≃ H)
    (w : List (Fin (m+3))) (perm : w.Perm (List.ofFn id))
    (h : ∀ f : Fin (m+3) → G, (List.ofFn f).prod ∈ D ↔
      (w.map (fun i => a i (f i))).prod ∈ E) :
    EquivalentSets D E ∨ EquivalentSets D (inverseSet E) := by
  obtain ⟨off, l, hl, vals⟩ := compress w a tag
  have canonical : (List.ofFn (id : Fin (m+3) → Fin (m+3))).filterMap tag =
      ([0,1,2] : List (Fin 3)) := by
    have rest : (List.ofFn fun i : Fin m => i.succ.succ.succ).filterMap tag = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro i hi
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      simp [tag]
    simp only [List.ofFn_succ, id_eq]
    change 0 :: 1 :: 2 :: (List.ofFn fun i : Fin m => i.succ.succ.succ).filterMap tag = _
    rw [rest]
  have hp : (l.map Prod.fst).Perm [0,1,2] := by
    rw [hl, ← canonical]
    exact perm.filterMap tag
  obtain ⟨a', b', c', p, pv⟩ := three_labels l off hp
  apply paratopic_three D E sep a' b' c' p
  intro x y z
  let v : Fin 3 → G := ![x,y,z]
  have target := (vals v).trans (pv v)
  have main := h (selection v)
  change (List.ofFn (selection v : Fin (m+3) → G)).prod ∈ D ↔ evalGroup w a tag v ∈ E at main
  rw [target] at main
  simpa [List.ofFn_succ, selection, tag, v, mul_assoc] using main

#print axioms paratopic_all_dimensions

theorem paratopic_all_difference [DecidableEq H] (m : ℕ) (D : Set G) (E : Finset H)
    (lam : ℕ) (lt : lam < E.card)
    (leftCount : ∀ g : H, g ≠ 1 → (E.filter (fun t => g * t ∈ E)).card = lam)
    (rightCount : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam)
    (a : Fin (m+3) → G ≃ H) (w : List (Fin (m+3))) (perm : w.Perm (List.ofFn id))
    (h : ∀ f : Fin (m+3) → G, (List.ofFn f).prod ∈ D ↔
      (w.map (fun i => a i (f i))).prod ∈ E) :
    EquivalentSets D (E : Set H) ∨ EquivalentSets D (inverseSet (E : Set H)) := by
  apply paratopic_all_dimensions m D (E : Set H) _ a w perm h
  intro t
  cases t
  · simpa [Separates, line] using separates_left_of_difference E lam lt leftCount
  · simpa [Separates, line] using separates_right_of_difference E lam lt rightCount

#print axioms paratopic_all_difference

/-- In the original left-difference convention, fixing the first entry t
leaves the unique second entry t*g. Nonempty proper sets give λ<k. -/
private theorem original_lt [DecidableEq H] (E : Finset H) (lam : ℕ)
    (inside : E.Nonempty) (outside : ∃ x : H, x ∉ E)
    (count : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam) :
    lam < E.card := by
  obtain ⟨a, ha⟩ := inside
  obtain ⟨b, hb⟩ := outside
  have ng : a⁻¹ * b ≠ 1 := by
    intro h
    have ab := congrArg (fun x => a * x) h
    exact hb (by simpa using (show b = a by simpa using ab) ▸ ha)
  rw [← count _ ng]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (Finset.filter_subset _ _) |>.mpr ⟨a, ha, ?_⟩
  simp [ha, hb]

/-- The square incidence matrix has positive-definite row Gram matrix.
Consequently its columns separate even though only original left differences
were counted. -/
private theorem original_separates [Fintype H] [DecidableEq H] (E : Finset H) (lam : ℕ)
    (lt : lam < E.card)
    (count : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam) :
    ∀ t, Separates (line (E : Set H) t) := by
  classical
  let A : Matrix H H ℚ := Matrix.of fun i z => if z * i ∈ E then 1 else 0
  let v : H → ℚ := fun _ => 1
  let B := Matrix.diagonal (fun _ : H => (E.card : ℚ) - lam)
  have gram : A * A.transpose = B + (lam : ℚ) • Matrix.vecMulVec v (star v) := by
    ext i j
    let h (x : H) : ℚ := if x ∈ E ∧ x * (i⁻¹ * j) ∈ E then 1 else 0
    have reindex : (A * A.transpose) i j = ∑ x, h x := by
      rw [Matrix.mul_apply, ← Equiv.sum_comp (Equiv.mulRight i) h]
      apply Finset.sum_congr rfl
      intro x _
      change (if x * i ∈ E then (1 : ℚ) else 0) * (if x * j ∈ E then 1 else 0) =
        (if x * i ∈ E ∧ x * i * (i⁻¹ * j) ∈ E then 1 else 0)
      by_cases h1 : x * i ∈ E <;> by_cases h2 : x * j ∈ E <;>
        simp [h1, h2, ← mul_assoc]
    have card : (∑ x, h x) = ((E.filter (fun t => t * (i⁻¹ * j) ∈ E)).card : ℚ) := by
      simp only [h, Finset.sum_boole]
      congr 2
      ext z
      simp
    rw [reindex, card]
    by_cases ij : i = j
    · subst j
      simp [B, v, Matrix.vecMulVec_apply]
    · have hn : i⁻¹ * j ≠ 1 := by
        intro h
        exact ij (by simpa using (congrArg (fun x => i * x) h).symm)
      simp [B, v, Matrix.vecMulVec_apply, ij, count _ hn]
  have pd : (A * A.transpose).PosDef := by
    rw [gram]
    exact (Matrix.PosDef.diagonal (fun _ => sub_pos.mpr (by exact_mod_cast lt))).add_posSemidef
      ((Matrix.posSemidef_vecMulVec_self_star v).smul (by positivity : 0 ≤ (lam : ℚ)))
  intro side
  cases side
  · intro u w same
    by_contra ne
    have zero := Matrix.det_zero_of_column_eq (M := A) ne (fun i => by
      change (if u * i ∈ E then (1 : ℚ) else 0) = (if w * i ∈ E then 1 else 0)
      have iff' : u * i ∈ E ↔ w * i ∈ E := same i
      simp only [iff'])
    have nz := pd.det_pos
    simp [Matrix.det_mul, zero] at nz
  · simpa [Separates, line] using separates_right_of_difference E lam lt count

/-- Question 5 from only the original left-difference count. -/
theorem original_isotopy [Fintype H] [DecidableEq H] (m : ℕ) (D : Set G) (E : Finset H)
    (inside : E.Nonempty) (outside : ∃ x : H, x ∉ E) (lam : ℕ)
    (count : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam)
    (a : Fin (m+3) → G ≃ H)
    (h : ∀ v : Fin (m+3) → G,
      (List.ofFn v).prod ∈ D ↔ (List.ofFn (fun i => a i (v i))).prod ∈ E) :
    EquivalentSets D (E : Set H) := by
  let tail := (List.ofFn (fun i : Fin m => a i.succ.succ.succ 1)).prod
  let c := (a (0 : Fin (m+1)).succ.succ).trans (Equiv.mulRight tail)
  apply aligned D (E : Set H) false false (a 0) (a (0 : Fin (m+2)).succ) c
    (original_separates E lam (original_lt E lam inside outside count) count false)
  intro x y z
  simpa [line, List.ofFn_succ, c, tail, mul_assoc] using
    h (Fin.cons x (Fin.cons y (Fin.cons z (fun _ => 1))))

/-- Question 6, including the precise distinguished set, from only the
original left-difference count and a global permutation of all axes. -/
theorem original_paratopy [Fintype H] [DecidableEq H] (m : ℕ) (D : Set G) (E : Finset H)
    (inside : E.Nonempty) (outside : ∃ x : H, x ∉ E) (lam : ℕ)
    (count : ∀ g : H, g ≠ 1 → (E.filter (fun t => t * g ∈ E)).card = lam)
    (a : Fin (m+3) → G ≃ H) (w : List (Fin (m+3))) (perm : w.Perm (List.ofFn id))
    (h : ∀ f : Fin (m+3) → G, (List.ofFn f).prod ∈ D ↔
      (w.map (fun i => a i (f i))).prod ∈ E) :
    EquivalentSets D (E : Set H) ∨ EquivalentSets D (inverseSet (E : Set H)) :=
  paratopic_all_dimensions m D (E : Set H)
    (original_separates E lam (original_lt E lam inside outside count) count) a w perm h

#print axioms original_isotopy
#print axioms original_paratopy

end DifferenceCube
