module

public import Mathlib

@[expose] public section

namespace FicarraAlternating

variable {V : Type*} [DecidableEq V]

/-- The indicator at one endpoint of a single edge copy. -/
def point (a x : V) : ℤ := if x = a then 1 else 0

/-- Degree, with multiplicity, in an arbitrary list of edge copies. -/
def degree (l : List (V × V)) (x : V) : ℤ :=
  match l with
  | [] => 0
  | e :: es => point e.1 x + point e.2 x + degree es x

def Valid (E : V → V → Prop) (l : List (V × V)) : Prop :=
  ∀ e ∈ l, E e.1 e.2

theorem degree_nonneg (l : List (V × V)) (x : V) : 0 ≤ degree l x := by
  induction l with
  | nil => simp [degree]
  | cons e l ih => simp only [degree, point]; split <;> split <;> omega

theorem degree_append (l r : List (V × V)) (x : V) :
    degree (l ++ r) x = degree l x + degree r x := by
  induction l with
  | nil => simp [degree]
  | cons e l ih => simp [degree, ih]; omega

/-- Remove one incident copy at a positive-degree vertex, allowing either orientation. -/
theorem split_edge (E : V → V → Prop) (symm : forall {u v}, E u v -> E v u)
    (l : List (V × V)) (ok : Valid E l) (x : V) (pos : 0 < degree l x) :
    ∃ y rest, E x y ∧ Valid E rest ∧ rest.length + 1 = l.length ∧
      ∀ w, degree l w = point x w + point y w + degree rest w := by
  induction l with
  | nil => simp [degree] at pos
  | cons e l ih =>
    rcases e with ⟨u,v⟩
    have good : E u v := ok (u,v) (by simp)
    have tail : Valid E l := fun f hf => ok f (by simp [hf])
    by_cases hu : x = u
    · subst u
      exact ⟨v,l,good,tail,rfl,fun _ => rfl⟩
    by_cases hv : x = v
    · subst v
      exact ⟨u,l,symm good,tail,rfl,fun w => by simp only [degree]; omega⟩
    have hpos : 0 < degree l x := by simpa [degree,point,hu,hv] using pos
    obtain ⟨y,rest,he,hr,hl,hd⟩ := ih tail hpos
    refine ⟨y,(u,v)::rest,he,?_,by simp [hl],?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact good
      · exact hr f h
    · intro w
      simp only [degree]
      rw [hd w]
      omega

/-- One exchange obtained by switching along an alternating trail. In the second
case the returned list is short by one real edge. The endpoints may coincide. -/
def Outcome (E : V → V → Prop) (A gap : V → ℤ) (k : ℤ) (i : V) : Prop :=
  ∃ l : List (V × V), Valid E l ∧ ∃ t,
    (gap t < 0 ∧ (l.length : ℤ) = k ∧
      ∀ w, degree l w = A w - point i w + point t w) ∨
    (0 < gap t ∧ (l.length : ℤ) = k - 1 ∧
      ∀ w, degree l w = A w - point i w - point t w)

private theorem walk (E : V → V → Prop) (symm : forall {u v}, E u v -> E v u)
    (A gap : V → ℤ) (k : ℤ) (i : V) (start : 0 < gap i)
    (r b added : List (V × V)) (vr : Valid E r) (vb : Valid E b)
    (va : Valid E added) (t : V) (even : Bool)
    (net : ∀ w, degree r w - degree b w = gap w - point i w +
      (if even then point t w else -point t w))
    (cur : ∀ w, degree r w + degree added w = A w - point i w +
      (if even then point t w else -point t w))
    (len : (r.length : ℤ) + added.length = k - (if even then 0 else 1)) :
    Outcome E A gap k i := by
  have ready : Valid E (r ++ added) := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact vr e h
    · exact va e h
  cases even with
  | true =>
    simp only [ite_true] at net cur len
    by_cases stop : gap t < 0
    · exact ⟨r ++ added, ready, t, Or.inl ⟨stop, by simpa using len,
        fun w => by simpa [degree_append] using cur w⟩⟩
    have pos : 0 < degree r t := by
      have h := net t
      have hn := degree_nonneg b t
      by_cases ht : t = i
      · subst t; simp [point] at h; omega
      · simp [point,ht] at h; omega
    obtain ⟨y,rest,_,valid,short,hd⟩ := split_edge E symm r vr t pos
    apply walk E symm A gap k i start rest b added valid vb va y false
    · intro w
      have h := net w
      rw [hd w] at h
      simp only [Bool.false_eq_true, ite_false]
      omega
    · intro w
      have h := cur w
      rw [hd w] at h
      simp only [Bool.false_eq_true, ite_false]
      omega
    · simp; omega
  | false =>
    simp only [Bool.false_eq_true, ite_false] at net cur len
    by_cases stop : 0 < gap t
    · exact ⟨r ++ added, ready, t, Or.inr ⟨stop, by simpa using len,
        fun w => by rw [degree_append]; have := cur w; omega⟩⟩
    have pos : 0 < degree b t := by
      have h := net t
      have hn := degree_nonneg r t
      by_cases ht : t = i
      · subst t; omega
      · simp [point,ht] at h; omega
    obtain ⟨y,rest,edge,valid,short,hd⟩ := split_edge E symm b vb t pos
    have vc : Valid E ((t,y)::added) := by
      intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · exact edge
      · exact va f h
    apply walk E symm A gap k i start r rest ((t,y)::added) vr valid vc y true
    · intro w
      have h := net w
      rw [hd w] at h
      simp only [ite_true]
      omega
    · intro w
      have h := cur w
      simp only [ite_true,degree]
      omega
    · simp; omega
termination_by r.length + b.length
decreasing_by all_goals omega

/-- Switch two same-size edge lists from any red-surplus vertex. Opposite endpoint
colors preserve the size. Equal endpoint colors cost one edge. No simplicity or
regularity of the colored multigraph is assumed. -/
theorem alternating_switch (E : V → V → Prop) (symm : forall {u v}, E u v -> E v u)
    (r b : List (V × V)) (vr : Valid E r) (vb : Valid E b)
    (i : V) (start : degree b i < degree r i) :
    Outcome E (degree r) (fun w => degree r w - degree b w) r.length i := by
  apply walk E symm (degree r) (fun w => degree r w - degree b w) r.length i
      (by omega) r b [] vr vb (by simp [Valid]) i true
  · intro w; simp
  · intro w; simp [degree]
  · simp

#print axioms alternating_switch

end FicarraAlternating

namespace FicarraCapacity
open FicarraAlternating
variable {V : Type*} [DecidableEq V]

def allowed (E : V → V → Prop) : Option V → Option V → Prop
  | some u, some v => u ≠ v ∧ E u v
  | none, none => False
  | _, _ => True

def realEdge : Option V → Option V → ℤ
  | some _, some _ => 1
  | _, _ => 0

def realCount : List (Option V × Option V) → ℤ
  | [] => 0
  | (u,v) :: rest => realEdge u v + realCount rest

theorem count_balance (E : V → V → Prop) (l : List (Option V × Option V))
    (ok : Valid (allowed E) l) : realCount l + degree l none = l.length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    have he := ok (u,v) (by simp)
    have h := ih (fun f hf => ok f (by simp [hf]))
    cases u <;> cases v <;> simp_all [realCount,realEdge,degree,point,allowed] <;> omega

private theorem endpoint_bound (E : V → V → Prop) (z : V) (u v : Option V)
    (ok : allowed E u v) (hu : (u,v) ≠ (some z,none)) (hv : (u,v) ≠ (none,some z)) :
    point u (some z) + point v (some z) ≤ realEdge u v := by
  cases u <;> cases v <;> simp_all [point,allowed,realEdge] <;> split_ifs <;> simp_all

private theorem bound_without_singleton (E : V → V → Prop) (z : V)
    (l : List (Option V × Option V)) (ok : Valid (allowed E) l)
    (hl : (some z,none) ∉ l) (hr : (none,some z) ∉ l) :
    degree l (some z) ≤ realCount l := by
  induction l with
  | nil => change (0 : ℤ) ≤ 0; omega
  | cons e l ih =>
    obtain ⟨u,v⟩ := e
    have h := ih (fun f hf => ok f (by simp [hf]))
      (fun hm => hl (List.mem_cons_of_mem _ hm)) (fun hm => hr (List.mem_cons_of_mem _ hm))
    have b := endpoint_bound E z u v (ok (u,v) (by simp))
      (fun eq => hl (eq ▸ List.mem_cons_self ..)) (fun eq => hr (eq ▸ List.mem_cons_self ..))
    simp only [degree,realCount]
    omega

/-- Overflow above a capacity at least the number of real edges exposes
a singleton that can be moved to any other coordinate. Both counts are invariant. -/
theorem repair_overflow (E : V → V → Prop) (l : List (Option V × Option V))
    (ok : Valid (allowed E) l) (z h : V) (cap : ℤ) (hc : realCount l ≤ cap)
    (overflow : cap < degree l (some z)) :
    ∃ l', Valid (allowed E) l' ∧ l'.length = l.length ∧ realCount l' = realCount l ∧
      degree l' none = degree l none ∧
      ∀ w, degree l' w = degree l w - point (some z) w + point (some h) w := by
  have hit : (some z,none) ∈ l ∨ (none,some z) ∈ l := by
    by_contra! miss
    have low := bound_without_singleton E z l ok miss.1 miss.2
    omega
  let old : Option V × Option V := if (some z,none) ∈ l then (some z,none) else (none,some z)
  have hold : old ∈ l := by dsimp [old]; split <;> tauto
  have oldDegree : ∀ w, point old.1 w + point old.2 w = point none w + point (some z) w := by
    intro w
    dsimp [old]
    split
    · dsimp; omega
    · rfl
  obtain ⟨left,right,heq⟩ := List.mem_iff_append.mp hold
  have validRest : Valid (allowed E) (left ++ right) := by
    intro e he
    apply ok e
    rw [heq]
    rcases List.mem_append.mp he with hleft | hright
    · exact List.mem_append_left _ hleft
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hright)
  let out := (none,some h) :: (left ++ right)
  have outValid : Valid (allowed E) out := by
    intro e he
    rcases List.mem_cons.mp he with rfl|ht
    · trivial
    · exact validRest e ht
  have outLen : out.length = l.length := by rw [heq]; simp [out]; omega
  have outDegree : ∀ w, degree out w = degree l w - point (some z) w + point (some h) w := by
    intro w
    have hd := oldDegree w
    rw [heq]
    simp only [out,degree,degree_append]
    omega
  have sameStar : degree out none = degree l none := by simpa [point] using outDegree none
  have c1 := count_balance E out outValid
  have c2 := count_balance E l ok
  exact ⟨out,outValid,outLen,by omega,sameStar,outDegree⟩

#print axioms count_balance
#print axioms repair_overflow
end FicarraCapacity

namespace FicarraGraphExchange

open FicarraAlternating FicarraCapacity

variable {V : Type*} [LinearOrder V]

/-- Prescribed numbers of genuine edges and singletons, and individual upper bounds. -/
def Feasible (E : V → V → Prop) (k tokens : ℕ) (cap a : V → ℤ) : Prop :=
  ∃ r, Valid (allowed E) r ∧ realCount r = k ∧ degree r none = tokens ∧
    (∀ x, degree r (some x) = a x) ∧ ∀ x, a x ≤ cap x

omit [LinearOrder V] in
private theorem cone_symm (E : V → V → Prop) (symm : ∀ {u v}, E u v → E v u)
    {u v} (edge : allowed E u v) : allowed E v u := by
  cases u <;> cases v <;> simp_all [allowed, ne_comm]

private theorem exchange_from_list (E : V → V → Prop) (k tokens : ℕ) (cap a : V → ℤ)
    (r : List (Option V × Option V)) (ok : Valid (allowed E) r)
    (real : realCount r = k) (star : degree r none = tokens)
    (i j : V) (later : i < j) (room : a j < cap j) (bound : ∀ x, a x ≤ cap x)
    (hd : ∀ x, degree r (some x) = a x - point i x + point j x) :
    ∃ j, i < j ∧ Feasible E k tokens cap (fun x => a x - point i x + point j x) := by
  refine ⟨j, later, r, ok, real, star, hd, ?_⟩
  intro x
  by_cases hi : x = i
  · subst x
    have hb := bound i
    simp [point,ne_of_lt later]; omega
  by_cases hj : x = j
  · subst x; simp [point,Ne.symm (ne_of_lt later)]; omega
  simpa [point,hi,hj] using bound x

/-- Move the first surplus to a later label. The two alternatives on the graph
are the local consequences of a connected-suffix order with initial isolates. -/
theorem exchange_at (E : V → V → Prop) (symm : ∀ {u v}, E u v → E v u)
    (k tokens : ℕ) (cap a b : V → ℤ) (capLarge : ∀ x, (k : ℤ) ≤ cap x)
    (fa : Feasible E k tokens cap a) (fb : Feasible E k tokens cap b)
    (i h : V) (hi : b i < a i) (first : ∀ x < i, a x = b x)
    (ihh : i < h) (deficit : a h < b h)
    (order : (∀ x, ¬E i x) ∨
      (∀ t, b t < a t → ∃ z, i < z ∧ z ≠ t ∧ E t z)) :
    ∃ j, i < j ∧ Feasible E k tokens cap (fun x => a x - point i x + point j x) := by
  obtain ⟨r,vr,kr,sr,dr,ar⟩ := fa
  obtain ⟨blue,vb,kb,sb,db,ab⟩ := fb
  have cs := @cone_symm V E symm
  have laterdef : ∀ t, a t < b t → i < t := by
    intro t ht
    by_contra! hle
    rcases lt_or_eq_of_le hle with lt | rfl
    · have := first t lt; omega
    · omega
  have room : a h < cap h := lt_of_lt_of_le deficit (ab h)
  rcases order with isolated | neighbors
  · have pos : 0 < degree r (some i) := by have := degree_nonneg blue (some i); rw [db i] at this; rw [dr i]; omega
    obtain ⟨y,rest,ed,valid,len,hd⟩ := split_edge (allowed E) cs r vr (some i) pos
    cases y with
    | some y => exact (isolated y ed.2).elim
    | none =>
      let out := (some h,none)::rest
      have vo : Valid (allowed E) out := by
        intro e he
        rcases List.mem_cons.mp he with rfl | ht
        · trivial
        · exact valid e ht
      have sh : degree out none = tokens := by
        have := hd none; simp [out,degree,point] at this ⊢; omega
      have lr := count_balance E r vr
      have lo := count_balance E out vo
      have leq : out.length=rest.length+1 := rfl
      apply exchange_from_list E k tokens cap a out vo (by omega) sh i h ihh room ar
      intro x
      have hx := hd (some x)
      rw [dr x] at hx
      simp [out,degree,point] at hx ⊢
      omega
  · obtain ⟨l,vl,t,ends⟩ := alternating_switch (allowed E) cs r blue vr vb (some i)
        (by simpa [dr,db] using hi)
    cases t with
    | none =>
      rcases ends with ⟨ht,_⟩ | ⟨ht,_⟩ <;> simp [sr,sb] at ht
    | some t =>
      have cr := count_balance E r vr
      rcases ends with ⟨ht,ln,hd⟩ | ⟨ht,ln,hd⟩
      · dsimp only at ht; rw [dr,db] at ht
        have lt : i<t := laterdef t (by omega)
        have sh : degree l none = tokens := by simpa [point,sr] using hd none
        have cl := count_balance E l vl
        apply exchange_from_list E k tokens cap a l vl (by omega) sh i t lt
          (by have := ab t; omega) ar
        intro x
        simpa [point, dr] using hd (some x)
      · dsimp only at ht; rw [dr,db] at ht
        obtain ⟨z,iz,zt,edge⟩ := neighbors t (by omega)
        let out := (some t,some z)::l
        have vo : Valid (allowed E) out := by
          intro e he
          rcases List.mem_cons.mp he with rfl | hh
          · exact ⟨Ne.symm zt,edge⟩
          · exact vl e hh
        have sh : degree out none = tokens := by simpa [out,degree,point,sr] using hd none
        have leq : out.length=l.length+1 := rfl
        have cl := count_balance E out vo
        have real : realCount out = k := by omega
        have allDeg : ∀ x, degree out (some x) = a x - point i x + point z x := by
          intro x
          have hx := hd (some x)
          rw [dr] at hx
          simp [point,out,degree] at hx ⊢
          omega
        by_cases free : a z < cap z
        · exact exchange_from_list E k tokens cap a out vo real sh i z iz free ar allDeg
        have ov : cap z < degree out (some z) := by
          have hh := allDeg z; simp [point,ne_of_gt iz] at hh; omega
        obtain ⟨r',v',_,kr',sh',deg'⟩ := repair_overflow E out vo z h (cap z)
          (by simpa [real] using capLarge z) ov
        apply exchange_from_list E k tokens cap a r' v' (kr'.trans real) (sh'.trans sh)
          i h ihh room ar
        intro x
        have hx := deg' (some x)
        rw [allDeg] at hx
        simp [point] at hx ⊢
        omega

theorem total_mass [Fintype V] (E : V → V → Prop)
    (r : List (Option V × Option V)) (valid : Valid (allowed E) r) :
    (∑ x : V, degree r (some x)) = 2 * realCount r + degree r none := by
  classical
  induction r with
  | nil => simp [degree, realCount]
  | cons e r ih =>
    obtain ⟨u,v⟩ := e
    have one := valid (u,v) (by simp)
    have rest := ih (fun f hf => valid f (List.mem_cons_of_mem _ hf))
    cases u <;> cases v <;> simp_all [allowed, degree, point, realCount, realEdge,
      Finset.sum_add_distrib] <;> omega

/-- Isolates form an initial segment. Each remaining nonlast vertex has a
larger neighbor, and the last two vertices of the nontrivial component meet. -/
def TailOrder {n : ℕ} (E : Fin (n+2) → Fin (n+2) → Prop) : Prop :=
  ∃ s : Fin (n+2), (∀ x < s, ∀ y, ¬E x y) ∧
    (∀ t, s ≤ t → t.val < n+1 → ∃ z, t < z ∧ E t z) ∧
    E (Fin.last (n+1)) ⟨n,by omega⟩

/-- Every feasible degree vector admits the first-surplus exchange when
compared with another vector from the same edge and singleton counts. -/
theorem first_surplus_exchange {n : ℕ} (E : Fin (n+2) → Fin (n+2) → Prop)
    (symm : ∀ {u v}, E u v → E v u) (tail : TailOrder E)
    (k tokens : ℕ) (cap a b : Fin (n+2) → ℤ) (large : ∀ x, (k : ℤ) ≤ cap x)
    (fa : Feasible E k tokens cap a) (fb : Feasible E k tokens cap b)
    (i : Fin (n+2)) (hi : b i < a i) (first : ∀ x < i, a x = b x) :
    ∃ j, i < j ∧ Feasible E k tokens cap (fun x => a x - point i x + point j x) := by
  classical
  have mass (c : Fin (n+2) → ℤ) (f : Feasible E k tokens cap c) :
      ∑ x, c x = 2*(k:ℤ)+tokens := by
    obtain ⟨r,ok,kr,dr,hd,_⟩ := f
    have h := total_mass E r ok
    simpa [hd,kr,dr] using h
  obtain ⟨h,dh⟩ : ∃ h, a h < b h := by
    by_contra! no
    have strict := Finset.sum_lt_sum (s := Finset.univ) (fun x _ => no x)
      ⟨i,Finset.mem_univ _,hi⟩
    rw [mass a fa, mass b fb] at strict
    omega
  have ihh : i<h := by
    by_contra! le
    rcases lt_or_eq_of_le le with lt | rfl
    · have := first h lt; omega
    · omega
  apply exchange_at E symm k tokens cap a b large fa fb i h hi first ihh dh
  obtain ⟨s,isolated,later,last⟩ := tail
  by_cases small : i<s
  · exact Or.inl (isolated i small)
  right
  intro t ht
  have it : i≤t := by
    by_contra! lt
    have := first t lt; omega
  by_cases top : t.val < n+1
  · obtain ⟨z,tz,edge⟩ := later t (by omega) top
    exact ⟨z,lt_of_le_of_lt it tz,ne_of_gt tz,edge⟩
  have eq : t = Fin.last (n+1) := Fin.ext (by have := t.isLt; simp; omega)
  subst t
  have hne : h ≠ Fin.last (n+1) := by intro e; subst h; omega
  have hv : h.val < n+1 := by
    have hlt := h.isLt
    by_contra! bad
    apply hne
    apply Fin.ext
    simp
    omega
  refine ⟨⟨n,by omega⟩,?_,?_,last⟩
  · change i.val < n
    change i.val < h.val at ihh
    omega
  · intro e
    have := congrArg Fin.val e
    simp at this

#print axioms exchange_at
#print axioms first_surplus_exchange

end FicarraGraphExchange

/-! A support-level criterion for the colon in a weak exchange step. -/
namespace FicarraQuotients

open MvPolynomial
variable {ι K : Type*} [CommSemiring K]

/-- The ideal generated by the monomials in a set of exponent vectors. -/
noncomputable def generated (P : Set (ι →₀ ℕ)) : Ideal (MvPolynomial ι K) :=
  Ideal.span ((fun a => monomial a (1 : K)) '' P)

/-- A variable can enter when multiplying the current generator by it
makes the result a multiple of a preceding generator. -/
def available (P : Set (ι →₀ ℕ)) (v : ι →₀ ℕ) : Set ι :=
  {i | ∃ b ∈ P, b ≤ Finsupp.single i 1 + v}

/-- A certified exchange for each earlier generator forces the actual ideal
quotient to equal the ideal generated by the exchanging variables. -/
theorem colon_generated_by_exchanges {P : Set (ι →₀ ℕ)} {v : ι →₀ ℕ}
    (exchange : ∀ a ∈ P, ∃ i ∈ available P v, v i < a i) :
    (generated (K := K) P).colon (Ideal.span {monomial v (1 : K)}) =
      Ideal.span (X '' available P v) := by
  classical
  apply le_antisymm
  · intro f hf
    have hprod := Ideal.mem_colon_span_singleton.mp hf
    apply mem_ideal_span_X_image.mpr
    intro m hm
    have hs : m+v ∈ (f * monomial v (1 : K)).support := by
      apply mem_support_iff.mpr
      simpa using mem_support_iff.mp hm
    obtain ⟨a,ha,hle⟩ := mem_ideal_span_monomial_image.mp hprod (m+v) hs
    obtain ⟨i,hi,hlt⟩ := exchange a ha
    refine ⟨i,hi,?_⟩
    have h := hle i
    change a i ≤ m i + v i at h
    omega
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨a,ha,hle⟩ := hi
    apply Ideal.mem_colon_span_singleton.mpr
    change monomial (Finsupp.single i 1) (1 : K) * monomial v 1 ∈ generated P
    rw [monomial_mul_monomial,one_mul]
    apply mem_ideal_span_monomial_image.mpr
    intro b hb
    have he := Finset.mem_singleton.mp (support_monomial_subset hb)
    exact ⟨a,ha,he ▸ hle⟩

#print axioms colon_generated_by_exchanges
end FicarraQuotients

namespace FicarraPowerGradient
open MvPolynomial FicarraQuotients

variable {ι K : Type*} [Field K]

/-- Remove one occurrence in every possible way. -/
def shadow (A : Set (ι →₀ ℕ)) : Set (ι →₀ ℕ) :=
  {b | ∃ i, b + Finsupp.single i 1 ∈ A}

noncomputable def partialIdeal (I : Ideal (MvPolynomial ι K)) :
    Ideal (MvPolynomial ι K) := Ideal.span {p | ∃ f ∈ I, ∃ i : ι, p = pderiv i f}

private theorem derivative_mem (A : Set (ι →₀ ℕ)) {a : ι →₀ ℕ} (ha : a ∈ A) (i : ι) :
    pderiv i (monomial a (1 : K)) ∈ generated (shadow A) := by
  classical
  rw [pderiv_monomial,one_mul]
  by_cases hz : a i = 0
  · simp [hz]
  have he : a - Finsupp.single i 1 + Finsupp.single i 1 = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz))
  have bm : a - Finsupp.single i 1 ∈ shadow A := ⟨i,by rwa [he]⟩
  have h := Ideal.mul_mem_left (generated (K := K) (shadow A)) (C (a i : K))
    (Ideal.subset_span (Set.mem_image_of_mem (fun b => monomial b (1 : K)) bm))
  change C (a i : K) * monomial (a - Finsupp.single i 1) (1 : K) ∈ _ at h
  rwa [C_mul_monomial,mul_one] at h

/-- If the positive exponents of the generators survive in the coefficient field,
one step of the actual polynomial gradient agrees with one deletion of a letter. -/
theorem partialIdeal_generated {A : Set (ι →₀ ℕ)}
    (positive : ∀ a ∈ A, ∃ i, 0 < a i)
    (survives : ∀ a ∈ A, ∀ i, 0 < a i → (a i : K) ≠ 0) :
    partialIdeal (generated (K := K) A) = generated (shadow A) := by
  classical
  have incl : generated (K := K) A ≤ generated (shadow A) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := positive a ha
    have he : a - Finsupp.single i 1 + Finsupp.single i 1 = a := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have bm : a - Finsupp.single i 1 ∈ shadow A := ⟨i,by rwa [he]⟩
    have h := Ideal.mul_mem_left (generated (K := K) (shadow A)) (X i)
      (Ideal.subset_span (Set.mem_image_of_mem (fun b => monomial b (1 : K)) bm))
    simpa [X,monomial_mul_monomial,add_comm (Finsupp.single i 1),he] using h
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨f,hf,i,rfl⟩
    induction hf using Submodule.span_induction with
    | mem _ h => obtain ⟨a,ha,rfl⟩ := h; exact derivative_mem A ha i
    | zero => simp
    | add f g _ _ hf hg => exact (map_add (pderiv i) f g) ▸ Ideal.add_mem _ hf hg
    | smul f g hg ih =>
      change pderiv i (f*g) ∈ _
      rw [pderiv_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (incl hg)) (Ideal.mul_mem_left _ _ ih)
  · apply Ideal.span_le.mpr
    rintro _ ⟨b,⟨i,ha⟩,rfl⟩
    let a := b + Finsupp.single i 1
    have inc : 0 < a i := by simp [a]
    have nonzero := survives a ha i inc
    have mem : pderiv i (monomial a (1 : K)) ∈ partialIdeal (generated A) :=
      Ideal.subset_span ⟨monomial a 1, Ideal.subset_span ⟨a,ha,rfl⟩,i,rfl⟩
    have prod := Ideal.mul_mem_left _ (C ((a i : K)⁻¹)) mem
    rw [pderiv_monomial,one_mul,C_mul_monomial,inv_mul_cancel₀ nonzero] at prod
    simpa [a] using prod

#print axioms partialIdeal_generated
end FicarraPowerGradient

namespace FicarraGraphExchange

open FicarraAlternating FicarraQuotients

variable {n : ℕ}
local notation "V" => Fin (n+2)

/-- The bounded endpoint-vector description using honest polynomial monomial exponents. -/
def ShadowFamily (E : V → V → Prop) (k tokens : ℕ) (cap : V → ℤ) :
    Set (V →₀ ℕ) :=
  {v | Feasible E k tokens cap (fun x => cap x - v x)}

def Earlier (u v : V →₀ ℕ) : Prop :=
  ∃ i, v i < u i ∧ ∀ x < i, u x = v x

def Preceding (E : V → V → Prop) (k tokens : ℕ) (cap : V → ℤ) (v : V →₀ ℕ) :
    Set (V →₀ ℕ) := {u | u ∈ ShadowFamily E k tokens cap ∧ Earlier u v}

/-- Linear quotients for every lexicographic step in the actual monomial ideal
of the capped endpoint family, including arbitrary fixed monomial factors. -/
theorem shadow_colon {K : Type*} [CommSemiring K]
    (E : V → V → Prop) (symm : ∀ {u v}, E u v → E v u) (tail : TailOrder E)
    (k tokens : ℕ) (cap : V → ℤ) (large : ∀ x, (k : ℤ) ≤ cap x)
    (v : V →₀ ℕ) (hv : v ∈ ShadowFamily E k tokens cap) :
    (generated (K := K) (Preceding E k tokens cap v)).colon
      (Ideal.span {MvPolynomial.monomial v (1 : K)}) =
    Ideal.span (MvPolynomial.X '' available (Preceding E k tokens cap v) v) := by
  classical
  apply colon_generated_by_exchanges
  intro u hu
  obtain ⟨hfu,i,hi,before⟩ := hu
  obtain ⟨j,later,hf⟩ := first_surplus_exchange E symm tail k tokens cap
    (fun x => cap x-v x) (fun x => cap x-u x) large hv hfu i (by omega)
    (fun x hx => by rw [before x hx])
  have ne : i≠j := ne_of_lt later
  have pos : 0 < v j := by
    have hb := hf.choose_spec.2.2.2.2 j
    simp [point,Ne.symm ne] at hb
    omega
  let g : V →₀ ℕ := (v - Finsupp.single j 1) + Finsupp.single i 1
  have gv (x : V) : (g x : ℤ) = v x + point i x - point j x := by
    change (((v x - Finsupp.single j 1 x) + Finsupp.single i 1 x : ℕ) : ℤ) = _
    by_cases hx : x=i <;> by_cases hy : x=j <;>
      simp_all [point]
  have gen : g ∈ ShadowFamily E k tokens cap := by
    change Feasible E k tokens cap (fun x => cap x - g x)
    convert hf using 1
    funext x
    rw [gv]
    ring
  have earlier : Earlier g v := by
    refine ⟨i, ?_, ?_⟩
    · have eq := gv i
      simp [point,ne] at eq
      omega
    · intro x hx
      have eq := gv x
      simp [point, ne_of_lt hx, ne_of_lt (lt_trans hx later)] at eq
      omega
  refine ⟨i, ⟨g,⟨gen,earlier⟩,?_⟩,hi⟩
  intro x
  change (v x - Finsupp.single j 1 x) + Finsupp.single i 1 x ≤
    Finsupp.single i 1 x + v x
  omega

#print axioms shadow_colon

end FicarraGraphExchange

namespace FicarraGraphExchange

open FicarraAlternating FicarraCapacity FicarraQuotients MvPolynomial
open scoped Pointwise

variable {n : ℕ}
local notation "V" => Fin (n+2)

/-- The exponent vector of the product of the variables outside the given edge. -/
noncomputable def complementaryWord (e : V × V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun x => if x=e.1 ∨ x=e.2 then 0 else 1)

@[simp] private theorem complementaryWord_apply (e : V × V) (x : V) :
    complementaryWord e x = if x=e.1 ∨ x=e.2 then 0 else 1 := rfl

noncomputable def complementarySum : List (V × V) → V →₀ ℕ
  | [] => 0
  | e::es => complementaryWord e + complementarySum es

private def lifted : List (V × V) → List (Option V × Option V)
  | [] => []
  | (u,v)::l => (some u,some v)::lifted l

private theorem lift_counts (l : List (V × V)) :
    realCount (lifted l) = l.length ∧ degree (lifted l) none = 0 := by
  induction l with
  | nil => simp [lifted,realCount,degree]
  | cons e l ih => cases e; simp_all [lifted,realCount,realEdge,degree,point]; omega

private theorem lift_ok (E : V → V → Prop) (l : List (V × V)) :
    Valid (allowed E) (lifted l) ↔ Valid (fun x y => x≠y ∧ E x y) l := by
  induction l with
  | nil => simp [Valid,lifted]
  | cons e es ih =>
    rcases e with ⟨x,y⟩
    simp only [lifted, Valid, List.mem_cons, forall_eq_or_imp]
    exact and_congr Iff.rfl ih

private theorem lift_at (E : V → V → Prop) (l : List (V × V))
    (good : Valid (fun x y => x≠y ∧ E x y) l) (x : V) :
    degree (lifted l) (some x) + (complementarySum l x : ℤ) = l.length := by
  induction l with
  | nil => simp [lifted,degree,complementarySum]
  | cons e l ih =>
    rcases e with ⟨u,v⟩
    have neq := (good (u,v) (by simp)).1
    have h := ih (fun e he => good e (List.mem_cons_of_mem _ he))
    by_cases hu : x=u <;> by_cases hv : x=v <;>
      simp_all [lifted,degree,point,complementarySum] <;> omega

private theorem no_tokens (E : V → V → Prop) (r : List (Option V × Option V))
    (valid : Valid (allowed E) r) (zero : degree r none = 0) :
    ∃ l, r=lifted l := by
  induction r with
  | nil => exact ⟨[],rfl⟩
  | cons e r ih =>
    obtain ⟨u,v⟩ := e
    have nonneg := degree_nonneg r none
    have tail : Valid (allowed E) r := fun e he => valid e (List.mem_cons_of_mem _ he)
    cases u <;> cases v <;> simp [degree,point] at zero
    · omega
    · omega
    · omega
    rename_i u v
    obtain ⟨l,eq⟩ := ih tail zero
    exact ⟨(u,v)::l,by simp [lifted,eq]⟩

private def realWords (E : V → V → Prop) (k : ℕ) : Set (V →₀ ℕ) :=
  {a | ∃ l, l.length=k ∧ Valid (fun x y => x≠y ∧ E x y) l ∧ complementarySum l = a}

private theorem zero_words (E : V → V → Prop) (k : ℕ) :
    ShadowFamily E k 0 (fun _ => k) = realWords E k := by
  ext a
  constructor
  · rintro ⟨r,valid,kr,zr,hd,_⟩
    obtain ⟨l,rfl⟩ := no_tokens E r valid (by exact_mod_cast zr)
    have good := (lift_ok E l).mp valid
    have size := (lift_counts l).1
    have len : l.length=k := by omega
    refine ⟨l,len,good,?_⟩
    ext x
    have h := lift_at E l good x
    have v := hd x
    dsimp at v
    omega
  · rintro ⟨l,len,good,rfl⟩
    have sz := lift_counts l
    refine ⟨lifted l,(lift_ok E l).mpr good,by omega,by simpa using sz.2,?_,?_⟩
    · intro x
      have := lift_at E l good x
      change degree (lifted l) (some x) = (k : ℤ) - (complementarySum l x : ℤ)
      omega
    · intro x; simp

/-- Literal complementary edge ideal generated by one monomial for each graph edge. -/
noncomputable def complementaryEdgeIdeal (K : Type*) [CommSemiring K] (E : V → V → Prop) :
    Ideal (MvPolynomial V K) :=
  generated {a | ∃ u v, u≠v ∧ E u v ∧ complementaryWord (u,v) = a}

/-- Counting genuine edges and requiring zero singletons gives precisely the
ordinary ideal power, including multiplicities of repeated factors. -/
theorem token_zero_is_power (K : Type*) [CommSemiring K]
    (E : V → V → Prop) (k : ℕ) :
    generated (K := K) (ShadowFamily E k 0 (fun _ => k)) = (complementaryEdgeIdeal K E)^k := by
  rw [zero_words]
  induction k with
  | zero =>
    have eq : realWords E 0 = {0} := by
      ext a
      constructor
      · rintro ⟨l,sz,_,rfl⟩
        have hh : l=[] := List.length_eq_zero_iff.mp sz
        subst l; rfl
      · rintro rfl
        exact ⟨[],rfl,by simp [Valid],rfl⟩
    simp [eq,generated]
  | succ k ih =>
    rw [pow_succ',←ih]
    unfold complementaryEdgeIdeal generated
    rw [Ideal.span_mul_span]
    apply congrArg Ideal.span
    ext p
    constructor
    · rintro ⟨_,⟨l,len,good,rfl⟩,rfl⟩
      cases l with
      | nil => simp at len
      | cons e l =>
        rcases e with ⟨u,v⟩
        have h := good (u,v) (by simp)
        refine ⟨monomial (complementaryWord (u,v)) 1,⟨_,⟨u,v,h.1,h.2,rfl⟩,rfl⟩,
          monomial (complementarySum l) 1,⟨_,⟨l,by simpa using len,
            (fun e he => good e (List.mem_cons_of_mem _ he)),rfl⟩,rfl⟩,?_⟩
        simp [complementarySum,monomial_mul_monomial]
    · rintro ⟨_,⟨_,⟨u,v,uv,edge,rfl⟩,rfl⟩,_,⟨_,⟨l,sz,good,rfl⟩,rfl⟩,rfl⟩
      refine ⟨_,⟨(u,v)::l,by simp [sz],?_,rfl⟩,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | ht
        · exact ⟨uv,edge⟩
        · exact good e ht
      · simp [complementarySum,monomial_mul_monomial]

#print axioms token_zero_is_power

/-- Increasing the coordinate caps by a fixed exponent vector at derivative
order zero multiplies the underlying ordinary power by that monomial. -/
theorem token_zero_fixed_factor (K : Type*) [CommSemiring K]
    (E : V → V → Prop) (k : ℕ) (γ : V →₀ ℕ) :
    generated (K := K) (ShadowFamily E k 0 (fun i => (k:ℤ)+γ i)) =
      Ideal.span {monomial γ (1 : K)} * (complementaryEdgeIdeal K E)^k := by
  classical
  rw [← token_zero_is_power]
  have shifted : ShadowFamily E k 0 (fun i => (k:ℤ)+γ i) =
      (fun b => γ+b) '' ShadowFamily E k 0 (fun _ => (k:ℤ)) := by
    ext a
    constructor
    · rintro ⟨r,valid,kr,zr,dr,_⟩
      obtain ⟨l,rfl⟩ := no_tokens E r valid (by exact_mod_cast zr)
      have good := (lift_ok E l).mp valid
      have hh := (lift_counts l).1
      have sz : l.length=k := by omega
      use complementarySum l
      constructor
      · rw [zero_words]
        exact ⟨l,sz,good,rfl⟩
      · ext i
        have e := lift_at E l good i
        have d := dr i
        change degree (lifted l) (some i) = (k:ℤ) + γ i - a i at d
        change γ i + complementarySum l i = a i
        omega
    · rintro ⟨b,⟨r,valid,kr,zr,dr,_⟩,rfl⟩
      refine ⟨r,valid,kr,zr,?_,?_⟩
      · intro i
        have d := dr i
        change degree r (some i) = (k:ℤ)-b i at d
        change degree r (some i) = (k:ℤ)+γ i-((γ i+b i:ℕ):ℤ)
        omega
      · intro i; simp; positivity
  rw [shifted]
  unfold generated
  rw [Ideal.span_mul_span]
  apply congrArg Ideal.span
  ext p
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,rfl,_,⟨b,hb,rfl⟩,by simp [monomial_mul_monomial]⟩
  · rintro ⟨_,rfl,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨b,hb,rfl⟩,by simp [monomial_mul_monomial]⟩

#print axioms token_zero_fixed_factor

end FicarraGraphExchange

namespace FicarraGraphExchange

variable {n : ℕ}
local notation "V" => Fin (n+2)

/-- The rooted graph distance strictly decreases on the first edge of a shortest walk. -/
private theorem closer {G : SimpleGraph V} {x root : V} (finite : G.Reachable x root)
    (ne : x ≠ root) : ∃ y, G.Adj x y ∧ G.edist y root < G.edist x root := by
  obtain ⟨walk,h⟩ := finite.exists_walk_length_eq_edist
  cases walk with
  | nil => exact (ne rfl).elim
  | cons edge tail =>
    refine ⟨_,edge,lt_of_le_of_lt (G.edist_le tail) ?_⟩
    rw [←h]
    change (tail.length : ℕ∞) < ((tail.length+1 : ℕ) : ℕ∞)
    exact_mod_cast Nat.lt_succ_self tail.length

/-- Every finite simple graph with a single edge-bearing connected component
admits the order used in the exchange theorem. Reachability is required only
between vertices incident to edges, so arbitrary isolated vertices are allowed. -/
theorem exists_tail_order (G : SimpleGraph V) (edgeExists : ∃ x y, G.Adj x y)
    (oneComponent : ∀ ⦃x y u v⦄, G.Adj x y → G.Adj u v → G.Reachable x u) :
    ∃ p : Equiv.Perm V, TailOrder (fun i j => G.Adj (p i) (p j)) := by
  classical
  obtain ⟨root,other,edge⟩ := edgeExists
  let weight : V → ℕ∞ := fun x => G.edist x root
  let p := Tuple.sortDesc weight
  have sorted : ∀ {i j}, i ≤ j → weight (p j) ≤ weight (p i) :=
    fun {_ _} h => Tuple.antitone_sortDesc weight h
  let last := Fin.last (n+1)
  let prev : V := ⟨n,by omega⟩
  have rootZero : weight root = 0 := G.edist_self
  have lastRoot : p last = root := by
    have h := sorted (Fin.le_last (p.symm root))
    rw [p.apply_symm_apply,rootZero] at h
    exact G.edist_eq_zero_iff.mp (le_antisymm h bot_le)
  let active := Finset.univ.filter (fun i : V => weight (p i) ≠ ⊤)
  have rootActive : last ∈ active := by simp [active,lastRoot,rootZero]
  let s := active.min' ⟨last,rootActive⟩
  have sActive := active.min'_mem ⟨last,rootActive⟩
  have sFinite : weight (p s) ≠ ⊤ := (Finset.mem_filter.mp sActive).2
  have finiteAfter (t : V) (st : s ≤ t) : G.Reachable (p t) root :=
    G.edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top sFinite (sorted st))
  have asc (t : V) (reach : G.Reachable (p t) root) (notLast : t ≠ last) :
      ∃ z, t < z ∧ G.Adj (p t) (p z) := by
    have notRoot : p t ≠ root := by intro e; exact notLast (p.injective (e.trans lastRoot.symm))
    obtain ⟨y,adj,less⟩ := closer reach notRoot
    have lt : t < p.symm y := by
      by_contra! le
      have h := sorted le
      rw [p.apply_symm_apply] at h
      exact (not_lt_of_ge h) less
    exact ⟨p.symm y,lt,by simpa using adj⟩
  have otherFinite : weight other ≠ ⊤ := G.edist_ne_top_iff_reachable.mpr edge.symm.reachable
  have otherIndex : p.symm other ≤ prev := by
    have ne : p.symm other ≠ last := by
      intro eq
      have h := congrArg p eq
      rw [p.apply_symm_apply,lastRoot] at h
      exact edge.ne h.symm
    change (p.symm other).val ≤ n
    have h := (p.symm other).isLt
    by_contra! gt
    apply ne
    apply Fin.ext
    change (p.symm other).val=n+1
    omega
  have prevReach : G.Reachable (p prev) root := by
    apply G.edist_ne_top_iff_reachable.mp
    have h := sorted otherIndex
    rw [p.apply_symm_apply] at h
    exact ne_top_of_le_ne_top otherFinite h
  have prevNotLast : prev ≠ last := by intro eq; have h := congrArg Fin.val eq; simp [prev,last] at h
  refine ⟨p,s,?_,?_,?_⟩
  · intro x xs y adj
    have reach := oneComponent adj edge
    have belongs : x ∈ active := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,G.edist_ne_top_iff_reachable.mpr reach⟩
    exact (not_le_of_gt xs) (active.min'_le _ belongs)
  · intro t st low
    apply asc t (finiteAfter t st)
    intro eq
    subst t
    exact (lt_irrefl _ low)
  · obtain ⟨z,greater,adj⟩ := asc prev prevReach prevNotLast
    have top : z=last := Fin.ext (by
      have := z.isLt
      change n < z.val at greater
      change z.val = n+1
      omega)
    simpa [top] using adj.symm

#print axioms exists_tail_order
end FicarraGraphExchange

namespace FicarraGraphExchange

open FicarraAlternating FicarraCapacity FicarraQuotients FicarraPowerGradient

private theorem take_token {V : Type*} [DecidableEq V] (E : V → V → Prop)
    (r : List (Option V × Option V)) (good : Valid (allowed E) r)
    (pos : 0 < degree r none) :
    ∃ z : V, ∃ r', Valid (allowed E) r' ∧ realCount r = realCount r' ∧
      degree r none = degree r' none + 1 ∧
      ∀ x, degree r (some x) = degree r' (some x) + point z x := by
  induction r with
  | nil => simp [degree] at pos
  | cons e r ih =>
    obtain ⟨u,v⟩ := e
    have first := good (u,v) (by simp)
    have rest : Valid (allowed E) r := fun f hf => good f (by simp [hf])
    cases u with
    | none =>
      cases v with
      | none => exact False.elim first
      | some z =>
        refine ⟨z,r,rest,by simp [realCount,realEdge],by simp [degree,point]; omega,?_⟩
        intro x
        simp [degree,point,add_comm]
    | some u =>
      cases v with
      | none =>
        refine ⟨u,r,rest,by simp [realCount,realEdge],by simp [degree,point]; omega,?_⟩
        intro x
        simp [degree,point,add_comm]
      | some v =>
        have rp : 0 < degree r none := by simpa [degree,point] using pos
        obtain ⟨z,r',vr,cr,sr,dr⟩ := ih rest rp
        refine ⟨z,(some u,some v)::r',?_,?_,?_,?_⟩
        · intro f hf
          rcases List.mem_cons.mp hf with rfl | h
          · exact first
          · exact vr f h
        · simp [realCount,cr]
        · simpa [degree,point] using sr
        · intro x
          rw [degree,degree,dr x]
          omega

variable {n : ℕ}
local notation "V" => Fin (n+2)

/-- Adding a singleton realizes exactly a one-letter exponent deletion. -/
theorem shadow_increases_tokens (E : V → V → Prop) (k t : ℕ) (cap : V → ℤ) :
    shadow (ShadowFamily E k t cap) = ShadowFamily E k (t+1) cap := by
  ext b
  constructor
  · rintro ⟨i,r,vr,kr,sr,dr,_⟩
    refine ⟨(none,some i)::r,?_,by simpa [realCount,realEdge] using kr,?_,?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · trivial
      · exact vr f h
    · simp [degree,point,sr]; omega
    · intro x
      have eq := dr x
      by_cases hx : x=i <;> simp_all [degree,point]
      omega
    · intro x; simp
  · rintro ⟨r,vr,kr,sr,dr,_⟩
    have pos : 0 < degree r none := by rw [sr]; omega
    obtain ⟨i,r',vr',kr',sr',dr'⟩ := take_token E r vr pos
    refine ⟨i,r',vr',kr'.symm.trans kr,by omega,?_,?_⟩
    · intro x
      have eq := (dr' x).symm.trans (dr x)
      by_cases hx : x=i <;> simp_all [point]
      omega
    · intro x; simp; positivity

private theorem has_letter (E : V → V → Prop) (k t : ℕ) (cap : V → ℤ)
    {a : V →₀ ℕ} (ha : a ∈ ShadowFamily E k t cap)
    (room : 2*(k:ℤ)+t < ∑ x, cap x) : ∃ i, 0 < a i := by
  obtain ⟨r,vr,kr,sr,dr,_⟩ := ha
  by_contra! zero
  have coinc (x : V) : degree r (some x) = cap x := by
    have hx := dr x
    simp_all
  have mass := total_mass E r vr
  simp_rw [coinc] at mass
  rw [kr,sr] at mass
  omega

/-- The actual jth polynomial gradient of the token-zero ideal equals
the ideal generated by the graph-edge and j-singleton exponent family. -/
theorem iterated_gradient_tokens (K : Type*) [Field K] [CharZero K]
    (E : V → V → Prop) (k j : ℕ) (cap : V → ℤ)
    (bound : 2*(k:ℤ)+j ≤ ∑ x, cap x) :
    (partialIdeal (K := K))^[j] (generated (ShadowFamily E k 0 cap)) =
      generated (ShadowFamily E k j cap) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),partialIdeal_generated,shadow_increases_tokens]
    · intro a ha
      exact has_letter E k j cap ha (by omega)
    · intro a _ i hi
      exact_mod_cast (Nat.ne_of_gt hi)

#print axioms shadow_increases_tokens
#print axioms iterated_gradient_tokens
/-- Over a characteristic-zero field, an actual iterated gradient of an ordinary
complementary edge ideal power has an equigenerated monomial presentation with
variable-generated ideal colons for the decreasing lexicographic order. -/
theorem ordinary_power_gradient_colons (K : Type*) [Field K] [CharZero K]
    (E : V → V → Prop) (symm : ∀ {u v}, E u v → E v u) (tail : TailOrder E)
    (k j : ℕ) (bound : j ≤ k*n) :
    ∃ A : Set (V →₀ ℕ),
      (partialIdeal (K := K))^[j] ((complementaryEdgeIdeal K E)^k) = generated A ∧
      (∀ v ∈ A, (∑ x, (v x : ℤ)) = (k:ℤ)*n-j) ∧
      ∀ v ∈ A, ∃ vars : Set V,
        (generated (K := K) {u | u ∈ A ∧ Earlier u v}).colon
          (Ideal.span {MvPolynomial.monomial v (1 : K)}) =
            Ideal.span (MvPolynomial.X '' vars) := by
  let cap : V → ℤ := fun _ => k
  have total : ∑ x, cap x = ((n:ℤ)+2)*k := by simp [cap]
  have room : 2*(k:ℤ)+j ≤ ∑ x, cap x := by
    rw [total]
    have b : (j:ℤ) ≤ (k:ℤ)*n := by exact_mod_cast bound
    nlinarith
  refine ⟨ShadowFamily E k j cap,?_,?_,?_⟩
  · rw [← token_zero_is_power K E k]
    exact iterated_gradient_tokens K E k j cap room
  · intro v hv
    obtain ⟨r,vr,kr,sr,dr,_⟩ := hv
    have mass := total_mass E r vr
    simp_rw [dr] at mass
    rw [Finset.sum_sub_distrib,total,kr,sr] at mass
    nlinarith
  · intro v hv
    exact ⟨_,shadow_colon E symm tail k j cap (fun _ => le_rfl) v hv⟩

#print axioms ordinary_power_gradient_colons
/-- For a graph with one edge-bearing component, one variable ordering works
simultaneously for all ordinary powers and all differential layers. -/
theorem connected_graph_gradient_colons (K : Type*) [Field K] [CharZero K]
    (G : SimpleGraph V) (edgeExists : ∃ x y, G.Adj x y)
    (oneComponent : ∀ ⦃x y u v⦄, G.Adj x y → G.Adj u v → G.Reachable x u) :
    ∃ p : Equiv.Perm V, ∀ (k j : ℕ), j ≤ k*n →
      ∃ A : Set (V →₀ ℕ),
        (partialIdeal (K := K))^[j] ((complementaryEdgeIdeal K (fun i h => G.Adj (p i) (p h)))^k) =
          generated A ∧
        (∀ v ∈ A, (∑ x, (v x : ℤ)) = (k:ℤ)*n-j) ∧
        ∀ v ∈ A, ∃ vars : Set V,
          (generated (K := K) {u | u ∈ A ∧ Earlier u v}).colon
            (Ideal.span {MvPolynomial.monomial v (1 : K)}) =
              Ideal.span (MvPolynomial.X '' vars) := by
  obtain ⟨p,hp⟩ := exists_tail_order G edgeExists oneComponent
  exact ⟨p,fun k j hj => ordinary_power_gradient_colons K _ (fun h => G.adj_symm h) hp k j hj⟩

#print axioms connected_graph_gradient_colons
end FicarraGraphExchange

namespace FicarraGraphExchange

open FicarraAlternating FicarraCapacity FicarraQuotients FicarraPowerGradient

variable {n : ℕ}
local notation "V" => Fin (n+2)

/-- An arbitrary fixed monomial can multiply the power before differentiation.
All derivative orders through its total degree have variable-generated colons. -/
theorem fixed_factor_gradient_colons (K : Type*) [Field K] [CharZero K]
    (E : V → V → Prop) (symm : ∀ {u v}, E u v → E v u) (tail : TailOrder E)
    (γ : V →₀ ℕ) (k j : ℕ) (bound : (j:ℤ) ≤ (k:ℤ)*n + ∑ x, (γ x:ℤ)) :
    ∃ A : Set (V →₀ ℕ),
      (partialIdeal (K := K))^[j]
        (Ideal.span {MvPolynomial.monomial γ (1 : K)} * (complementaryEdgeIdeal K E)^k) =
        generated A ∧
      (∀ v ∈ A, (∑ x, (v x : ℤ)) = (k:ℤ)*n + (∑ x, (γ x : ℤ))-j) ∧
      ∀ v ∈ A, ∃ vars : Set V,
        (generated (K := K) {u | u ∈ A ∧ Earlier u v}).colon
          (Ideal.span {MvPolynomial.monomial v (1 : K)}) =
            Ideal.span (MvPolynomial.X '' vars) := by
  let cap : V → ℤ := fun x => (k:ℤ)+γ x
  have total : ∑ x, cap x = ((n:ℤ)+2)*k + ∑ x, (γ x:ℤ) := by
    simp [cap, Finset.sum_add_distrib]
  have enough : 2*(k:ℤ)+j ≤ ∑ x, cap x := by rw [total]; nlinarith
  refine ⟨ShadowFamily E k j cap,?_,?_,?_⟩
  · rw [← token_zero_fixed_factor]
    exact iterated_gradient_tokens K E k j cap enough
  · intro v hv
    obtain ⟨r,vr,kr,sr,dr,_⟩ := hv
    have mass := total_mass E r vr
    simp_rw [dr] at mass
    rw [Finset.sum_sub_distrib,total,kr,sr] at mass
    nlinarith
  · intro v hv
    exact ⟨_,shadow_colon E symm tail k j cap (by intro x; simp [cap]) v hv⟩

#print axioms fixed_factor_gradient_colons
end FicarraGraphExchange
