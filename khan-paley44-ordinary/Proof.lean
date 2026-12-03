import Mathlib

namespace PaleySigned

variable {R C R' C' : Type*}

/-- The usual Hadamard equivalence operations with arbitrary permutations and
independent signs for every row and every column. Integer units are ±1. -/
@[ext] structure SignedRelabeling (A : Matrix R C ℤ) (B : Matrix R' C' ℤ) where
  rows : R ≃ R'
  cols : C ≃ C'
  rowSign : R → ℤˣ
  colSign : C → ℤˣ
  entries : ∀ i j, B (rows i) (cols j) = (rowSign i : ℤ) * (colSign j : ℤ) * A i j


end PaleySigned

/-! Finite certificates for the explicit width-31 Paley completion. Column
numbers start at infinity; each word records the negative entries by row. -/

namespace PaleyUpperWords

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev I := Fin 44

def original : Array Nat :=
  #[0xffffffffffe, 0x94ef8b82358, 0x29df17046b2, 0x53be2e08d64,
    0xa77c5c11ac8, 0x4ef8b823592, 0x9df17046b24, 0x3be2e08d64a,
    0x77c5c11ac94, 0xef8b8235928, 0xdf17046b252, 0xbe2e08d64a6,
    0x7c5c11ac94e, 0xf8b8235929c, 0xf17046b253a, 0xe2e08d64a76,
    0xc5c11ac94ee, 0x8b8235929de, 0x17046b253be, 0x2e08d64a77c,
    0x5c11ac94ef8, 0xb8235929df0, 0x7046b253be2, 0xe08d64a77c4,
    0xc11ac94ef8a, 0x8235929df16, 0x46b253be2e, 0x8d64a77c5c,
    0x11ac94ef8b8, 0x235929df170, 0x46b253be2e0, 0x8d64a77c5c0,
    0x1ac94ef8b82, 0x35929df1704, 0x6b253be2e08, 0xd64a77c5c10,
    0xac94ef8b822, 0x5929df17046, 0xb253be2e08c, 0x64a77c5c11a,
    0xc94ef8b8234, 0x929df17046a, 0x253be2e08d6, 0x4a77c5c11ac]

def alternative : Array Nat :=
  #[0xffffffffffe, 0x94ef8b82358, 0x35929df1704, 0xb253be2e08c,
    0xe08d64a77c4, 0x64a77c5c11a, 0x29df17046b2, 0x17046b253be,
    0x53be2e08d64, 0x77c5c11ac94, 0xc94ef8b8234, 0xbe2e08d64a6,
    0x48830befc3c, 0x364a72cde50, 0x98641d3ddd0, 0x7c4a552296e,
    0x2ec5aeb1862, 0x434b8874fca, 0x8223d613f36, 0xad23e3685e0,
    0xdbe2e58540a, 0xe7291d89aa8, 0xe3504fd6170, 0x9d917816e68,
    0x5c71a4c4bb4, 0x317920bb53a, 0x46bab1370f0, 0x7839cb1d246,
    0x2a3ced62e18, 0xdf17046b252, 0x84d8cc494fe, 0xaa922198bde,
    0x4ef05aaa782, 0x1ba956f00dc, 0x929dd1ec922, 0x85e8277ea06,
    0xce5d335150c, 0xf0f64271aa8, 0xf988ba43992, 0x017779c38c6,
    0x2be4904f36c, 0x5004b7da6ea, 0xe53492a4c5e, 0x0d1ec69f988]

def sign (w r : ℕ) : ℤ := if w.testBit r then -1 else 1

def rows (a : Array Nat) : Matrix I I ℤ :=
  fun c r => sign a[c.val]! r.val

def score (w : Nat) : Nat → ℤ
  | 0 => 0
  | k+1 => score w k + sign w k

theorem sign_xor (w v r : ℕ) :
    sign (w ^^^ v) r = sign w r * sign v r := by
  simp only [sign, Nat.testBit_xor]
  cases w.testBit r <;> cases v.testBit r <;> decide

theorem score_eq_sum (w n : Nat) : score w n = ∑ i : Fin n, sign w i.val := by
  induction n with
  | zero => simp [score]
  | succ n ih => simp [score, Fin.sum_univ_castSucc, ih]

def dot (a : Array Nat) (i j : I) : ℤ := score (a[i.val]! ^^^ a[j.val]!) 44

theorem dot_eq (a : Array Nat) (i j : I) :
    dot a i j = ∑ r : I, rows a i r * rows a j r := by
  simp only [dot, score_eq_sum, rows, sign_xor]

theorem original_gram : ∀ i j : I, dot original i j = if i = j then 44 else 0 := by decide +kernel
theorem alternative_gram : ∀ i j : I, dot alternative i j = if i = j then 44 else 0 := by decide +kernel

def commonIndices : List Nat :=
  (List.range 44).filter fun i => alternative.contains original[i]!

theorem common_indices : commonIndices = [0,1,2,3,8,10,11,18,23,33,38,39,40] := by decide +kernel

theorem witness_product :
    |score (alternative[0]! ^^^ alternative[2]! ^^^ alternative[38]! ^^^ alternative[40]!) 44| = 28 := by
  decide +kernel

#print axioms original_gram
#print axioms alternative_gram
#print axioms common_indices
#print axioms witness_product

end PaleyUpperWords


/-! The literal order-44 upper witness lies outside Paley's ordinary class.
Two explicitly checked signed automorphisms normalize the first two columns
of every quartet, reducing the bounded computation to two pairs of columns. -/

namespace PaleyUpperWords

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Mat := Matrix I I ℤ

def four (A : Mat) (i j k l : I) : ℤ :=
  |∑ r, A i r * A j r * A k r * A l r|

private theorem abs_unit (u : ℤˣ) : |(u : ℤ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> norm_num

theorem four_invariant {A B : Mat} (e : PaleySigned.SignedRelabeling A B) (i j k l : I) :
    four B (e.rows i) (e.rows j) (e.rows k) (e.rows l) = four A i j k l := by
  let s : ℤ := e.rowSign i * e.rowSign j * e.rowSign k * e.rowSign l
  have term (r : I) :
      B (e.rows i) (e.cols r) * B (e.rows j) (e.cols r) *
          B (e.rows k) (e.cols r) * B (e.rows l) (e.cols r) =
        s * (A i r * A j r * A k r * A l r) := by
    simp only [e.entries]
    rcases Int.units_eq_one_or (e.colSign r) with h|h <;> rw [h] <;> simp [s] <;> ring
  unfold four
  rw [← e.cols.sum_comp (fun r => B (e.rows i) r * B (e.rows j) r *
    B (e.rows k) r * B (e.rows l) r)]
  simp_rw [term]
  rw [← Finset.mul_sum,abs_mul]
  simp only [s, abs_mul, abs_unit,one_mul]

def fourScore (a : Array Nat) (i j k l : I) : ℤ :=
  |score (a[i.val]! ^^^ a[j.val]! ^^^ a[k.val]! ^^^ a[l.val]!) 44|

theorem four_eq_score (a : Array Nat) (i j k l : I) :
    four (rows a) i j k l = fourScore a i j k l := by
  simp only [four, fourScore, score_eq_sum, rows, sign_xor]

private def shift (i : I) : I :=
  ⟨if i.val = 0 then 0 else i.val % 43 + 1, by split <;> omega⟩

private def inv (i : I) : I :=
  (#[1,0,43,22,15,33,18,8,7,17,20,31,40,26,34,4,21,9,6,32,10,16,3,42,29,35,13,
    39,36,24,41,11,19,5,14,25,28,38,37,27,12,30,23,2] : Array I)[i.val]!

private def twist (i : I) : ℤˣ := if (0x94ef8b8235a : Nat).testBit i.val then -1 else 1

private noncomputable def shiftAut : PaleySigned.SignedRelabeling (rows original) (rows original) where
  rows := Equiv.ofBijective shift (by constructor <;> decide +kernel)
  cols := Equiv.ofBijective shift (by constructor <;> decide +kernel)
  rowSign := fun _ => 1
  colSign := fun _ => 1
  entries := by change ∀ i j : I, rows original (shift i) (shift j) = (1:ℤ)*1*rows original i j; decide +kernel

private noncomputable def invAut : PaleySigned.SignedRelabeling (rows original) (rows original) where
  rows := Equiv.ofBijective inv (by constructor <;> decide +kernel)
  cols := Equiv.ofBijective inv (by constructor <;> decide +kernel)
  rowSign := twist
  colSign := twist
  entries := by change ∀ i j : I, rows original (inv i) (inv j) = (twist i : ℤ)*(twist j : ℤ)*rows original i j; decide +kernel

private abbrev value := four (rows original)

private theorem shift_four (m : ℕ) (i j k l : I) :
    value (shift^[m] i) (shift^[m] j) (shift^[m] k) (shift^[m] l) = value i j k l := by
  induction m generalizing i j k l with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    exact (ih _ _ _ _).trans (four_invariant shiftAut i j k l)

private def sendToFirst (i x : I) : I :=
  if i=0 then x else inv (shift^[44-i.val] x)

private theorem sends_first : ∀ i : I, sendToFirst i i = 0 := by decide +kernel
private theorem sends_second : ∀ j : I, shift^[44-j.val] j = if j=0 then 0 else 1 := by decide +kernel
private theorem fixes_zero : ∀ j : I, shift^[44-j.val] 0 = 0 := by decide +kernel

private theorem send_four (i j k l : I) :
    value (sendToFirst i i) (sendToFirst i j) (sendToFirst i k) (sendToFirst i l) = value i j k l := by
  by_cases h : i=0
  · simp [sendToFirst,h]
  · simp [sendToFirst,h]
    exact (four_invariant invAut _ _ _ _).trans (shift_four _ _ _ _ _)

private theorem zero_normal : ∀ k l : I, fourScore original 0 0 k l ≠ 28 := by decide +kernel
private theorem one_normal : ∀ k l : I, fourScore original 0 1 k l ≠ 28 := by decide +kernel

theorem original_ne_28 (i j k l : I) : four (rows original) i j k l ≠ 28 := by
  change value i j k l ≠ 28
  rw [← send_four i j k l, sends_first]
  let j' := sendToFirst i j
  rw [← shift_four (44-j'.val), fixes_zero j', sends_second j']
  unfold value
  rw [four_eq_score]
  split
  · exact zero_normal _ _
  · exact one_normal _ _

theorem inequivalent_upper_witness :
    ¬ Nonempty (PaleySigned.SignedRelabeling (rows alternative) (rows original)) := by
  rintro ⟨e⟩
  have positive : four (rows alternative) 0 2 38 40 = 28 := by
    rw [four_eq_score]
    exact witness_product
  exact original_ne_28 _ _ _ _ ((four_invariant e 0 2 38 40).trans positive)

private def negateFinite (i : I) : I :=
  ⟨if i.val=0 then 0 else ((44-i.val) % 43)+1, by split <;> omega⟩

private def infinitySign (i : I) : ℤˣ := if i=0 then -1 else 1

noncomputable def paley_transpose :
    PaleySigned.SignedRelabeling (rows original).transpose (rows original) where
  rows := Equiv.ofBijective negateFinite (by constructor <;> decide +kernel)
  cols := Equiv.ofBijective negateFinite (by constructor <;> decide +kernel)
  rowSign := infinitySign
  colSign := infinitySign
  entries := by
    change ∀ i j : I, rows original (negateFinite i) (negateFinite j) =
      (infinitySign i : ℤ)*(infinitySign j : ℤ)*rows original j i
    decide +kernel

theorem inequivalent_upper_witness_transpose :
    ¬ Nonempty (PaleySigned.SignedRelabeling (rows alternative) (rows original).transpose) := by
  rintro ⟨e⟩
  have positive : four (rows alternative) 0 2 38 40 = 28 := by
    rw [four_eq_score]
    exact witness_product
  exact original_ne_28 _ _ _ _ <|
    (four_invariant paley_transpose _ _ _ _).trans ((four_invariant e 0 2 38 40).trans positive)

#print axioms four_invariant
#print axioms original_ne_28
#print axioms inequivalent_upper_witness
#print axioms paley_transpose
#print axioms inequivalent_upper_witness_transpose

-- With columns indexed by their corresponding row signatures, a row signing
-- turns the alternative into a symmetric matrix.
private def columnOfRow (i : I) : I :=
  (#[8,7,2,0,30,19,16,31,10,41,11,29,25,40,15,34,21,20,1,37,17,26,
     39,4,23,22,42,28,36,18,14,32,35,6,12,27,24,13,5,3,9,43,38,33] : Array I)[i.val]!

private def rowOfColumn (i : I) : I :=
  (#[3,18,2,39,23,38,33,1,0,40,8,10,34,37,30,14,6,20,29,5,17,16,25,24,
     36,12,21,35,27,11,4,7,31,43,15,32,28,19,42,22,13,9,26,41] : Array I)[i.val]!

private def rowOrientation (i : I) : ℤˣ :=
  if (0x53be2e08d64 : Nat).testBit i.val then -1 else 1

def symmetricRepresentative (i j : I) : ℤ :=
  (rowOrientation i : ℤ) * rows alternative (columnOfRow j) i

theorem alternative_symmetric : ∀ i j : I, symmetricRepresentative i j = symmetricRepresentative j i := by
  decide +kernel

noncomputable def alternative_to_symmetric :
    PaleySigned.SignedRelabeling (rows alternative) symmetricRepresentative where
  rows := Equiv.ofBijective rowOfColumn (by constructor <;> decide +kernel)
  cols := Equiv.refl I
  rowSign := fun _ => 1
  colSign := rowOrientation
  entries := by
    change ∀ i j : I, symmetricRepresentative (rowOfColumn i) j =
      (1 : ℤ) * (rowOrientation j : ℤ) * rows alternative i j
    decide +kernel

#print axioms alternative_symmetric
#print axioms alternative_to_symmetric

end PaleyUpperWords

/-! The packed table holds the number of ordered completions (k,l) of a
given pair (i,j) to a score-20 quartet. Its entries are predictions only:
for each unordered pair a separate theorem enumerates all 44 squared
possibilities by kernel reduction. Generating separate declarations bounds
the live memory used by the kernel. Symmetry handles the reverse pairs. -/

namespace PaleyQuartetCounts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def populationTable : Nat :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def octet (w : Nat) : Nat := (populationTable >>> (4 * (w % 256))) &&& 15

def population44 (w : Nat) : Nat :=
  octet w + octet (w >>> 8) + octet (w >>> 16) + octet (w >>> 24) +
    octet (w >>> 32) + octet ((w >>> 40) % 16)


def words : Array Nat := #[0xffffffffffe,0x94ef8b82358,0x35929df1704,0xb253be2e08c,0xe08d64a77c4,0x64a77c5c11a,0x29df17046b2,0x17046b253be,0x53be2e08d64,0x77c5c11ac94,0xc94ef8b8234,0xbe2e08d64a6,0x48830befc3c,0x364a72cde50,0x98641d3ddd0,0x7c4a552296e,0x2ec5aeb1862,0x434b8874fca,0x8223d613f36,0xad23e3685e0,0xdbe2e58540a,0xe7291d89aa8,0xe3504fd6170,0x9d917816e68,0x5c71a4c4bb4,0x317920bb53a,0x46bab1370f0,0x7839cb1d246,0x2a3ced62e18,0xdf17046b252,0x84d8cc494fe,0xaa922198bde,0x4ef05aaa782,0x1ba956f00dc,0x929dd1ec922,0x85e8277ea06,0xce5d335150c,0xf0f64271aa8,0xf988ba43992,0x17779c38c6,0x2be4904f36c,0x5004b7da6ea,0xe53492a4c5e,0xd1ec69f988]
def packed : Array Nat := #[0x59681a61661061661c39a39821878a51039671a60a51c61458c312494414610580,0x59039659c51269639659049861061e5225a639449461e69649a28c51869250e016,0x58c51c69659430a51231638e38e51049041259469059261651430e58e38c500390,0x61669e39e69461e69a7226103145967a661a69a69a79859e69869271269c014518,0x69649649a40e61c69a70e49069258e29251671641661471c49059a51240070c494,0x49c51661c31461461871461c49249251662069669841460e51269c41201068e690,0x51881a41051669849469649861a69069259648c68e29241631651270049248e614,0x61431059468e49469081260c39840c30e39849c71471c51641269001c414716512,0x61448c61a29479a68a41059261a61040e51450e40c51a29438e40041271a48e312,0x58c69841a41660a71259a41281048a51472061251651251249401069469668c28c,0x49481221639069660e78a49251a51638c52231c51849679650050e49649061468c,0x49061849c69259240c4963184a440e79659459088e60e48c01448e40c512694496,0x51461451850e69259a69c49679e61a52249289061c59698031649459639c796594,0x59a61459e59438e6a281841871a91c51879461e39a61a02649e50a51061c598698,0x59a70c39861468e514618a1e79e61651c59e39059490069639649a71251461279c,0x30e69461639059a31079e594a9619269689859841c02461661251470a418796614,0x49069869639051c49691251a61859250c59c60840071469c39858c50e61669050a,0x61251831639639259c49a78c39869631249a59c01041639889451071a69069a498,0x29851451c60e30e39282439662060a41c39c70070861079041c48e70c59669451a,0x61261259451c59059a81c59269268c81261801c59858e62258c61449269c69639c,0x70e39089651a69849e8a069e8a26a061870061c69c61e512522814616816692996,0x31659c71251661239481859a69c8184a401c60e49689679259471439661461058e,0x41871269a41451439849a59e81469480091849c48c59c62258c50e392592990890,0x60a91851a58e48c596792b1269c41802049881031469451478e51031a50a792514,0x28841049441241659671449681680061462030a59249671a39629031048e59078a,0x38e51259a4926926149a051a6a202041a81a69869619891841449841a49659461e,0x51231049c81438e41c91c6147008967147224a061859e69e91a41a61a49250e418,0x58c39450c69c61449862051801c6a06a06a2698398a9e71e49481839849a30e608,0x41648c29641c59241a70e50061469649e69e49631a51e61661249231871040e618,0x49048e59659261262261e014518512b1659a58e7945a841231241661261260e48e,0x29269851411629859868078e81c81449a62072469279861c58a69049650e89641a,0x41671291469849a32201a61c62499c7928228204a479881a49e59081a71c70c58e,0x51849641c41431420089889a61c51659851e69271641489a30e48a41461a69259c,0x30e28e51448e49800831661049061658e39258e59231469641871a69261a694398,0x31051831031058061469849250e49631449840e49c68e39249629a51851c78a596,0x59a48e49c51e01648c48a61660e69049461a58c39459a39a59a61e49a61860c698,0x58a50c29840079039461649c71449239459a70e59041450e49059439650e514490,0x48c51251201050c4906845906a049059051451838e39859468e40a694310696518,0x49651458049871051c51459631c69469a49651c59659879871669a51071a796716,0x81031401650a48c51091458a51259251a72259431a60e59448841859061239a598,0x59858051448c39839649838c51049061271049461850c51461260c41a59679c59a,0x51a01631451449429271a49238c51091c58e61451a69c6186206923205126943a0,0x48069841630a69039859241631238829858e49849039a69441431451871658c416,0x1251681249658c31440a49059438a61031c60a61231659449259861449a616596]

def table (i j : Nat) : Nat := (packed[i]! >>> (6*j)) &&& 63

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

def indicator (i j k l : Nat) : Nat :=
  let t := population44 (words[i]! ^^^ words[j]! ^^^ words[k]! ^^^ words[l]!)
  if t == 12 || t == 32 then 1 else 0

def pair (i j : Nat) : Nat := total (fun k => total (indicator i j k) 44) 44

private theorem pair_comm (i j : Nat) : pair i j = pair j i := by
  unfold pair indicator
  rw [Nat.xor_comm (words[i]!) (words[j]!)]

private theorem table_comm : ∀ i j : Fin 44, table i.val j.val = table j.val i.val := by
  decide +kernel

def Below (p : Nat → Prop) : Nat → Prop
  | 0 => True
  | n+1 => Below p n ∧ p n

theorem below_at {p : Nat → Prop} {n : Nat} (h : Below p n) (i : Nat) (hi : i < n) : p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

open Lean Elab Command
run_cmd
  let mut compiledRows ← `(True.intro)
  for i in [:44] do
    let a := Syntax.mkNumLit (toString i)
    let mut entries ← `(True.intro)
    for j in [:44] do
      let b := Syntax.mkNumLit (toString j)
      let name := mkIdent (Name.mkSimple s!"entry_{i}_{j}")
      if i ≤ j then
        elabCommand (← `(theorem $name : pair $a $b = table $a $b := by decide +kernel))
      else
        let other := mkIdent (Name.mkSimple s!"entry_{j}_{i}")
        elabCommand (← `(theorem $name : pair $a $b = table $a $b :=
          (pair_comm $a $b).trans (Eq.trans $other (table_comm ($b : Fin 44) ($a : Fin 44)))))
      entries ← `(And.intro $entries $name)
    let row := mkIdent (Name.mkSimple s!"row_{i}")
    elabCommand (← `(theorem $row : Below (fun j => pair $a j = table $a j) 44 := $entries))
    compiledRows ← `(And.intro $compiledRows $row)
  let name := mkIdent `allRows
  elabCommand (← `(theorem $name : Below (fun i => Below (fun j => pair i j = table i j) 44) 44 := $compiledRows))
theorem pair_table (i j : Fin 44) : pair i.val j.val = table i.val j.val :=
  below_at (below_at allRows i.val i.isLt) j.val j.isLt

#print axioms pair_table
end PaleyQuartetCounts

/-! Kernel-checkable population counts for 44 signed incidences. Each nibble
of the table gives the population count of one possible eight-bit value. -/

namespace PaleyQuartetArithmetic

def sign (w r : ℕ) : ℤ := if w.testBit r then -1 else 1

def score (w : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => score w k + sign w k

private def populationTable : ℕ :=
  0x8776766576656554766565546554544376656554655454436554544354434332766565546554544365545443544343326554544354434332544343324332322176656554655454436554544354434332655454435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110

def octet (w : ℕ) : ℕ := (populationTable >>> (4 * (w % 256))) &&& 15

def population44 (w : ℕ) : ℕ :=
  octet w + octet (w >>> 8) + octet (w >>> 16) + octet (w >>> 24) +
    octet (w >>> 32) + octet ((w >>> 40) % 16)

private theorem low_bits (w n k : ℕ) (hk : k ≤ n) : score (w % 2^n) k = score w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkn : k < n := by omega
    simp only [score, ih (by omega), sign, Nat.testBit_mod_two_pow, decide_eq_true hkn,
      Bool.true_and]

private theorem divide_score (w n k : ℕ) : score w (n+k) = score w n + score (w >>> n) k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    change score w (n+k) + sign w (n+k) =
      score w n + (score (w >>> n) k + sign (w >>> n) k)
    rw [ih]
    simp only [sign, Nat.testBit_shiftRight, add_assoc]

private theorem bytes_checked : ∀ b : Fin 256, score b 8 = 8 - 2 * (octet b : ℤ) := by
  decide +kernel

private theorem nibbles_checked : ∀ b : Fin 16, score b 4 = 4 - 2 * (octet b : ℤ) := by
  decide +kernel

private theorem byte_eq (w : ℕ) : score w 8 = 8 - 2 * (octet w : ℤ) := by
  have hm : score (w%256) 8 = score w 8 := low_bits w 8 8 (by omega)
  rw [← hm]
  simpa only [octet, Nat.mod_mod] using bytes_checked ⟨w%256, Nat.mod_lt _ (by decide)⟩

private theorem nibble_eq (w : ℕ) : score w 4 = 4 - 2 * (octet (w%16) : ℤ) := by
  have hm : score (w%16) 4 = score w 4 := low_bits w 4 4 (by omega)
  rw [← hm]
  exact nibbles_checked ⟨w%16, Nat.mod_lt _ (by decide)⟩

theorem score_fast (w : ℕ) : score w 44 = 44 - 2 * (population44 w : ℤ) := by
  rw [show score w 44 = score w 40 + score (w >>> 40) 4 from divide_score w 40 4,
      show score w 40 = score w 32 + score (w >>> 32) 8 from divide_score w 32 8,
      show score w 32 = score w 24 + score (w >>> 24) 8 from divide_score w 24 8,
      show score w 24 = score w 16 + score (w >>> 16) 8 from divide_score w 16 8,
      show score w 16 = score w 8 + score (w >>> 8) 8 from divide_score w 8 8]
  simp only [byte_eq, nibble_eq, population44, Nat.cast_add]
  ring

#print axioms score_fast

end PaleyQuartetArithmetic

/-! A single integer per label can certify rigidity of a quartet relation.
Use ordered quartets here so invariance follows by three independent
reindexings of finite sums. -/

namespace PaleyQuartetWeight

variable {X : Type*} [Fintype X]

def degree (f : X → X → X → X → ℕ) (i : X) : ℕ :=
  ∑ j, ∑ k, ∑ l, f i j k l

def weight (f : X → X → X → X → ℕ) (i : X) : ℕ :=
  ∑ j, ∑ k, ∑ l, f i j k l * degree f j

private theorem permuteSum (e : X ≃ X) (f : X → X → X → ℕ) :
    (∑ j, ∑ k, ∑ l, f (e j) (e k) (e l)) = ∑ j, ∑ k, ∑ l, f j k l := by
  calc
    _ = ∑ j, ∑ k, ∑ l, f (e j) (e k) l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      exact e.sum_comp _
    _ = ∑ j, ∑ k, ∑ l, f (e j) k l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact e.sum_comp (fun k => ∑ l, f (e j) k l)
    _ = _ := e.sum_comp (fun j => ∑ k, ∑ l, f j k l)

theorem degree_transport (e : X ≃ X) (f g : X → X → X → X → ℕ)
    (h : ∀ i j k l, g (e i) (e j) (e k) (e l) = f i j k l) (i : X) :
    degree g (e i) = degree f i := by
  unfold degree
  rw [← permuteSum e (g (e i))]
  simp_rw [h]

theorem weight_transport (e : X ≃ X) (f g : X → X → X → X → ℕ)
    (h : ∀ i j k l, g (e i) (e j) (e k) (e l) = f i j k l) (i : X) :
    weight g (e i) = weight f i := by
  unfold weight
  rw [← permuteSum e (fun j k l => g (e i) j k l * degree g j)]
  simp_rw [h, degree_transport e f g h]

theorem fixes_labels (e : X ≃ X) (f : X → X → X → X → ℕ)
    (h : ∀ i j k l, f (e i) (e j) (e k) (e l) = f i j k l)
    (separate : Function.Injective (weight f)) : ∀ i, e i = i :=
  fun i => separate (weight_transport e f f h i)

#print axioms fixes_labels

end PaleyQuartetWeight

namespace PaleyQuartetRigidity

open PaleyUpperWords

set_option maxRecDepth 100000

private abbrev A := rows alternative
private abbrev Signed (M N : Mat) := PaleySigned.SignedRelabeling M N
private abbrev T := PaleyQuartetCounts.table

private def hit (M : Mat) (i j k l : I) : ℕ := if four M i j k l = 20 then 1 else 0
private def labelWeight (M : Mat) := PaleyQuartetWeight.weight (hit M)

private theorem same_score (w n : ℕ) : score w n = PaleyQuartetArithmetic.score w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [score, PaleyQuartetArithmetic.score, ih]
    rfl

private theorem scoreTest (n : ℕ) :
    (if |44 - 2 * (n : ℤ)| = 20 then 1 else 0 : ℕ) =
    (if (n == 12 || n == 32) then 1 else 0) := by
  have test : |44 - 2 * (n : ℤ)| = 20 ↔ n = 12 ∨ n = 32 := by
    by_cases pos : 0 ≤ 44 - 2 * (n : ℤ)
    · rw [abs_of_nonneg pos]
      omega
    · rw [abs_of_neg (lt_of_not_ge pos)]
      omega
  simp only [test, Bool.or_eq_true, beq_iff_eq]

private theorem literal_hit (i j k l : I) :
    hit A i j k l = PaleyQuartetCounts.indicator i.val j.val k.val l.val := by
  unfold hit
  rw [four_eq_score]
  unfold fourScore
  rw [same_score, PaleyQuartetArithmetic.score_fast, scoreTest]
  rfl

private theorem total_sum (f : ℕ → ℕ) (n : ℕ) :
    PaleyQuartetCounts.total f n = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => simp [PaleyQuartetCounts.total]
  | succ n ih => simp [PaleyQuartetCounts.total, Fin.sum_univ_castSucc, ih]

private def pairCount (M : Mat) (i j : I) := ∑ k, ∑ l, hit M i j k l

private theorem literal_pair (i j : I) : pairCount A i j = T i.val j.val := by
  calc
    pairCount A i j = PaleyQuartetCounts.pair i.val j.val := by
      unfold pairCount PaleyQuartetCounts.pair
      simp_rw [literal_hit, total_sum]
    _ = T i.val j.val := PaleyQuartetCounts.pair_table i j

private def degrees : Array ℕ :=
  #[888,918,774,1062,894,930,882,870,810,870,864,852,984,1026,996,948,
    894,906,900,966,1104,972,966,930,834,990,1008,996,894,924,966,1104,
    936,822,828,906,822,810,984,864,864,924,804,834]

private def weights : Array ℕ :=
  #[816600,849348,712056,972612,825324,856740,811164,801636,745992,806712,
    800388,785556,908436,944724,917616,878292,830232,831204,836628,890040,
    1012812,898872,895068,860976,778788,915960,931176,917580,827580,854316,
    896916,1016784,869976,754524,764436,830784,761748,750468,902856,799392,
    792648,848856,743868,767100]

private theorem sum_degrees : ∀ i : I, PaleyQuartetCounts.total (T i.val) 44 = degrees[i.val]! := by
  decide +kernel

private theorem sum_weights : ∀ i : I,
    PaleyQuartetCounts.total (fun j => T i.val j * degrees[j]!) 44 = weights[i.val]! := by
  decide +kernel

private theorem degree_exact (i : I) : PaleyQuartetWeight.degree (hit A) i = degrees[i.val]! := by
  change (∑ j, pairCount A i j) = _
  simp_rw [literal_pair]
  exact (total_sum _ _).symm.trans (sum_degrees i)

private theorem weight_by_pairs (f : I → I → I → I → ℕ) (p : I → I → ℕ) (d : I → ℕ)
    (hp : ∀ i j, (∑ k, ∑ l, f i j k l) = p i j)
    (hd : ∀ j, PaleyQuartetWeight.degree f j = d j) (i : I) :
    PaleyQuartetWeight.weight f i = ∑ j, p i j * d j := by
  unfold PaleyQuartetWeight.weight
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd j, ← hp i j]
  simp only [Finset.sum_mul]

private theorem weight_exact (i : I) : labelWeight A i = weights[i.val]! := by
  have finite : (∑ j : I, T i.val j.val * degrees[j.val]!) = weights[i.val]! :=
    (total_sum (fun j => T i.val j * degrees[j]!) 44).symm.trans (sum_weights i)
  exact (weight_by_pairs (hit A) (fun i j => T i.val j.val) (fun j => degrees[j.val]!)
    literal_pair degree_exact i).trans finite

private theorem different : Function.Injective (fun i : I => weights[i.val]!) := by decide +kernel

theorem alternative_weights_injective : Function.Injective (labelWeight A) := by
  intro i j eq
  apply different
  simpa only [weight_exact] using eq

private theorem transport {M N : Mat} (e : Signed M N) (i : I) :
    labelWeight N (e.rows i) = labelWeight M i := by
  have edge (a b c d : I) : hit N (e.rows a) (e.rows b) (e.rows c) (e.rows d) = hit M a b c d :=
    congrArg (fun value : ℤ => if value = 20 then (1 : ℕ) else 0) (four_invariant e a b c d)
  exact PaleyQuartetWeight.weight_transport e.rows (hit M) (hit N) edge i

private theorem injective_transport {M N : Mat} (e : Signed M N) :
    Function.Injective (labelWeight M) ↔ Function.Injective (labelWeight N) := by
  constructor
  · intro old i j equal
    obtain ⟨i,rfl⟩ := e.rows.surjective i
    obtain ⟨j,rfl⟩ := e.rows.surjective j
    exact congrArg e.rows (old ((transport e i).symm.trans (equal.trans (transport e j))))
  · intro new i j equal
    exact e.rows.injective (new ((transport e i).trans (equal.trans (transport e j).symm)))

private def transposed {M N : Mat} (e : Signed M N) : Signed M.transpose N.transpose where
  rows := e.cols
  cols := e.rows
  rowSign := e.colSign
  colSign := e.rowSign
  entries := fun i j => by
    change N (e.rows j) (e.cols i) = (e.colSign i : ℤ) * (e.rowSign j : ℤ) * M j i
    rw [e.entries, mul_comm (e.rowSign j : ℤ) (e.colSign i : ℤ)]

theorem alternative_transpose_weights_injective : Function.Injective (labelWeight A.transpose) := by
  have sym : Matrix.transpose (symmetricRepresentative : Mat) = symmetricRepresentative :=
    Matrix.ext fun i j => alternative_symmetric j i
  apply (injective_transport (transposed alternative_to_symmetric)).mpr
  rw [sym]
  exact (injective_transport alternative_to_symmetric).mp alternative_weights_injective

def scalar (M : Mat) (s : ℤˣ) : Signed M M where
  rows := Equiv.refl _
  cols := Equiv.refl _
  rowSign := fun _ => s
  colSign := fun _ => s
  entries := by
    intro i j
    rcases Int.units_eq_one_or s with rfl|rfl <;> simp

theorem alternative_automorphisms (e : Signed A A) : e = scalar A 1 ∨ e = scalar A (-1) := by
  have rf (i : I) : e.rows i = i := alternative_weights_injective (transport e i)
  have cf (j : I) : e.cols j = j := alternative_transpose_weights_injective (transport (transposed e) j)
  have full (i j : I) : A i j ≠ 0 := by simp only [rows, sign]; split <;> decide
  have agree (i j : I) : e.rowSign i = e.colSign j := by
    have eq := e.entries i j
    rw [rf,cf] at eq
    have signs : (1 : ℤ) = (e.rowSign i : ℤ) * (e.colSign j : ℤ) :=
      mul_right_cancel₀ (full i j) (by simpa only [one_mul] using eq)
    rcases Int.units_eq_one_or (e.rowSign i) with hr|hr <;>
      rcases Int.units_eq_one_or (e.colSign j) with hc|hc <;> rw [hr,hc] at signs ⊢ <;>
      norm_num at signs
  let s := e.rowSign 0
  have rs (i : I) : e.rowSign i = s := (agree i 0).trans (agree 0 0).symm
  have cs (j : I) : e.colSign j = s := (agree 0 j).symm
  have he : e = scalar A s :=
    PaleySigned.SignedRelabeling.ext (Equiv.ext rf) (Equiv.ext cf) (funext rs) (funext cs)
  rcases Int.units_eq_one_or s with hs|hs
  · exact Or.inl (by simpa only [hs] using he)
  · exact Or.inr (by simpa only [hs] using he)

theorem two_distinct : scalar A 1 ≠ scalar A (-1) := by
  intro h
  have hs := congrArg (fun e : Signed A A => (e.rowSign (0:I) : ℤ)) h
  norm_num [scalar] at hs

#print axioms alternative_weights_injective
#print axioms alternative_transpose_weights_injective
#print axioms alternative_automorphisms
#print axioms two_distinct

end PaleyQuartetRigidity

/-! Identify the literal array used by the kernel with the Paley construction
over the projective line over F₄₃.  Label 0 means infinity and labels 1–43
mean 0–42. The orientation matches the signed determinant in the source. -/

namespace PaleyUpperWords

private def coordinates (i : I) : ℤ × ℤ :=
  if i = 0 then (1, 0) else (i.val - 1, 1)

def residue43 (x : ℤ) : Prop :=
  ∃ t : Fin 43, ((t.val : ℤ) ^ 2) % 43 = x % 43

instance (x : ℤ) : Decidable (residue43 x) := by unfold residue43; infer_instance

def paley43Entry (column row : I) : ℤ :=
  let (a, b) := coordinates column
  let (c, d) := coordinates row
  if row = column ∨ residue43 (c*b - d*a) then 1 else -1

private def entryMatches (i j : I) : Prop := rows original i j = paley43Entry i j
private instance (i : I) : DecidablePred (entryMatches i) :=
  fun j => Int.decEq (rows original i j) (paley43Entry i j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem original_is_paley43 : ∀ column row : I, rows original column row = paley43Entry column row := by
  change ∀ i j : I, entryMatches i j
  decide +kernel

#print axioms original_is_paley43

theorem inequivalent_paley43 :
    ¬ Nonempty (PaleySigned.SignedRelabeling (rows alternative) paley43Entry) := by
  have h : rows original = paley43Entry := Matrix.ext fun i j => original_is_paley43 i j
  rw [← h]
  exact inequivalent_upper_witness

#print axioms inequivalent_paley43

end PaleyUpperWords
