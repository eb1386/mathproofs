module
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic
@[expose] public section

namespace AdjointZero

abbrev Word := Fin 128
def words : List Word := List.finRange 128

/-- Seven coordinates are indexed from the least significant bit. -/
def dot (x y : Word) : Bool :=
  let m := x.val &&& y.val
  m.testBit 0 ^^ m.testBit 1 ^^ m.testBit 2 ^^ m.testBit 3 ^^ m.testBit 4 ^^ m.testBit 5 ^^ m.testBit 6

def value (x : Word) : Word :=
  (#[0,0,0,1,0,2,4,7,0,4,6,3,8,14,10,13,0,8,16,25,32,42,52,63,64,76,86,91,104,102,122,117,0,16,24,9,64,82,92,79,97,117,127,106,41,63,51,36,42,50,34,59,74,80,70,93,11,23,5,24,99,125,105,118,0,64,44,109,53,119,29,94,69,1,111,42,120,62,86,17,110,38,82,27,123,49,67,8,107,39,81,28,118,56,72,7,111,63,91,10,26,72,42,121,75,31,121,44,54,96,0,87,43,115,15,86,126,36,94,5,79,19,109,48,18,76,52,107] : Array Word).getD x.val 0

def coefficients : List (Fin 7 × Fin 7 × Word) :=
  [(0,1,1),(0,2,2),(0,3,4),(0,4,8),(0,5,16),(0,6,64),(1,2,4),(1,3,6),(1,4,16),(1,5,24),(1,6,44),(2,3,8),(2,4,32),(2,5,64),(2,6,53),(3,4,64),(3,5,97),(3,6,69),(4,5,42),(4,6,110),(5,6,111)]

/-- A sum over F₂ of vector coefficients times products of distinct input bits. -/
def evaluateQuadratic (terms : List (Fin 7 × Fin 7 × Word)) (x : Word) : Word :=
  terms.foldl (fun acc term =>
    if x.val.testBit term.1 && x.val.testBit term.2.1 then acc ^^^ term.2.2 else acc) 0

def quadraticANF (f : Word → Word) : Prop :=
  ∃ terms : List (Fin 7 × Fin 7 × Word), (∀ t ∈ terms, t.1 < t.2.1) ∧ ∀ x, f x = evaluateQuadratic terms x

def derivative (f : Word → Word) (a x : Word) : Word := f (x ^^^ a) ^^^ f x

/-- Literal cardinality of the derivative fiber, including both x and x+a. -/
def APN (f : Word → Word) : Prop :=
  ∀ a : Word, a ≠ 0 → ∀ b : Word, ((words.map (derivative f a)).count b) ≤ 2

/-- A restricted graph triple with xor-zero input has increasing coordinates
x < y < x xor y. The output stored here is the triple output xor F(0). -/
def graphLabels (f : Word → Word) (u : Word) : List Word :=
  let h := words.filter (fun x => !(dot u x))
  h.flatMap fun x => h.filterMap fun y =>
    let z := x ^^^ y
    if x < y ∧ y < z ∧ !(dot u z) = true then some (f 0 ^^^ f x ^^^ f y ^^^ f z) else none

def multiplicity (f : Word → Word) (u v : Word) : ℕ := (graphLabels f u).count v

def adjointTable (u : Word) : Word :=
  (#[0,106,81,27,28,97,102,59,118,96,119,65,110,111,68,101,99,53,57,79,99,34,18,115,43,1,33,43,47,18,14,19,121,79,107,125,95,126,102,103,68,14,6,108,102,59,15,114,43,33,50,24,17,12,35,30,40,94,97,55,22,119,116,53,16,68,119,3,8,75,68,39,35,11,20,28,63,0,35,60,44,68,64,8,40,87,111,48,33,53,29,41,33,34,54,21,66,74,102,78,96,127,111,80,58,78,78,26,28,127,67,0,79,123,96,116,113,82,117,118,9,65,118,30,51,108,103,24] : Array Word).getD u.val 0

/-- Definition 5.1. Its conditions involve only nonzero input and output masks. -/
def isAdjoint (f eps : Word → Word) : Prop :=
  ∀ u : Word, u ≠ 0 → ∀ v : Word, v ≠ 0 → dot v (eps u) = decide (multiplicity f u v % 2 = 0)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem quadratic : quadraticANF value :=
  ⟨coefficients, by decide +kernel, by decide +kernel⟩

theorem zero_and_nonlinear : value 0 = 0 ∧ value 1 ^^^ value 2 ≠ value (1 ^^^ 2) := by decide +kernel

/-- At each output label, record whether it has appeared at least once, twice,
or three times. The three exact count comparisons are proved below. -/
private def thresholds : List Word → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | x :: xs =>
    let s := thresholds xs
    let bit := 2 ^ x.val
    (s.1 ||| bit, s.2.1 ||| (s.1 &&& bit), s.2.2 ||| (s.2.1 &&& bit))

private theorem threshold_bits (xs : List Word) (v : Word) :
    (thresholds xs).1.testBit v.val = decide (1 ≤ xs.count v) ∧
    (thresholds xs).2.1.testBit v.val = decide (2 ≤ xs.count v) ∧
    (thresholds xs).2.2.testBit v.val = decide (3 ≤ xs.count v) := by
  induction xs with
  | nil => simp [thresholds]
  | cons x xs ih =>
    rcases ih with ⟨one,two,three⟩
    simp only [thresholds, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, one,two,three]
    by_cases h : x = v
    · subst x
      simp only [List.count_cons_self, decide_true, Bool.or_true, Bool.and_true]
      generalize xs.count v = k
      rcases k with _ | (_ | (_ | k)) <;> simp
    · have val : x.val ≠ v.val := fun e => h (Fin.ext e)
      simp [val, h]


/-- Each occurrence toggles one output bit. -/
def parityMask : List Word → ℕ
  | [] => 0
  | x :: xs => (2 ^ x.val) ^^^ parityMask xs

theorem testBit_parityMask (xs : List Word) (v : Word) :
    (parityMask xs).testBit v.val = decide (xs.count v % 2 = 1) := by
  induction xs with
  | nil => simp [parityMask]
  | cons x xs ih =>
    by_cases h : x = v
    · subst x
      simp only [parityMask, Nat.testBit_xor, Nat.testBit_two_pow_self, ih, List.count_cons_self]
      by_cases e : xs.count v % 2 = 1 <;> simp [e] <;> omega
    · have hv : x.val ≠ v.val := fun e => h (Fin.ext e)
      simp [parityMask, Nat.testBit_xor, Nat.testBit_two_pow_of_ne hv, ih, h]

def parityCertificate (u : Word) : ℕ :=
  (#[0,271431459948134148425328213511118244914,113429186379523348234186044497682126164,203903578609826119576272704097730586264,21189440154482961829104654972443750414,113427455666722208659212981673672398164,260215927603479209552675932841749758914,136378788326834184271283477159224960664,80069188138557046302105696230591742914,340282366841710300949110269842519228414,200165181901106626874881172877648226664,226854911280625642302767490263275623764,80767410089000187590239442131853982914,199932441250958913112169924243894146664,320265757102059730302193679870744006414,220182707984363663854458764341365024164,204169420136717445575171896941211130264,220181180861531556975769099708164384164,226411842016527644165693681310316014164,140349925656106914894738567591767938664,204169420136717445575171896941211130264,272225893489213873273209129830936949554,272222778206171822038257278988055229234,136113985227746850569400918665884768664,203904608956357537299894911574948275864,113427455640312821154458202477256070484,226854911254216254810310540446469018964,203904608956357537299894911574948275864,140349925669979550347974708546121602664,272222778206171822038257278988055229234,80767410047382281211151171413765995714,136113985211901701629497311958493731224,113870524904410819303781803146819054164,140349925656106914894738567591767938664,136377757964580926167140333784139392664,219791764539344301521015686570941504164,199931532121666485708973957390815106664,259512229402444357352478392854987422914,260215927603479209552675932841749758914,140116268746132572458024427340595554664,320265757102059730302193679870744006414,80767410047382281211151171413765995714,260215927645423530883757052741940396994,319097472412917638634100406355934310414,260215927603479209552675932841749758914,136378788326834184271283477159224960664,199932441264831548571866014483256809064,272222778158636375218546458865882116914,203904608956357537299894911574948275864,226854911254216254810310540446469018964,68059588762302088233760439891632337714,338953159207253670954614305625116508414,226853180541415115235337289978201396564,319097472482280815932580857552747622414,136112946784221017884513361677533157784,259512229444060993673236892961948318914,338958310939910759572725343011204956414,80770137476877469799827342691091102914,113427455666722208659212981673672398164,140117185019831836585238226120515938664,80069188096614004990596149063968408514,200165181901106626874881172877648226664,320261175663656207447656649524704710414,220181180861531556975769099708164384164,5192217631581220737344928932233214,320265757102059730302193679870744006414,200165181901106626874881172877648226664,204169420152563078078024764459060926872,1324055902416102970674609367438786814,203904608972079857480229204656549095064,320265757102059730302193679870744006414,200166098174805891008605487867370236264,136112946784221017884513361677533157784,136377757948858605979484764846195041944,320261175733561276300172561469076934414,21189440154482961829104654972443750414,199931532107794273608514209501171586664,340282366920938463463374607431768211454,136112946784221017884513361677533157784,319092926697094441115821832642321510414,21184894508020824813124327867071590414,320265757102059730302193679870744006414,18446744073709551614,1324055902416102970674609367438786814,338958310939910759572725343011204956414,140117185005850822821245460600365410664,199932441250958913112169924243894146664,340277174624081137561565410089637052414,226854911254216254810310540446469018964,220181180861531556975769099708164384164,219791764562464655032548186630364224164,113868807633988722451341290617443822164,226854911254216254810310540446469018964,272225893489213873273209129830936949554,260213178782381417171034536501988606914,120101186036105216875525551131486496164,272225893536750770759631639501188838194,68850906925637354486061600893889137714,260215927603479209552675932841749758914,259514956873556182242533512088232606914,340282366841710300949110269842519228414,140350834813144189858090274002849666664,199932441250958913112169924243894146664,340277174703306882224191081370490044414,271428368861374374112898783385861540914,259514956873556182242533512088232606914,259514956873556182242533512088232606914,68853998012398568197931102570344664114,21189440154482961829104654972443750414,140350834813144189858090274002849666664,136112946768375385389039191787449194904,340282366920938463463374607431768211454,140349925656106914894738567591767938664,203903578594104279188430604057323136664,340282366841710300949110269842519228414,320261175663656207447656649524704710414,226853180515006533668831278799216334164,68059588714766641436185037123120542514,120101186059406906493030855112943904164,80069188138557046302105696230591742914,226413559313153607985358201832032545364,226854911280625642302767490263275623764,80069188138557046302105696230591742914,259512229444060993673236892961948318914,204168381693191612897662924990634695064,319097472412917638634100406355934310414,140116268746132572458024427340595554664,338953159207253670954614305625116508414] : Array ℕ).getD u.val 0

private def packedIndex (block : Fin 32) (i : Fin 4) : Word :=
  ⟨block.val * 4 + i.val, by omega⟩

private abbrev CertifiedRow (u : Word) :=
  u ≠ 0 → (thresholds (words.map (derivative value u))).2.2 = 0 ∧
    parityMask (graphLabels value u) = parityCertificate u ∧
    ∀ v : Word, v ≠ 0 → dot v (adjointTable u) = !((parityCertificate u).testBit v.val)

private theorem block00 : ∀ i : Fin 4, CertifiedRow (packedIndex 0 i) := by decide +kernel
private theorem block01 : ∀ i : Fin 4, CertifiedRow (packedIndex 1 i) := by decide +kernel
private theorem block02 : ∀ i : Fin 4, CertifiedRow (packedIndex 2 i) := by decide +kernel
private theorem block03 : ∀ i : Fin 4, CertifiedRow (packedIndex 3 i) := by decide +kernel
private theorem block04 : ∀ i : Fin 4, CertifiedRow (packedIndex 4 i) := by decide +kernel
private theorem block05 : ∀ i : Fin 4, CertifiedRow (packedIndex 5 i) := by decide +kernel
private theorem block06 : ∀ i : Fin 4, CertifiedRow (packedIndex 6 i) := by decide +kernel
private theorem block07 : ∀ i : Fin 4, CertifiedRow (packedIndex 7 i) := by decide +kernel
private theorem block08 : ∀ i : Fin 4, CertifiedRow (packedIndex 8 i) := by decide +kernel
private theorem block09 : ∀ i : Fin 4, CertifiedRow (packedIndex 9 i) := by decide +kernel
private theorem block10 : ∀ i : Fin 4, CertifiedRow (packedIndex 10 i) := by decide +kernel
private theorem block11 : ∀ i : Fin 4, CertifiedRow (packedIndex 11 i) := by decide +kernel
private theorem block12 : ∀ i : Fin 4, CertifiedRow (packedIndex 12 i) := by decide +kernel
private theorem block13 : ∀ i : Fin 4, CertifiedRow (packedIndex 13 i) := by decide +kernel
private theorem block14 : ∀ i : Fin 4, CertifiedRow (packedIndex 14 i) := by decide +kernel
private theorem block15 : ∀ i : Fin 4, CertifiedRow (packedIndex 15 i) := by decide +kernel
private theorem block16 : ∀ i : Fin 4, CertifiedRow (packedIndex 16 i) := by decide +kernel
private theorem block17 : ∀ i : Fin 4, CertifiedRow (packedIndex 17 i) := by decide +kernel
private theorem block18 : ∀ i : Fin 4, CertifiedRow (packedIndex 18 i) := by decide +kernel
private theorem block19 : ∀ i : Fin 4, CertifiedRow (packedIndex 19 i) := by decide +kernel
private theorem block20 : ∀ i : Fin 4, CertifiedRow (packedIndex 20 i) := by decide +kernel
private theorem block21 : ∀ i : Fin 4, CertifiedRow (packedIndex 21 i) := by decide +kernel
private theorem block22 : ∀ i : Fin 4, CertifiedRow (packedIndex 22 i) := by decide +kernel
private theorem block23 : ∀ i : Fin 4, CertifiedRow (packedIndex 23 i) := by decide +kernel
private theorem block24 : ∀ i : Fin 4, CertifiedRow (packedIndex 24 i) := by decide +kernel
private theorem block25 : ∀ i : Fin 4, CertifiedRow (packedIndex 25 i) := by decide +kernel
private theorem block26 : ∀ i : Fin 4, CertifiedRow (packedIndex 26 i) := by decide +kernel
private theorem block27 : ∀ i : Fin 4, CertifiedRow (packedIndex 27 i) := by decide +kernel
private theorem block28 : ∀ i : Fin 4, CertifiedRow (packedIndex 28 i) := by decide +kernel
private theorem block29 : ∀ i : Fin 4, CertifiedRow (packedIndex 29 i) := by decide +kernel
private theorem block30 : ∀ i : Fin 4, CertifiedRow (packedIndex 30 i) := by decide +kernel
private theorem block31 : ∀ i : Fin 4, CertifiedRow (packedIndex 31 i) := by decide +kernel

private theorem certified (u : Word) : CertifiedRow u := by
  have allBlocks (b : Fin 32) : ∀ i, CertifiedRow (packedIndex b i) := by
    fin_cases b <;> first
    | exact block00
    | exact block01
    | exact block02
    | exact block03
    | exact block04
    | exact block05
    | exact block06
    | exact block07
    | exact block08
    | exact block09
    | exact block10
    | exact block11
    | exact block12
    | exact block13
    | exact block14
    | exact block15
    | exact block16
    | exact block17
    | exact block18
    | exact block19
    | exact block20
    | exact block21
    | exact block22
    | exact block23
    | exact block24
    | exact block25
    | exact block26
    | exact block27
    | exact block28
    | exact block29
    | exact block30
    | exact block31
  let b : Fin 32 := ⟨u.val / 4, by omega⟩
  let i : Fin 4 := ⟨u.val % 4, by omega⟩
  have e : packedIndex b i = u := by apply Fin.ext; dsimp [packedIndex,b,i]; omega
  exact e ▸ allBlocks b i

theorem apn : APN value := by
  intro a ha b
  have bits := (threshold_bits (words.map (derivative value a)) b).2.2
  have noThree : (thresholds (words.map (derivative value a))).2.2 = 0 := (certified a ha).1
  rw [noThree] at bits
  have := of_decide_eq_false (by simpa using bits.symm : decide (3 ≤ (words.map (derivative value a)).count b) = false)
  omega

theorem checked_masks (u : Word) (hu : u ≠ 0) : parityMask (graphLabels value u) = parityCertificate u :=
  (certified u hu).2.1

theorem verified_adjoint : isAdjoint value adjointTable := by
  intro u hu v hv
  have row : dot v (adjointTable u) = !((parityCertificate u).testBit v.val) := (certified u hu).2.2 v hv
  rw [row, ← checked_masks u hu, testBit_parityMask]
  simp only [multiplicity]
  by_cases e : (graphLabels value u).count v % 2 = 0 <;> simp [e]
  omega

theorem nonzero_zero : (77 : Word) ≠ 0 ∧ adjointTable 77 = 0 := by decide +kernel

theorem all_odd (v : Word) (hv : v ≠ 0) : multiplicity value 77 v % 2 = 1 := by
  have h := verified_adjoint 77 nonzero_zero.1 v hv
  have dotzero : ∀ x : Word, dot x 0 = false := by decide +kernel
  rw [nonzero_zero.2, dotzero] at h
  have ne : multiplicity value 77 v % 2 ≠ 0 := by simpa using h.symm
  omega

theorem counterexample : ∃ f e : Word → Word, quadraticANF f ∧ APN f ∧ isAdjoint f e ∧
    ∃ u : Word, u ≠ 0 ∧ e u = 0 :=
  ⟨value, adjointTable, quadratic, apn, verified_adjoint, 77, nonzero_zero⟩

#print axioms quadratic
#print axioms zero_and_nonlinear
#print axioms apn
#print axioms testBit_parityMask
#print axioms checked_masks
#print axioms verified_adjoint
#print axioms nonzero_zero
#print axioms all_odd
#print axioms counterexample

end AdjointZero

namespace EightBitNearBent

abbrev Word := Fin 256
abbrev HWord := Fin 128

def dot (x y : Word) : Bool :=
  let m := x.val &&& y.val
  m.testBit 0 ^^ m.testBit 1 ^^ m.testBit 2 ^^ m.testBit 3 ^^ m.testBit 4 ^^ m.testBit 5 ^^ m.testBit 6 ^^ m.testBit 7

def point (x : HWord) : Word :=
  let low : Word := ⟨x.val, by omega⟩
  if dot 254 low then low ^^^ 128 else low

def value (x : Word) : Word :=
  (#[0,1,0,6,0,12,2,9,0,24,50,45,4,17,52,38,0,48,47,24,100,89,73,115,8,33,21,59,104,76,119,84,0,96,229,130,93,48,186,208,200,177,31,97,145,229,68,55,16,65,218,140,41,117,225,186,208,152,40,103,237,168,23,85,0,192,76,139,203,6,133,79,185,96,199,25,118,162,10,217,146,99,241,7,61,193,92,167,35,203,114,157,136,109,219,57,32,129,137,47,182,26,29,182,81,233,202,117,195,118,90,232,162,50,36,179,80,205,212,78,219,82,111,225,45,169,155,24,0,130,128,5,152,23,26,146,151,12,37,185,11,157,187,42,115,192,220,104,143,49,34,155,236,70,113,220,20,179,139,43,38,197,67,167,227,13,132,109,121,131,46,211,184,79,237,29,69,151,15,218,228,59,172,116,18,217,106,166,183,113,205,12,64,3,140,200,19,93,221,148,110,52,144,205,57,110,197,149,161,211,66,55,150,233,119,15,135,236,86,58,180,210,103,6,70,100,111,74,72,103,99,75,160,155,187,135,170,156,179,130,183,164,177,165,221,195,217,192,89,83,109,96,55,48,1,1] : Array Word).getD x.val 0

def terms : List (Fin 8 × Fin 8 × Word) :=
  [(0,1,7),(0,2,13),(0,3,25),(0,4,49),(0,5,97),(0,6,193),(0,7,131),(1,2,2),(1,3,50),(1,4,47),(1,5,229),(1,6,76),(1,7,128),(2,3,4),(2,4,100),(2,5,93),(2,6,203),(2,7,152),(3,4,8),(3,5,200),(3,6,185),(3,7,151),(4,5,16),(4,6,146),(4,7,115),(5,6,32),(5,7,38),(6,7,64)]

def quadraticForm (x : Word) : Word :=
  terms.foldl (fun acc pair =>
    if x.val.testBit pair.1 && x.val.testBit pair.2.1 then acc ^^^ pair.2.2 else acc)
    (if x.val.testBit 0 then 1 else 0)

inductive Cube : ℕ → Type where
  | leaf : ℤ → Cube 0
  | fork {d : ℕ} : Cube d → Cube d → Cube (d+1)

namespace Cube

def zip (op : ℤ → ℤ → ℤ) : {d : ℕ} → Cube d → Cube d → Cube d
  | _, .leaf x, .leaf y => .leaf (op x y)
  | _, .fork a b, .fork c d => .fork (zip op a c) (zip op b d)

def read : {d : ℕ} → Cube d → ℕ → ℤ
  | _, .leaf x, _ => x
  | d+1, .fork a b, u => if u.testBit d then b.read u else a.read u

theorem read_zip (op : ℤ → ℤ → ℤ) {d : ℕ} (s t : Cube d) (u : ℕ) :
    (zip op s t).read u = op (s.read u) (t.read u) := by
  induction s with
  | leaf x => cases t; rfl
  | @fork d left right hl hr =>
    cases t with
    | fork a b =>
      simp only [zip,read]
      split <;> simp_all

/-- The Walsh character sum. The high input half acquires a minus sign exactly
when the corresponding input mask bit equals one. -/
def characterSum : {d : ℕ} → Cube d → ℕ → ℤ
  | _, .leaf x, _ => x
  | d+1, .fork a b, u =>
    if u.testBit d then a.characterSum u - b.characterSum u else a.characterSum u + b.characterSum u

def hadamard : {d : ℕ} → Cube d → Cube d
  | _, .leaf x => .leaf x
  | _, .fork a b =>
    let l := hadamard a
    let r := hadamard b
    .fork (zip (·+·) l r) (zip (·-·) l r)

theorem hadamard_identity {d : ℕ} (s : Cube d) (u : ℕ) :
    s.hadamard.read u = s.characterSum u := by
  induction s with
  | leaf x => rfl
  | @fork d a b ha hb =>
    simp only [hadamard,read,characterSum]
    split <;> simp [read_zip, ha, hb]

def tabulate : (d : ℕ) → (ℕ → ℤ) → ℕ → Cube d
  | 0, f, start => .leaf (f start)
  | d+1, f, start => .fork (tabulate d f start) (tabulate d f (start+2^d))

end Cube

/-- Enumerate the entire coset-free hyperplane in the natural binary input order. -/
def componentSamples (b : Word) : Cube 7 :=
  Cube.tabulate 7 (fun x => if dot b (value (point (Fin.ofNat 128 x))) then -1 else 1) 0

def near (b : Word) : Prop :=
  ∀ a : HWord, let w := (componentSamples b).characterSum a.val
               w = 0 ∨ w = 16 ∨ w = -16

def member (b : Word) : Bool := (115791978807268400934797930488941387493694946466256513817903191395824178294718 : ℕ).testBit b.val

private def peak (b : Word) : ℕ :=
  (#[128,16,16,16,16,16,32,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,32,16,32,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,32,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,32,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16] : Array ℕ).getD b.val 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem quadratic : ∀ x : Word, value x = quadraticForm x := by decide +kernel

theorem nonlinearity : value 0 = 0 ∧ value 1 ^^^ value 2 ≠ value (1 ^^^ 2) := by decide +kernel

theorem on_hyperplane : ∀ x : HWord, dot 254 (point x) = false := by decide +kernel

theorem covers_hyperplane : ∀ y : Word, dot 254 y = false → point (Fin.ofNat 128 y.val) = y := by
  decide +kernel

theorem parametrization_injective : Function.Injective point := by
  have h : ∀ x : HWord, Fin.ofNat 128 (point x).val = x := by decide +kernel
  intro x y eq
  exact (h x).symm.trans ((congrArg (fun z : Word => Fin.ofNat 128 z.val) eq).trans (h y))

def allowed (w : ℤ) : Prop := w = 0 ∨ w = 16 ∨ w = -16

private instance (w : ℤ) : Decidable (allowed w) := by unfold allowed; infer_instance

private def Cube.accepts : {d : ℕ} → Cube d → Bool
  | _, .leaf w => (w == 0 || w == 16 || w == -16)
  | _, .fork a b => a.accepts && b.accepts

private theorem Cube.allowed_read {d : ℕ} (s : Cube d) (ok : s.accepts = true) (a : ℕ) :
    allowed (s.read a) := by
  induction s with
  | leaf w => simpa [Cube.accepts,Cube.read,allowed,or_assoc] using ok
  | @fork d p q hp hq =>
    simp only [Cube.accepts, Bool.and_eq_true] at ok
    simp only [Cube.read]
    split
    · exact hq ok.2
    · exact hp ok.1

private def Cube.maxAbs : {d : ℕ} → Cube d → ℕ
  | _, .leaf w => w.natAbs
  | _, .fork a b => max a.maxAbs b.maxAbs

private def peakWitness (b : Word) : HWord :=
  (#[0,1,0,0,0,0,2,2,0,0,0,0,3,4,0,0,0,0,0,1,0,0,4,2,5,2,0,8,0,0,1,4,0,0,0,1,0,1,0,1,0,0,9,0,8,4,1,2,9,2,0,1,0,16,2,1,0,0,1,0,1,2,1,0,0,0,0,0,0,1,0,2,0,1,3,0,0,1,1,0,0,0,65,0,17,0,1,0,16,8,1,0,1,2,0,0,17,2,2,4,0,1,2,1,0,2,1,0,4,1,3,0,0,0,1,4,1,0,11,0,1,4,0,0,1,0,16,0,0,0,3,8,0,0,0,0,0,1,2,2,0,4,1,2,0,1,0,1,5,0,1,8,0,1,8,1,1,0,1,0,0,0,0,8,7,0,1,0,33,0,1,0,1,0,0,0,32,2,16,1,1,0,4,0,1,2,7,0,0,0,8,0,11,4,0,0,4,2,1,4,0,1,1,4,4,1,1,0,0,4,1,0,1,0,0,0,8,1,2,0,5,0,4,0,0,0,1,2,1,2,1,0,1,0,0,0,21,0,2,0,1,2,1,0,0,0,2,0,1,0,64,0,32,0,0,1] : Array HWord).getD b.val 0

def derivative (f : Word → Word) (a x : Word) : Word := f (x ^^^ a) ^^^ f x

def APN (f : Word → Word) : Prop :=
  ∀ a : Word, a ≠ 0 → ∀ b : Word, (((List.finRange 256).map (derivative f a)).count b) ≤ 2

private def thresholds : List Word → ℕ × ℕ × ℕ
  | [] => (0,0,0)
  | x :: xs =>
    let s := thresholds xs
    let bit := 2 ^ x.val
    (s.1 ||| bit, s.2.1 ||| (s.1 &&& bit), s.2.2 ||| (s.2.1 &&& bit))

private theorem threshold_bits (xs : List Word) (v : Word) :
    (thresholds xs).1.testBit v.val = decide (1 ≤ xs.count v) ∧
    (thresholds xs).2.1.testBit v.val = decide (2 ≤ xs.count v) ∧
    (thresholds xs).2.2.testBit v.val = decide (3 ≤ xs.count v) := by
  induction xs with
  | nil => simp [thresholds]
  | cons x xs ih =>
    rcases ih with ⟨one,two,three⟩
    simp only [thresholds, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, one,two,three]
    by_cases h : x = v
    · subst x
      simp only [List.count_cons_self, decide_true, Bool.or_true, Bool.and_true]
      generalize xs.count v = k
      rcases k with _ | (_ | (_ | k)) <;> simp
    · have val : x.val ≠ v.val := fun e => h (Fin.ext e)
      simp [val, h]

private def packedIndex (b : Fin 64) (i : Fin 4) : Word := ⟨b.val * 4 + i.val, by omega⟩

private abbrev Certified (b : Word) :=
  let tree := (componentSamples b).hadamard
  (b ≠ 0 → (thresholds ((List.finRange 256).map (derivative value b))).2.2 = 0) ∧
  tree.maxAbs = peak b ∧ tree.accepts = member b ∧
  (member b = false → ¬allowed (tree.read (peakWitness b).val)) ∧
  (∀ x : HWord, point ((Fin.ofNat 128 b.val) ^^^ x) = point (Fin.ofNat 128 b.val) ^^^ point x)

private theorem row00 : ∀ j : Fin 4, Certified (packedIndex 0 j) := by decide +kernel
private theorem row01 : ∀ j : Fin 4, Certified (packedIndex 1 j) := by decide +kernel
private theorem row02 : ∀ j : Fin 4, Certified (packedIndex 2 j) := by decide +kernel
private theorem row03 : ∀ j : Fin 4, Certified (packedIndex 3 j) := by decide +kernel
private theorem row04 : ∀ j : Fin 4, Certified (packedIndex 4 j) := by decide +kernel
private theorem row05 : ∀ j : Fin 4, Certified (packedIndex 5 j) := by decide +kernel
private theorem row06 : ∀ j : Fin 4, Certified (packedIndex 6 j) := by decide +kernel
private theorem row07 : ∀ j : Fin 4, Certified (packedIndex 7 j) := by decide +kernel
private theorem row08 : ∀ j : Fin 4, Certified (packedIndex 8 j) := by decide +kernel
private theorem row09 : ∀ j : Fin 4, Certified (packedIndex 9 j) := by decide +kernel
private theorem row10 : ∀ j : Fin 4, Certified (packedIndex 10 j) := by decide +kernel
private theorem row11 : ∀ j : Fin 4, Certified (packedIndex 11 j) := by decide +kernel
private theorem row12 : ∀ j : Fin 4, Certified (packedIndex 12 j) := by decide +kernel
private theorem row13 : ∀ j : Fin 4, Certified (packedIndex 13 j) := by decide +kernel
private theorem row14 : ∀ j : Fin 4, Certified (packedIndex 14 j) := by decide +kernel
private theorem row15 : ∀ j : Fin 4, Certified (packedIndex 15 j) := by decide +kernel
private theorem row16 : ∀ j : Fin 4, Certified (packedIndex 16 j) := by decide +kernel
private theorem row17 : ∀ j : Fin 4, Certified (packedIndex 17 j) := by decide +kernel
private theorem row18 : ∀ j : Fin 4, Certified (packedIndex 18 j) := by decide +kernel
private theorem row19 : ∀ j : Fin 4, Certified (packedIndex 19 j) := by decide +kernel
private theorem row20 : ∀ j : Fin 4, Certified (packedIndex 20 j) := by decide +kernel
private theorem row21 : ∀ j : Fin 4, Certified (packedIndex 21 j) := by decide +kernel
private theorem row22 : ∀ j : Fin 4, Certified (packedIndex 22 j) := by decide +kernel
private theorem row23 : ∀ j : Fin 4, Certified (packedIndex 23 j) := by decide +kernel
private theorem row24 : ∀ j : Fin 4, Certified (packedIndex 24 j) := by decide +kernel
private theorem row25 : ∀ j : Fin 4, Certified (packedIndex 25 j) := by decide +kernel
private theorem row26 : ∀ j : Fin 4, Certified (packedIndex 26 j) := by decide +kernel
private theorem row27 : ∀ j : Fin 4, Certified (packedIndex 27 j) := by decide +kernel
private theorem row28 : ∀ j : Fin 4, Certified (packedIndex 28 j) := by decide +kernel
private theorem row29 : ∀ j : Fin 4, Certified (packedIndex 29 j) := by decide +kernel
private theorem row30 : ∀ j : Fin 4, Certified (packedIndex 30 j) := by decide +kernel
private theorem row31 : ∀ j : Fin 4, Certified (packedIndex 31 j) := by decide +kernel
private theorem row32 : ∀ j : Fin 4, Certified (packedIndex 32 j) := by decide +kernel
private theorem row33 : ∀ j : Fin 4, Certified (packedIndex 33 j) := by decide +kernel
private theorem row34 : ∀ j : Fin 4, Certified (packedIndex 34 j) := by decide +kernel
private theorem row35 : ∀ j : Fin 4, Certified (packedIndex 35 j) := by decide +kernel
private theorem row36 : ∀ j : Fin 4, Certified (packedIndex 36 j) := by decide +kernel
private theorem row37 : ∀ j : Fin 4, Certified (packedIndex 37 j) := by decide +kernel
private theorem row38 : ∀ j : Fin 4, Certified (packedIndex 38 j) := by decide +kernel
private theorem row39 : ∀ j : Fin 4, Certified (packedIndex 39 j) := by decide +kernel
private theorem row40 : ∀ j : Fin 4, Certified (packedIndex 40 j) := by decide +kernel
private theorem row41 : ∀ j : Fin 4, Certified (packedIndex 41 j) := by decide +kernel
private theorem row42 : ∀ j : Fin 4, Certified (packedIndex 42 j) := by decide +kernel
private theorem row43 : ∀ j : Fin 4, Certified (packedIndex 43 j) := by decide +kernel
private theorem row44 : ∀ j : Fin 4, Certified (packedIndex 44 j) := by decide +kernel
private theorem row45 : ∀ j : Fin 4, Certified (packedIndex 45 j) := by decide +kernel
private theorem row46 : ∀ j : Fin 4, Certified (packedIndex 46 j) := by decide +kernel
private theorem row47 : ∀ j : Fin 4, Certified (packedIndex 47 j) := by decide +kernel
private theorem row48 : ∀ j : Fin 4, Certified (packedIndex 48 j) := by decide +kernel
private theorem row49 : ∀ j : Fin 4, Certified (packedIndex 49 j) := by decide +kernel
private theorem row50 : ∀ j : Fin 4, Certified (packedIndex 50 j) := by decide +kernel
private theorem row51 : ∀ j : Fin 4, Certified (packedIndex 51 j) := by decide +kernel
private theorem row52 : ∀ j : Fin 4, Certified (packedIndex 52 j) := by decide +kernel
private theorem row53 : ∀ j : Fin 4, Certified (packedIndex 53 j) := by decide +kernel
private theorem row54 : ∀ j : Fin 4, Certified (packedIndex 54 j) := by decide +kernel
private theorem row55 : ∀ j : Fin 4, Certified (packedIndex 55 j) := by decide +kernel
private theorem row56 : ∀ j : Fin 4, Certified (packedIndex 56 j) := by decide +kernel
private theorem row57 : ∀ j : Fin 4, Certified (packedIndex 57 j) := by decide +kernel
private theorem row58 : ∀ j : Fin 4, Certified (packedIndex 58 j) := by decide +kernel
private theorem row59 : ∀ j : Fin 4, Certified (packedIndex 59 j) := by decide +kernel
private theorem row60 : ∀ j : Fin 4, Certified (packedIndex 60 j) := by decide +kernel
private theorem row61 : ∀ j : Fin 4, Certified (packedIndex 61 j) := by decide +kernel
private theorem row62 : ∀ j : Fin 4, Certified (packedIndex 62 j) := by decide +kernel
private theorem row63 : ∀ j : Fin 4, Certified (packedIndex 63 j) := by decide +kernel

private theorem certified (u : Word) : Certified u := by
  have blocks (b : Fin 64) : ∀ i, Certified (packedIndex b i) := by
    fin_cases b <;> first
    | exact row00
    | exact row01
    | exact row02
    | exact row03
    | exact row04
    | exact row05
    | exact row06
    | exact row07
    | exact row08
    | exact row09
    | exact row10
    | exact row11
    | exact row12
    | exact row13
    | exact row14
    | exact row15
    | exact row16
    | exact row17
    | exact row18
    | exact row19
    | exact row20
    | exact row21
    | exact row22
    | exact row23
    | exact row24
    | exact row25
    | exact row26
    | exact row27
    | exact row28
    | exact row29
    | exact row30
    | exact row31
    | exact row32
    | exact row33
    | exact row34
    | exact row35
    | exact row36
    | exact row37
    | exact row38
    | exact row39
    | exact row40
    | exact row41
    | exact row42
    | exact row43
    | exact row44
    | exact row45
    | exact row46
    | exact row47
    | exact row48
    | exact row49
    | exact row50
    | exact row51
    | exact row52
    | exact row53
    | exact row54
    | exact row55
    | exact row56
    | exact row57
    | exact row58
    | exact row59
    | exact row60
    | exact row61
    | exact row62
    | exact row63
  let b : Fin 64 := ⟨u.val / 4, by omega⟩
  let i : Fin 4 := ⟨u.val % 4, by omega⟩
  have e : packedIndex b i = u := by apply Fin.ext; dsimp [packedIndex,b,i]; omega
  exact e ▸ blocks b i

theorem apn : APN value := by
  intro a ha b
  have bits := (threshold_bits ((List.finRange 256).map (derivative value a)) b).2.2
  rw [(certified a).1 ha] at bits
  have := of_decide_eq_false (by simpa using bits.symm : decide (3 ≤ ((List.finRange 256).map (derivative value a)).count b) = false)
  omega

theorem parametrization_linear (a x : HWord) : point (a ^^^ x) = point a ^^^ point x := by
  let b : Word := ⟨a.val, by omega⟩
  have e : Fin.ofNat 128 b.val = a := by apply Fin.ext; exact Nat.mod_eq_of_lt a.isLt
  simpa only [e] using (certified b).2.2.2.2 x

theorem walsh_classification (b : Word) : near b ↔ member b = true := by
  have hb := certified b
  constructor
  · intro good
    by_contra! no
    apply hb.2.2.2.1 (Bool.eq_false_of_not_eq_true no)
    rw [Cube.hadamard_identity]
    exact good _
  · intro good a
    rw [← Cube.hadamard_identity]
    exact Cube.allowed_read _ (hb.2.2.1.trans good) _

theorem number_near : ((List.finRange 256).filter member).length = 234 := by decide +kernel

def weight (x : Word) : ℕ := ((List.range 8).filter (fun i => x.val.testBit i)).length

/-- Boolean Möbius inversion gives the ANF coefficient of the monomial with mask s. -/
def anfCoefficient (f : Word → Bool) (s : Word) : ℕ :=
  ((List.finRange 256).filter fun x => ((x.val &&& s.val) == x.val) && f x).length % 2

theorem degree_six : (∃ s, weight s = 6 ∧ anfCoefficient member s = 1) ∧
    ∀ s, 6 < weight s → anfCoefficient member s = 0 := by
  refine ⟨⟨95, by decide +kernel, by decide +kernel⟩, ?_⟩
  decide +kernel

theorem degree_of_actual_indicator : ∃ f : Word → Bool, (∀ b, f b = true ↔ near b) ∧
    (∃ s, weight s = 6 ∧ anfCoefficient f s = 1) ∧
    ∀ s, 6 < weight s → anfCoefficient f s = 0 :=
  ⟨member, fun b => (walsh_classification b).symm, degree_six⟩

#print axioms quadratic
#print axioms nonlinearity
#print axioms apn
#print axioms on_hyperplane
#print axioms covers_hyperplane
#print axioms parametrization_injective
#print axioms parametrization_linear
#print axioms Cube.hadamard_identity
#print axioms walsh_classification
#print axioms number_near
#print axioms degree_six
#print axioms degree_of_actual_indicator

end EightBitNearBent
