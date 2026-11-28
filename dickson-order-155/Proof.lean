import Mathlib

namespace DicksonHigherOrders

variable {R : Type*} [CommRing R]

/-- First-kind Dickson sequence, with the parameter fixed throughout. -/
def dickson (x u : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n + 2 => x * dickson x u (n+1) - u * dickson x u n
end DicksonHigherOrders


namespace DicksonFinite155

abbrev F := ZMod 3
abbrev V := F × F × F × F × F

def code (v : V) : ℕ :=
  v.1.val + 3 * (v.2.1.val + 3 * (v.2.2.1.val + 3 * (v.2.2.2.1.val + 3*v.2.2.2.2.val)))

def point (x : ℕ) : V :=
  (x, (x/3 : ℕ), (x/9 : ℕ), (x/27 : ℕ), (x/81 : ℕ))

def mask : ℕ := 7891317466916019608285840202651879139614063076064481672368601316907748650

def marked (v : V) : Bool := mask.testBit (code v)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem code_lt (v : V) : code v < 243 := by
  have h1 := v.1.val_lt
  have h2 := v.2.1.val_lt
  have h3 := v.2.2.1.val_lt
  have h4 := v.2.2.2.1.val_lt
  have h5 := v.2.2.2.2.val_lt
  unfold code
  omega

theorem point_code : ∀ v : V, point (code v) = v := by decide +kernel

def D : Finset V := Finset.univ.filter fun v => marked v

@[simp] theorem mem_D (v : V) : v ∈ D ↔ marked v = true := by simp [D]

theorem card_D : D.card = 121 := by decide +kernel

theorem skew_at_zero : 0 ∉ D ∧ ∀ v : V, v ≠ 0 → (v ∈ D ↔ -v ∉ D) := by
  simp only [mem_D]
  decide +kernel

theorem every_difference (t : V) (ht : t ≠ 0) :
    (D.filter fun v => v+t ∈ D).card = 60 := by
  have hfilter : (D.filter fun v => v+t ∈ D) = D.filter (fun v => marked (v+t)) := by
    ext v
    simp
  rw [hfilter]
  obtain ⟨i, rfl⟩ : ∃ i : Fin 243, point i = t :=
    ⟨⟨code t, code_lt t⟩, point_code t⟩
  fin_cases i <;> first | exact (ht rfl).elim | decide +kernel

#print axioms card_D
#print axioms skew_at_zero
#print axioms every_difference

end DicksonFinite155

/-! # The order-155 Dickson image over the field of 243 elements
The power and inverse-index certificates below use the basis of the quotient field. -/

/-! ## Five-coordinate arithmetic and the verified power/log tables. -/

namespace DicksonFinite155

section Ring

variable {K : Type*} [CommRing K] [Algebra F K]

def evaluate (t : K) (v : V) : K :=
  algebraMap F K v.1 + t*(algebraMap F K v.2.1 + t*(algebraMap F K v.2.2.1 +
    t*(algebraMap F K v.2.2.2.1 + t*algebraMap F K v.2.2.2.2)))

def shift (v : V) : V :=
  (-v.2.2.2.2, v.1+v.2.2.2.2, v.2.1, v.2.2.1, v.2.2.2.1)

theorem evaluate_add (t : K) (v w : V) :
    evaluate t (v+w) = evaluate t v + evaluate t w := by
  simp [evaluate, mul_add]
  ring

theorem evaluate_neg (t : K) (v : V) : evaluate t (-v) = -evaluate t v := by
  simp [evaluate]; ring

@[simp] theorem evaluate_zero (t : K) : evaluate t 0 = 0 := by simp [evaluate]

theorem evaluate_shift (t : K) (ht : t^5=t-1) (v : V) :
    evaluate t (shift v) = t * evaluate t v := by
  simp [evaluate, shift]
  linear_combination -(algebraMap F K v.2.2.2.2) * ht

/-- The five-coordinate codes of the successive powers of the root. -/
def powers : Array Nat := #[
  1, 3, 9, 27, 81, 5, 15, 45, 135, 167, 13, 39, 117, 113, 92, 29,
  87, 23, 69, 207, 142, 188, 76, 228, 205, 127, 143, 182, 58, 174, 43, 129,
  149, 200, 112, 98, 47, 141, 185, 67, 201, 124, 134, 155, 218, 166, 10, 30,
  90, 32, 96, 50, 150, 212, 148, 206, 130, 152, 209, 139, 179, 49, 147, 203,
  121, 125, 128, 137, 164, 4, 12, 36, 108, 86, 11, 33, 99, 59, 177, 52,
  156, 230, 202, 118, 116, 101, 56, 168, 25, 75, 225, 196, 100, 62, 186, 79,
  237, 232, 208, 136, 170, 22, 66, 198, 115, 107, 74, 222, 187, 73, 219, 178,
  46, 138, 176, 40, 120, 122, 119, 110, 83, 2, 6, 18, 54, 162, 7, 21,
  63, 189, 88, 26, 78, 234, 223, 181, 55, 165, 16, 48, 144, 194, 94, 44,
  132, 158, 227, 193, 91, 35, 105, 77, 231, 214, 154, 224, 184, 64, 192, 97,
  53, 159, 239, 229, 199, 109, 89, 20, 60, 180, 61, 183, 70, 210, 151, 215,
  157, 233, 211, 145, 197, 103, 71, 213, 160, 242, 238, 226, 190, 82, 8, 24,
  72, 216, 169, 19, 57, 171, 34, 102, 68, 204, 133, 161, 236, 220, 172, 28,
  84, 14, 42, 126, 140, 173, 31, 93, 41, 123, 131, 146, 191, 85, 17, 51,
  153, 221, 175, 37, 111, 95, 38, 114, 104, 65, 195, 106, 80, 240, 241, 235,
  217, 163]
/-- The inverse index at each nonzero coordinate code. Entry zero is unused. -/
def logs : Array Nat := #[
  0, 0, 121, 1, 69, 5, 122, 126, 190, 2, 46, 74, 70, 10, 209, 6,
  138, 222, 123, 195, 167, 127, 101, 17, 191, 88, 131, 3, 207, 15, 47, 214,
  49, 75, 198, 149, 71, 227, 230, 11, 115, 216, 210, 30, 143, 7, 112, 36,
  139, 61, 51, 223, 79, 160, 124, 136, 86, 196, 28, 77, 168, 170, 93, 128,
  157, 233, 102, 39, 200, 18, 172, 182, 192, 109, 106, 89, 22, 151, 132, 95,
  236, 4, 189, 120, 208, 221, 73, 16, 130, 166, 48, 148, 14, 215, 142, 229,
  50, 159, 35, 76, 92, 85, 199, 181, 232, 150, 235, 105, 72, 165, 119, 228,
  34, 13, 231, 104, 84, 12, 83, 118, 116, 64, 117, 217, 41, 65, 211, 25,
  66, 31, 56, 218, 144, 202, 42, 8, 99, 67, 113, 59, 212, 37, 20, 26,
  140, 179, 219, 62, 54, 32, 52, 174, 57, 224, 154, 43, 80, 176, 145, 161,
  184, 203, 125, 241, 68, 137, 45, 9, 87, 194, 100, 197, 206, 213, 29, 226,
  114, 78, 111, 60, 169, 135, 27, 171, 156, 38, 94, 108, 21, 129, 188, 220,
  158, 147, 141, 234, 91, 180, 103, 164, 33, 40, 82, 63, 201, 24, 55, 19,
  98, 58, 173, 178, 53, 183, 153, 175, 193, 240, 44, 110, 205, 225, 107, 134,
  155, 90, 187, 146, 23, 163, 81, 152, 97, 177, 133, 239, 204, 96, 186, 162,
  237, 238, 185]

def P (i : ZMod 242) : V := point (powers[i.val]!)
def index (v : V) : ℕ := logs[code v]!

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem shift_P : ∀ i : ZMod 242, shift (P i) = P (i+1) := by decide +kernel
theorem P_index : ∀ v : V, v ≠ 0 → P (index v : ZMod 242) = v := by decide +kernel

theorem evaluate_P (t : K) (ht : t^5=t-1) (n : ℕ) : evaluate t (P n) = t^n := by
  induction n with
  | zero =>
    have h : P 0 = (1,0,0,0,0) := by decide +kernel
    simp [h, evaluate]
  | succ n ih => rw [Nat.cast_succ, ← shift_P, evaluate_shift t ht, ih, pow_succ, mul_comm]

end Ring

section Fields
variable {K : Type*} [Field K] [Algebra F K]

theorem evaluate_injective (t : K) (ht : t^5=t-1) : Function.Injective (evaluate t) := by
  have nt : t ≠ 0 := by intro h; simp [h] at ht
  have nz (v : V) (hv : v ≠ 0) : evaluate t v ≠ 0 := by
    rw [← P_index v hv, evaluate_P t ht]
    exact pow_ne_zero _ nt
  intro v w h
  by_contra ne
  apply nz (v-w) (sub_ne_zero.mpr ne)
  rw [sub_eq_add_neg, evaluate_add, evaluate_neg, h, add_neg_cancel]

def multiplication (v w : V) : V :=
  if v = 0 ∨ w = 0 then 0 else P ((index v + index w : ℕ) : ZMod 242)

theorem evaluate_multiplication (t : K) (ht : t^5=t-1) (v w : V) :
    evaluate t (multiplication v w) = evaluate t v * evaluate t w := by
  by_cases hv : v = 0
  · simp [multiplication,hv]
  by_cases hw : w = 0
  · simp [multiplication,hw]
  simp only [multiplication, hv, hw, or_self, reduceIte]
  rw [evaluate_P t ht, pow_add,
    ← evaluate_P t ht (index v), ← evaluate_P t ht (index w), P_index v hv, P_index w hw]

end Fields

#print axioms evaluate_P
#print axioms evaluate_injective
#print axioms evaluate_multiplication

end DicksonFinite155

/-! ## Dickson doubling and the irreducible polynomial defining the field. -/

open DicksonHigherOrders
namespace DicksonFinite155

variable {R : Type*} [CommRing R]

theorem cassini (x : R) (n : ℕ) :
    (dickson x 1 n)^2 + (dickson x 1 (n+1))^2 -
    x * dickson x 1 n * dickson x 1 (n+1) = 4-x^2 := by
  induction n with
  | zero => simp [dickson]; ring
  | succ n ih =>
    change (dickson x 1 (n+1))^2 + (x * dickson x 1 (n+1) - 1 * dickson x 1 n)^2 -
      x * dickson x 1 (n+1) * (x * dickson x 1 (n+1) - 1 * dickson x 1 n) = 4-x^2
    linear_combination ih

theorem double_pair (x : R) (n : ℕ) :
    dickson x 1 (2*n) = (dickson x 1 n)^2-2 ∧
    dickson x 1 (2*n+1) = dickson x 1 n * dickson x 1 (n+1) - x := by
  induction n with
  | zero => norm_num [dickson]; ring
  | succ n ih =>
    have rec2 : dickson x 1 (2*(n+1)) =
        x * dickson x 1 (2*n+1) - dickson x 1 (2*n) := by
      rw [show 2*(n+1)=2*n+2 by omega, dickson, one_mul]
    have even : dickson x 1 (2*(n+1)) = (dickson x 1 (n+1))^2-2 := by
      rw [rec2, ih.1, ih.2]
      linear_combination -(cassini x n)
    refine ⟨even,?_⟩
    have rec3 : dickson x 1 (2*(n+1)+1) =
        x * dickson x 1 (2*(n+1)) - dickson x 1 (2*n+1) := by
      rw [show 2*(n+1)+1=(2*n+1)+2 by omega,
        show 2*(n+1)=(2*n+1)+1 by omega, dickson, one_mul]
    rw [rec3, even, ih.2]
    change _ = dickson x 1 (n+1) * (x * dickson x 1 (n+1) - 1 * dickson x 1 n) - x
    ring

open Polynomial

noncomputable def defining : F[X] := X^5-X+1

theorem degree_defining : defining.natDegree = 5 := by
  unfold defining
  compute_degree
  exact one_ne_zero

noncomputable def root : AdjoinRoot defining := AdjoinRoot.root defining

theorem root_relation : root^5=root-1 := by
  have h := AdjoinRoot.eval₂_root defining
  change ((X^5-X+1 : F[X]).eval₂ (AdjoinRoot.of defining) root) = 0 at h
  simp at h
  linear_combination h

theorem defining_irreducible : Irreducible defining := by
  rw [Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [degree_defining]; decide),
    degree_defining]
  have fc : Nat.card F = 3 := by rw [← Fintype.card_eq_nat_card]; exact ZMod.card 3
  rw [fc]
  constructor
  · apply AdjoinRoot.mk_eq_zero.mp
    rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
    change root^243=root
    have h := evaluate_P root root_relation 243
    have h' := evaluate_P root root_relation 1
    have pp : P ((243:ℕ) : ZMod 242) = P ((1:ℕ) : ZMod 242) := by decide +kernel
    rw [pp, h', pow_one] at h
    exact h.symm
  · intro m hm hne
    obtain rfl := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hm).resolve_right hne
    refine ⟨1, -(X^2+1), ?_⟩
    simp [defining]
    ring

local instance fieldFactTheory : Fact (Irreducible defining) := ⟨defining_irreducible⟩

abbrev K243 := AdjoinRoot defining

theorem field_card : Nat.card K243 = 243 := by
  have hn : defining ≠ 0 := by intro hz; simpa [hz] using degree_defining
  calc
    Nat.card K243 = Nat.card (Fin (AdjoinRoot.powerBasis hn).dim → F) :=
      Nat.card_congr (AdjoinRoot.powerBasis hn).basis.equivFun.toEquiv
    _ = 243 := by
      rw [← Fintype.card_eq_nat_card, Fintype.card_fun, Fintype.card_fin,
        AdjoinRoot.powerBasis_dim, degree_defining]
      change 3^5 = (243 : ℕ)
      decide

#print axioms defining_irreducible
#print axioms field_card

end DicksonFinite155

/-! ## Doubling certificates for all 121 nonzero squares. -/

open DicksonHigherOrders
namespace DicksonFinite155

def input (i : Fin 121) : V := P ((2*i.val : ℕ) : ZMod 242)
def twoPoint : V := (2,0,0,0,0)
def evenStep (x : V) (b : V × V) : V × V :=
  (multiplication b.1 b.1-twoPoint, multiplication b.1 b.2-x)
def oddStep (x : V) (b : V × V) : V × V :=
  (multiplication b.1 b.2-x, multiplication b.2 b.2-twoPoint)

/-- Each row is one binary prefix of 155. An entry packs the two consecutive
Dickson values as their coordinate codes a + 243 b. -/
def stateCodes : Array Nat := #[
  245, 2189, 19685, 3647, 32807, 3161, 28433, 22358, 21143, 16769, 34508, 18470, 49817, 34751, 14096,
  10451, 36209, 27218, 11423, 44957, 48845, 32564, 52976, 2432, 21872, 23330, 36452, 35966, 31592, 50789,
  43499, 35723, 29405, 31106, 39854, 2918, 26246, 2675, 24059, 43013, 37910, 49088, 28190, 13610, 6077,
  54677, 24302, 45200, 57593, 50546, 41312, 16040, 27947, 17984, 45443, 53219, 11180, 42770, 29162, 28919,
  20171, 1460, 13124, 1703, 15311, 21386, 18956, 54191, 13367, 3890, 34994, 22844, 32078, 55163, 22115,
  25517, 56135, 37424, 44714, 46658, 12881, 58079, 48359, 21629, 14582, 14825, 17012, 36695, 38153, 51275,
  47873, 17255, 38882, 57836, 46172, 1946, 17498, 41069, 13853, 8264, 16526, 32321, 57350, 41798, 20414,
  10208, 34022, 7535, 9965, 31835, 46415, 4133, 37181, 42527, 26975, 9236, 25274, 47387, 19442, 58565,
  52733, 487, 19935, 33129, 28689, 21519, 34762, 50175, 14429, 35808, 11004, 49228, 52564, 22318, 36836,
  31891, 43054, 29795, 39478, 26534, 24485, 38352, 27836, 6536, 24553, 57924, 40920, 28338, 45832, 11551,
  29612, 19862, 13512, 15673, 19325, 13772, 35247, 32427, 22367, 56475, 45132, 12549, 48802, 14939, 17309,
  38419, 47610, 39223, 46599, 17976, 14302, 16208, 56928, 20770, 33608, 9664, 46146, 37468, 27392, 24906,
  19073, 53057, 2436, 3942, 3409, 21933, 17098, 18789, 34486, 10747, 27475, 44613, 32170, 2805, 23798,
  36298, 50406, 36195, 30772, 3343, 2379, 43307, 49568, 13321, 55007, 45501, 50848, 16351, 17647, 53617,
  42493, 28628, 1772, 2104, 21865, 54622, 4139, 23157, 54844, 25815, 37699, 46967, 57724, 21377, 15238,
  37020, 51558, 16907, 58108, 1499, 41441, 8696, 32579, 42192, 10624, 7887, 31385, 3749, 42963, 8828,
  47869, 59023, 245, 3727, 28567, 16885, 49903, 10592, 11627, 32621, 22017, 36009, 43699, 31320, 26335,
  43162, 28319, 54852, 57713, 16200, 45550, 42868, 20326, 1815, 18980, 3989, 32314, 25683, 44828, 58265,
  14627, 36814, 47952, 57889, 17560, 8341, 57404, 10351, 10096, 4223, 27205, 47570, 52782, 19883, 3220,
  21212, 18626, 14289, 27377, 49034, 2503, 36508, 50853, 29637, 3001, 24195, 49125, 6264, 45352, 41422,
  18084, 11256, 29135, 13132, 21400, 13379, 22932, 22183, 37499, 13020, 21671, 17123, 51456, 39012, 1955,
  13948, 32468, 20619, 7681, 46539, 42538, 25281, 58741, 2390, 32859, 22582, 34693, 34958, 36274, 45027,
  53194, 23502, 31707, 35728, 39860, 2762, 38132, 13625, 24395, 50769, 28051, 53372, 29353, 1695, 15396,
  54251, 35144, 55373, 56202, 46895, 48363, 14993, 38186, 17387, 46343, 41110, 16556, 41925, 34035, 32009,
  37215, 9430, 19682, 245, 2486, 23606, 3975, 4687, 28582, 25978, 11090, 34318, 17100, 10406, 6937,
  5495, 50130, 49256, 11606, 27898, 43147, 20681, 6479, 46390, 45873, 12536, 10754, 43343, 35144, 25090,
  36339, 28054, 8569, 55297, 2231, 31942, 40101, 41867, 50665, 12144, 16826, 11348, 26587, 9225, 51642,
  19892, 15073, 1063, 45617, 34949, 37214, 3531, 47273, 30852, 47591, 41133, 29093, 35312, 55492, 19566,
  18873, 20354, 52808, 37934, 13466, 21740, 49487, 13117, 22423, 58983, 9972, 20142, 55059, 25683, 58574,
  47720, 44812, 32684, 51456, 44414, 8943, 33920, 811, 48372, 57599, 30391, 28753, 2955, 33169, 14515,
  53555, 54493, 20619, 14057, 58091, 9251, 3871, 58482, 31481, 14862, 7485, 42637, 43794, 48994, 1774,
  54336, 26483, 23502, 36522, 40626, 56093, 51769, 48666, 42170, 36078, 12797, 56796, 45407, 49963, 6679,
  9589, 54041, 32874, 41617, 487, 24612, 24347, 27607, 22464, 50283, 27403, 21877, 2319, 16520, 51713,
  17287, 32603, 53655, 48613, 26545, 45937, 45076, 16240, 34919, 54551, 32131, 57016, 52558, 3653, 44553,
  19858, 29655, 20797, 32018, 23701, 19937, 41410, 35940, 15129, 14321, 1900, 11006, 37490, 6449, 33614,
  17613, 33091, 58167, 4259, 9593, 36759, 42122, 38410, 49270, 47536, 42840, 54717, 19065, 29484, 2749,
  8949, 43220, 53073, 58992, 12439, 10780, 55009, 2033, 43414, 14470, 15743, 1699, 13700, 19346, 50397,
  47792, 16823, 3274, 27708, 42426, 36399, 23242, 28600, 2570, 13160, 17754, 21832, 21275, 35414, 8682,
  37902, 14999, 39444, 37041, 25818, 49567, 31583, 28691, 25003, 36051, 50899, 45591, 10461, 57859, 38225,
  3456, 34357, 32372, 41035, 28245, 17041, 57695, 13500, 30761, 39341, 45831, 47055, 11629, 46533, 22336,
  4119, 18772, 7966, 21556, 56529, 487, 15255, 39348, 34421, 14501, 53605, 39424, 57896, 20075, 43470,
  17671, 1749, 27938, 14944, 30724, 6530, 21531, 24500, 56978, 36788, 39537, 2814, 50090, 32330, 28911,
  40929, 33269, 47707, 16188, 41544, 24469, 13730, 16244, 13580, 58244, 31972, 3465, 21971, 30808, 34821,
  42861, 23128, 8590, 49399, 32583, 18808, 17535, 39160, 22351, 48633, 42930, 27352, 47488, 18864, 15565,
  22374, 23325, 45116, 6398, 15604, 57084, 52620, 19205, 4309, 3875, 37721, 26680, 2659, 17449, 1475,
  44680, 16770, 10945, 34779, 46014, 50385, 29774, 9579, 50082, 24762, 3893, 31502, 55078, 35850, 29587,
  31899, 13193, 50851, 33280, 42378, 27424, 2011, 35991, 21214, 45020, 45700, 29512, 9604, 43205, 21751,
  53677, 38484, 2369, 57772, 37080, 15056, 16357, 17773, 10786, 47497, 48738, 32189, 36928, 26562, 8661,
  36373, 27484, 43111, 50950, 17039, 41469, 245, 2032, 51711, 13699, 5645, 19804, 23702, 19436, 1823,
  21274, 5875, 44271, 12237, 33112, 45553, 28503, 43309, 34875, 25819, 53499, 48346, 37674, 54641, 31439,
  13438, 35199, 34591, 21876, 8135, 30824, 18450, 3598, 47605, 56078, 5416, 21015, 52092, 54980, 57329,
  50153, 29351, 35412, 49152, 32629, 40699, 11521, 14900, 9858, 47717, 14686, 18847, 43046, 26082, 39782,
  20798, 6643, 26832, 6518, 38673, 49765, 33323, 17750, 24560, 45942, 51996, 27530, 12544, 30246, 38463,
  15200, 25689, 30385, 21728, 51217, 16428, 51425, 15388, 58991, 43642, 39069, 4388, 32130, 4868, 52636,
  53716, 48834, 34270, 8614, 42209, 20580, 30919, 27880, 4633, 10821, 16678, 22469, 31859, 31687, 24016,
  932, 22841, 29884, 12056, 52304, 23511, 35525, 57564, 22997, 30021, 9639, 8924, 14478, 27051, 48083,
  15846, 11890, 40010, 26648, 24275, 5147, 18139, 487, 4299, 17581, 17460, 27603, 33235, 24445, 1665,
  3570, 35873, 35268, 36351, 16492, 8544, 9594, 50260, 3852, 36824, 27428, 14949, 42149, 13274, 39402,
  36147, 10899, 44470, 49216, 58017, 25833, 47411, 51737, 38546, 42911, 57802, 32773, 54773, 29742, 19371,
  19113, 53660, 24897, 29509, 48647, 27876, 17094, 26568, 50982, 8952, 16919, 45638, 43231, 45016, 10659,
  53067, 16135, 3993, 58943, 34784, 38216, 12591, 54472, 31554, 15218, 21567, 13470, 34446, 57035, 49473,
  22287, 58251, 50302, 21711, 55070, 28274, 43428, 42283, 22014, 15776, 19743, 2040, 20137, 2847, 24627,
  32487, 20782, 30727, 2355, 31910, 39365, 36937, 23595, 46134, 22500, 52671, 46998, 14520, 41487, 11600,
  3305, 2526, 46648, 47796, 1797, 45768, 40825, 14201, 21225, 32287, 17844, 18917, 23136, 37833, 7850,
  28573, 37585, 11040, 13713, 6454, 56496, 28770, 33602, 487, 32717, 23187, 1890, 34423, 8556, 39261,
  2559, 38464, 13523, 29471, 29667, 43418, 32067, 18884, 53702, 28745, 17573, 39598, 50896, 39156, 3950,
  33133, 45922, 52637, 40920, 48790, 21843, 27315, 42904, 17616, 22180, 27251, 17787, 27729, 47571, 47864,
  1531, 18905, 14887, 45041, 15745, 30842, 45943, 16299, 6354, 29429, 23212, 11082, 9630, 45155, 24426,
  43057, 6348, 56894, 27583, 15627, 36732, 53693, 56886, 39587, 36054, 58209, 17151, 10874, 2195, 50203,
  2125, 36385, 49340, 44613, 55148, 19434, 14906, 3701, 50406, 57910, 26699, 33204, 4165, 13837, 22435,
  15160, 57787, 16149, 47547, 19943, 41516, 48706, 42493, 24374, 21497, 14340, 32441, 36800, 37675, 16258,
  26567, 34868, 24758, 8644, 16854, 3569, 32242, 37020, 32034, 35746, 2801, 31410, 43172, 9574, 13223,
  50885, 50275, 30721, 21899, 17472, 34844, 41520, 21146, 42914
]

def stepState (n : ℕ) (i : Fin 121) : V × V :=
  let z := stateCodes[121*n+i.val]!
  (point (z%243), point (z/243))

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def cell (a b : Fin 11) : Fin 121 := ⟨11*a.val+b.val, by omega⟩
private theorem allCells {p : Fin 121 → Prop} (h : ∀ a b, p (cell a b)) : ∀ i, p i := by
  intro i
  let a : Fin 11 := ⟨i.val/11, by omega⟩
  let b : Fin 11 := ⟨i.val%11, by omega⟩
  have eq : cell a b = i := by apply Fin.ext; change 11*(i.val/11)+i.val%11=i.val; omega
  exact eq ▸ h a b

theorem initState : ∀ i : Fin 121, stepState 0 i = (twoPoint, input i) := by decide +kernel
theorem step_1 : ∀ i : Fin 121, stepState 1 i = oddStep (input i) (stepState 0 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_2 : ∀ i : Fin 121, stepState 2 i = evenStep (input i) (stepState 1 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_3 : ∀ i : Fin 121, stepState 3 i = evenStep (input i) (stepState 2 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_4 : ∀ i : Fin 121, stepState 4 i = oddStep (input i) (stepState 3 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_5 : ∀ i : Fin 121, stepState 5 i = oddStep (input i) (stepState 4 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_6 : ∀ i : Fin 121, stepState 6 i = evenStep (input i) (stepState 5 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_7 : ∀ i : Fin 121, stepState 7 i = oddStep (input i) (stepState 6 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem step_8 : ∀ i : Fin 121, stepState 8 i = oddStep (input i) (stepState 7 i) := by
  apply allCells
  intro a
  fin_cases a <;> decide +kernel

theorem finalBitmap : Finset.univ.image (fun i : Fin 121 => (stepState 8 i).1) = D := by
  decide +kernel

def inputIndex (v : V) : Fin 121 := ⟨index v % 121, Nat.mod_lt _ (by decide)⟩
theorem squaresAmongInputs : ∀ v : V, v ≠ 0 →
    multiplication v v = input (inputIndex v) := by decide +kernel
theorem inputsAreSquares : ∀ i : Fin 121, P (i.val : ZMod 242) ≠ 0 ∧
    multiplication (P (i.val : ZMod 242)) (P (i.val : ZMod 242)) = input i := by decide +kernel

#print axioms finalBitmap

end DicksonFinite155

/-! ## Identification of the polynomial image and its intersection numbers. -/

open DicksonHigherOrders
namespace DicksonFinite155

local instance fieldFactFinal : Fact (Irreducible defining) := ⟨defining_irreducible⟩

variable {K : Type*} [Field K] [Algebra F K]

private theorem evaluate_sub (t : K) (v w : V) :
    evaluate t (v-w) = evaluate t v - evaluate t w := by
  rw [sub_eq_add_neg, evaluate_add, evaluate_neg, sub_eq_add_neg]

private def correct (t : K) (x : V) (p : V × V) (n : ℕ) : Prop :=
  evaluate t p.1 = dickson (evaluate t x) 1 n ∧
  evaluate t p.2 = dickson (evaluate t x) 1 (n+1)

private theorem eval_two (t : K) : evaluate t twoPoint = 2 := by
  simp [evaluate,twoPoint]
  exact map_ofNat _ 2

private theorem correctEven (t : K) (ht : t^5=t-1) {x : V} {p : V × V} {n : ℕ}
    (hp : correct t x p n) : correct t x (evenStep x p) (2*n) := by
  obtain ⟨ha,hb⟩ := hp
  unfold correct
  simp only [evenStep, evaluate_sub, evaluate_multiplication t ht, eval_two, ha, hb]
  obtain ⟨he,ho⟩ := double_pair (evaluate t x) n
  rw [he, ho, pow_two]
  exact ⟨rfl,rfl⟩

private theorem correctOdd (t : K) (ht : t^5=t-1) {x : V} {p : V × V} {n : ℕ}
    (hp : correct t x p n) : correct t x (oddStep x p) (2*n+1) := by
  obtain ⟨ha,hb⟩ := hp
  unfold correct
  simp only [oddStep, evaluate_sub, evaluate_multiplication t ht, eval_two, ha, hb]
  rw [(double_pair (evaluate t x) n).2,
      show 2*n+1+1=2*(n+1) by omega, (double_pair (evaluate t x) (n+1)).1, pow_two]
  exact ⟨rfl,rfl⟩

theorem evaluate_D155 (t : K) (ht : t^5=t-1) (i : Fin 121) :
    evaluate t (stepState 8 i).1 = dickson (evaluate t (input i)) 1 155 := by
  have h0 : correct t (input i) (stepState 0 i) 0 := by simp [initState, correct, dickson, eval_two]
  have h1 := correctOdd t ht h0
  rw [← step_1] at h1
  have h2 := correctEven t ht h1
  rw [← step_2] at h2
  have h3 := correctEven t ht h2
  rw [← step_3] at h3
  have h4 := correctOdd t ht h3
  rw [← step_4] at h4
  have h5 := correctOdd t ht h4
  rw [← step_5] at h5
  have h6 := correctEven t ht h5
  rw [← step_6] at h6
  have h7 := correctOdd t ht h6
  rw [← step_7] at h7
  have h8 := correctOdd t ht h7
  rw [← step_8] at h8
  exact h8.1

noncomputable def coordinateEquivalence : V ≃+ K243 := by
  letI : Finite K243 := Nat.finite_of_card_ne_zero (by rw [field_card]; decide)
  letI : Fintype K243 := Fintype.ofFinite _
  have hc : Fintype.card V = Fintype.card K243 := by
    rw [Fintype.card_eq_nat_card (α := K243), field_card]
    decide +kernel
  let f : V →+ K243 :=
    {toFun := evaluate root, map_zero' := evaluate_zero root, map_add' := evaluate_add root}
  have hi : Function.Injective f := evaluate_injective root root_relation
  exact AddEquiv.ofBijective f ⟨hi, hi.surjective_of_finite (Fintype.equivOfCardEq hc)⟩

@[simp] theorem coord_apply (v : V) : coordinateEquivalence v = evaluate root v := rfl

def polynomialImage : Set K243 :=
  {z | ∃ y : K243, y ≠ 0 ∧ dickson (y^2) 1 155 = z}

theorem polynomialImage_eq : polynomialImage = coordinateEquivalence '' (D : Set V) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨v,rfl⟩ := coordinateEquivalence.surjective y
    have hv : v ≠ 0 := by intro h; simp [h] at hy
    let i := inputIndex v
    refine ⟨(stepState 8 i).1, ?_, ?_⟩
    · change (stepState 8 i).1 ∈ D
      rw [← finalBitmap]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · rw [coord_apply, evaluate_D155 root root_relation, coord_apply, pow_two,
        ← evaluate_multiplication root root_relation, squaresAmongInputs v hv]
  · rintro ⟨v, hv, rfl⟩
    change v ∈ D at hv
    rw [← finalBitmap, Finset.mem_image] at hv
    obtain ⟨i,_,rfl⟩ := hv
    obtain ⟨hp,hx⟩ := inputsAreSquares i
    refine ⟨coordinateEquivalence (P (i.val : ZMod 242)), ?_, ?_⟩
    · exact fun h => hp (coordinateEquivalence.injective (h.trans coordinateEquivalence.map_zero.symm))
    · rw [coord_apply, pow_two, ← evaluate_multiplication root root_relation, hx,
        coord_apply, evaluate_D155 root root_relation]

theorem verified_polynomial_pattern :
    Nat.card K243 = 243 ∧
    polynomialImage = coordinateEquivalence '' (D : Set V) ∧
    D.card = 121 ∧
    (0 ∉ D ∧ ∀ v : V, v ≠ 0 → (v ∈ D ↔ -v ∉ D)) ∧
    ∀ t : V, t ≠ 0 → (D.filter fun v => v+t ∈ D).card = 60 :=
  ⟨field_card, polynomialImage_eq, card_D, skew_at_zero, every_difference⟩

#print axioms evaluate_D155
#print axioms verified_polynomial_pattern

private theorem mem_image_coord (v : V) (s : Set V) :
    coordinateEquivalence v ∈ coordinateEquivalence '' s ↔ v ∈ s := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain rfl := coordinateEquivalence.injective h
    exact hu
  · exact fun h => ⟨v,h,rfl⟩

private theorem mem_poly (v : V) : coordinateEquivalence v ∈ polynomialImage ↔ v ∈ D := by
  rw [polynomialImage_eq]
  exact mem_image_coord v _

/-- The first-kind Dickson polynomial of order 155, on the nonzero squares of
the field of size 243, defines a skew (243,121,60) difference set. -/
theorem polynomial_skew_difference_set :
    Nat.card K243 = 243 ∧ polynomialImage.ncard = 121 ∧
    0 ∉ polynomialImage ∧
    (∀ x : K243, x ≠ 0 → (x ∈ polynomialImage ↔ -x ∉ polynomialImage)) ∧
    ∀ d : K243, d ≠ 0 →
      {x : K243 | x ∈ polynomialImage ∧ x+d ∈ polynomialImage}.ncard = 60 := by
  refine ⟨field_card, ?_, ?_, ?_, ?_⟩
  · rw [polynomialImage_eq, Set.ncard_image_of_injective _ coordinateEquivalence.injective,
      Set.ncard_coe_finset, card_D]
  · rw [← coordinateEquivalence.map_zero, mem_poly]
    exact skew_at_zero.1
  · intro x hx
    obtain ⟨v,rfl⟩ := coordinateEquivalence.surjective x
    have hv : v ≠ 0 := fun h => hx (h ▸ coordinateEquivalence.map_zero)
    rw [← coordinateEquivalence.map_neg, mem_poly, mem_poly]
    exact skew_at_zero.2 v hv
  · intro d hd
    obtain ⟨t,rfl⟩ := coordinateEquivalence.surjective d
    have ht : t ≠ 0 := fun h => hd (h ▸ coordinateEquivalence.map_zero)
    have hf : {x : K243 | x ∈ polynomialImage ∧ x+coordinateEquivalence t ∈ polynomialImage} =
        coordinateEquivalence '' ((D.filter fun v => v+t ∈ D) : Set V) := by
      ext x
      obtain ⟨v,rfl⟩ := coordinateEquivalence.surjective x
      rw [mem_image_coord]
      simp only [Set.mem_ofPred_eq, ← map_add, mem_poly, Finset.mem_coe, Finset.mem_filter]
    rw [hf, Set.ncard_image_of_injective _ coordinateEquivalence.injective,
      Set.ncard_coe_finset, every_difference t ht]

#print axioms polynomial_skew_difference_set

end DicksonFinite155

/-! ## Transport to every field of the stated cardinality. -/

open DicksonHigherOrders
namespace DicksonFinite155

local instance fieldFactTransport : Fact (Irreducible defining) := ⟨defining_irreducible⟩

/-- The construction uses only field operations, so it is independent of a basis. -/
def dicksonSquareImage (L : Type*) [Field L] : Set L :=
  {z | ∃ y : L, y ≠ 0 ∧ dickson (y^2) 1 155 = z}

private theorem map_dickson {A B : Type*} [Field A] [Field B] (e : A ≃+* B)
    (x : A) (n : ℕ) : e (dickson x 1 n) = dickson (e x) 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => exact map_ofNat e 2
  | one => rfl
  | more n ih ih' => simp only [dickson, map_sub, map_mul, map_one, ih, ih']

private theorem mem_transport {A B : Type*} [Field A] [Field B] (e : A ≃+* B) (z : A) :
    e z ∈ dicksonSquareImage B ↔ z ∈ dicksonSquareImage A := by
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨v,rfl⟩ := e.surjective y
    refine ⟨v,fun h => hy (h ▸ e.map_zero),e.injective ?_⟩
    simpa only [map_dickson, map_pow] using eq
  · rintro ⟨v,hv,rfl⟩
    refine ⟨e v,fun h => hv (e.injective (h.trans e.map_zero.symm)),?_⟩
    rw [map_dickson, map_pow]

/-- In every field of order 243 the first-kind Dickson polynomial D₁₅₅(x,1)
maps the nonzero squares onto a skew (243,121,60) difference set. -/
theorem dickson_155_in_every_field (L : Type*) [Field L] (hc : Nat.card L = 243) :
    (dicksonSquareImage L).ncard = 121 ∧ 0 ∉ dicksonSquareImage L ∧
    (∀ x : L, x ≠ 0 → (x ∈ dicksonSquareImage L ↔ -x ∉ dicksonSquareImage L)) ∧
    ∀ t : L, t ≠ 0 →
      {x : L | x ∈ dicksonSquareImage L ∧ x+t ∈ dicksonSquareImage L}.ncard = 60 := by
  classical
  let : Finite K243 := Nat.finite_of_card_ne_zero (field_card ▸ by decide)
  let : Finite L := Nat.finite_of_card_ne_zero (hc ▸ by decide)
  let : Fintype K243 := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  let e := FiniteField.ringEquivOfCardEq (K := K243) (K' := L)
    (by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, field_card, hc])
  have img (s : Set K243) (z : K243) : e z ∈ e '' s ↔ z ∈ s := by
    constructor
    · rintro ⟨u,hu,h⟩
      obtain rfl := e.injective h
      exact hu
    · exact fun h => ⟨z,h,rfl⟩
  obtain ⟨_,hcard,hzero,hskew,hdiff⟩ := polynomial_skew_difference_set
  change (dicksonSquareImage K243).ncard = 121 at hcard
  change (0 : K243) ∉ dicksonSquareImage K243 at hzero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq : dicksonSquareImage L = e '' dicksonSquareImage K243 := by
      ext x
      obtain ⟨v,rfl⟩ := e.surjective x
      rw [mem_transport, img]
    rwa [eq, Set.ncard_image_of_injective _ e.injective]
  · rwa [← e.map_zero, mem_transport]
  · intro x hx
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [← e.map_neg, mem_transport, mem_transport]
    exact hskew v (fun h => hx (h ▸ e.map_zero))
  · intro t ht
    obtain ⟨d,rfl⟩ := e.surjective t
    have eq : {x : L | x ∈ dicksonSquareImage L ∧ x+e d ∈ dicksonSquareImage L} =
        e '' {v : K243 | v ∈ polynomialImage ∧ v+d ∈ polynomialImage} := by
      ext y
      obtain ⟨v,rfl⟩ := e.surjective y
      rw [img]
      simp only [Set.mem_ofPred_eq, ← map_add, mem_transport]
      rfl
    rw [eq, Set.ncard_image_of_injective _ e.injective]
    exact hdiff d (fun h => ht (h ▸ e.map_zero))

#print axioms dickson_155_in_every_field

end DicksonFinite155

/-! # Affine inequivalence of the order-155 construction
A Sylow subgroup of order five reduces unrestricted affine equivalence
to four small tests on Frobenius conjugates. -/

/-! ## Sylow alignment and the counting invariant -/

open MulAction
open scoped Pointwise
namespace DicksonSymmetry

private theorem toSylow {G : Type*} [Group G] [Finite G] (x : G) (h : orderOf x = 5)
    (h25 : ¬25 ∣ Nat.card G) :
    Nat.card (Subgroup.zpowers x) = 5^(Nat.card G).factorization 5 := by
  have hp : Nat.Prime 5 := by decide
  have hc : Nat.card (Subgroup.zpowers x) = 5 := by
    let : Fintype G := Fintype.ofFinite _
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_zpowers, h]
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hlo : 1 ≤ (Nat.card G).factorization 5 := by
    apply (hp.pow_dvd_iff_le_factorization hpos).mp
    rw [pow_one, ← hc]
    exact Subgroup.card_subgroup_dvd_card _
  have hhi : ¬ 2 ≤ (Nat.card G).factorization 5 := by
    intro hh
    exact h25 ((hp.pow_dvd_iff_le_factorization hpos).mpr hh)
  rw [show (Nat.card G).factorization 5=1 by omega, pow_one, hc]

/-- In a group whose order is divisible by five only once, every order-five element
can be conjugated to a power of any other order-five element. -/
theorem conjugate_to_fifth_power {G : Type*} [Group G] [Finite G] (g f : G)
    (hg : orderOf g = 5) (hf : orderOf f = 5) (h25 : ¬25 ∣ Nat.card G) :
    ∃ a : G, ∃ j : Fin 5, a*g*a⁻¹ = f^j.val := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P := Sylow.ofCard (p := 5) (Subgroup.zpowers g) (toSylow g hg h25)
  let Q := Sylow.ofCard (p := 5) (Subgroup.zpowers f) (toSylow f hf h25)
  obtain ⟨a,ha⟩ := exists_smul_eq G P Q
  have cm : MulAut.conj a g ∈ (MulAut.conj a • (P : Subgroup G)) :=
    Subgroup.smul_mem_pointwise_smul g (MulAut.conj a) _ (Subgroup.mem_zpowers g)
  rw [← Sylow.coe_subgroup_smul, ha] at cm
  change a*g*a⁻¹ ∈ Subgroup.zpowers f at cm
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp
    ((isOfFinOrder_of_finite f).mem_zpowers_iff_mem_range_orderOf.mp cm)
  rw [Finset.mem_range, hf] at hj
  exact ⟨a,⟨j,hj⟩,eq.symm⟩

#print axioms conjugate_to_fifth_power

open DicksonFinite155

abbrev GL5 := V ≃ₗ[F] V

theorem gl5_no25 : ¬25 ∣ Nat.card GL5 := by
  classical
  have hd : Module.finrank F V = 5 := by norm_num [Module.finrank_prod]
  let basis : Module.Basis (Fin 5) F V := (Module.finBasis F V).reindex (finCongr hd)
  let e := (Matrix.GeneralLinearGroup.toLin' basis).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv F V)
  rw [← Nat.card_congr e.toEquiv, Matrix.card_GL_field]
  change ¬25 ∣ ∏ i : Fin 5, ((3:ℕ)^5 - 3^i.val)
  decide +kernel

def statSet (D : Set V) (g : GL5) : Set V :=
  {x | x ∈ D ∧ x+g x ∈ D ∧ x+g x+g (g x) ∈ D}

def stabilizer (D : Set V) : Subgroup GL5 where
  carrier := {g | ∀ x, g x ∈ D ↔ x ∈ D}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun hg hf x => (hg _).trans (hf x)
  inv_mem' := by
    intro g hg x
    have h := hg (g.symm x)
    rw [g.apply_symm_apply] at h
    exact h.symm

theorem card_stat_conjugate (A B : Set V) (g l : GL5)
    (h : ∀ x, l x ∈ B ↔ x ∈ A) :
    (statSet A g).ncard = (statSet B (l*g*l⁻¹)).ncard := by
  have him : statSet B (l*g*l⁻¹) = l '' statSet A g := by
    ext y
    obtain ⟨x,rfl⟩ := l.surjective y
    have hs : l x ∈ l '' statSet A g ↔ x ∈ statSet A g := by
      constructor
      · rintro ⟨v,hv,he⟩
        obtain rfl := l.injective he
        exact hv
      · exact fun hh => ⟨x,hh,rfl⟩
    rw [hs]
    change (_ ∈ B ∧ _ ∈ B ∧ _ ∈ B) ↔ (_ ∈ A ∧ _ ∈ A ∧ _ ∈ A)
    simp only [mul_apply_eq_comp, LinearEquiv.coe_inv, l.symm_apply_apply,
      ← map_add, h]
  rw [him, Set.ncard_image_of_injective _ l.injective]

/-- One source statistic separates the two sets if every power of the target's
order-five automorphism has a different statistic. -/
theorem separate (A B : Set V) (g f : GL5)
    (ga : g ∈ stabilizer A) (fb : f ∈ stabilizer B)
    (hg : orderOf g=5) (hf : orderOf f=5)
    (hn : ∀ j : Fin 5, (statSet B (f^j.val)).ncard ≠ (statSet A g).ncard) :
    ¬ ∃ l : GL5, ∀ x, l x ∈ B ↔ x ∈ A := by
  rintro ⟨l,hl⟩
  let : Finite GL5 := Finite.of_injective (fun a : GL5 => (a : V → V))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  let z : GL5 := MulAut.conj l g
  have hz : z ∈ stabilizer B := by
    intro x
    obtain ⟨v,rfl⟩ := l.surjective x
    change (l*g*l⁻¹) (l v) ∈ B ↔ l v ∈ B
    simp only [mul_apply_eq_comp, LinearEquiv.coe_inv, l.symm_apply_apply, hl]
    exact ga v
  let h : stabilizer B := ⟨z,hz⟩
  let k : stabilizer B := ⟨f,fb⟩
  have hho : orderOf h=5 := (Subgroup.orderOf_mk _ _).trans (((MulAut.conj l).orderOf_eq g).trans hg)
  have hko : orderOf k=5 := (Subgroup.orderOf_mk _ _).trans hf
  have small : ¬25 ∣ Nat.card (stabilizer B) :=
    fun hd => gl5_no25 (dvd_trans hd (Subgroup.card_subgroup_dvd_card _))
  obtain ⟨a,j,hj⟩ := conjugate_to_fifth_power h k hho hko small
  have ew := congrArg (fun w : stabilizer B => (w : GL5)) hj
  change (a:GL5)*z*(a:GL5)⁻¹=f^j.val at ew
  apply hn j
  rw [← ew]
  exact ((card_stat_conjugate A B g l hl).trans (card_stat_conjugate B B z a a.2)).symm

#print axioms gl5_no25
#print axioms card_stat_conjugate
#print axioms separate
end DicksonSymmetry

/-! ## Coordinate tests for the eight earlier patterns -/

open DicksonFinite155
namespace DicksonSymmetry

def cube (v : V) : V :=
  let (a,b,c,d,e) := v
  (a-d,d-c,c+e,b+e,e-d)

theorem five_cubes : ∀ x : V, cube (cube (cube (cube (cube x)))) = x := by decide +kernel

def frob : GL5 where
  toFun := cube
  invFun := fun x => cube (cube (cube (cube x)))
  left_inv := five_cubes
  right_inv := five_cubes
  map_add' x y := by
    rcases x with ⟨a,b,c,d,e⟩
    rcases y with ⟨f,g,h,i,j⟩
    ext <;> simp [cube] <;> abel
  map_smul' k x := by
    rcases x with ⟨a,b,c,d,e⟩
    ext <;> simp [cube, smul_eq_mul, mul_add, mul_sub]

theorem frob_five : frob^5 = 1 := by
  apply LinearEquiv.ext
  exact five_cubes

theorem frob_order : orderOf frob = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime frob_five
  intro h
  have eq := congrArg (fun g : GL5 => g (point 3)) h
  have ne : cube (point 3) ≠ point 3 := by decide +kernel
  exact ne eq

theorem frob_sq_order : orderOf (frob^2) = 5 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply orderOf_eq_prime
  · rw [← pow_mul, Nat.mul_comm, pow_mul, frob_five, one_pow]
  · intro h
    have eq := congrArg (fun g : GL5 => g (point 3)) h
    have ne : cube (cube (point 3)) ≠ point 3 := by decide +kernel
    exact ne eq

def refMasks : Array ℕ := #[
  5193848684359254776806519010747242391592472812791264951029977023842074562,
  13008763892578861468108713702869825392978205457122659640205198813933475996,
  13488541775877848628428631041733946640944721109375130044621216341618710170,
  8509562511892528443624476452575457062735984961784965751441182710796831290,
  39850794444639441265104051221953934539781104834297886116892615575888268,
  1539791688626831653759552268189028541463039607889030071973898806055058130,
  10443078051318594150283728995051716078523216291649273612312964549988040404,
  2082502612796581174503495835682702085453191806577201274437889175937963124]

def ref (i : Fin 8) : ℕ := refMasks[i.val]!
def markedSet (m : ℕ) : Set V := {x | m.testBit (code x) = true}
def markedCount (m j : ℕ) : ℕ := (Finset.univ.filter (fun x : V =>
  let y := cube^[j] x
  let z := cube^[j] y
  m.testBit (code x) && m.testBit (code (x+y)) && m.testBit (code (x+y+z)))).card

theorem pow_apply (j : ℕ) (x : V) : (frob^j) x = cube^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [pow_succ, mul_apply_eq_comp, ih]; rfl

theorem stat_count (m j : ℕ) : (statSet (markedSet m) (frob^j)).ncard = markedCount m j := by
  unfold markedCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [statSet, markedSet, pow_apply, and_assoc]

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem src_stable : frob^2 ∈ stabilizer (markedSet mask) := by
  change ∀ x : V, mask.testBit (code (cube (cube x))) = true ↔ mask.testBit (code x) = true
  decide +kernel

theorem ref_stable : ∀ i : Fin 8, frob ∈ stabilizer (markedSet (ref i)) := by
  change ∀ (i : Fin 8) (x : V),
    (ref i).testBit (code (cube x)) = true ↔ (ref i).testBit (code x) = true
  decide +kernel

theorem source_count : markedCount mask 2 = 15 := by decide +kernel
theorem target_counts : ∀ (i : Fin 8) (j : Fin 5), markedCount (ref i) j.val ≠ 15 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem ref_skew : ∀ (i : Fin 8) (v : V), v ∈ markedSet (ref i) → -v ∉ markedSet (ref i) := by
  change ∀ (i : Fin 8) (v : V), (ref i).testBit (code v) = true → ¬(ref i).testBit (code (-v)) = true
  decide +kernel

private def witness (u : V) : V := point (((List.range 243).find? (fun i =>
  let v := point i
  mask.testBit (code v) && mask.testBit (code (u+u-v)))).getD 0)

theorem center_witness : ∀ u : V, u≠0 → mask.testBit (code (witness u)) = true ∧
    mask.testBit (code (u+u-witness u)) = true := by
  decide +kernel

theorem source_center_unique (u : V) (h : ∀ v : V, v ∈ markedSet mask →
    u+u-v ∉ markedSet mask) : u=0 := by
  by_contra hn
  obtain ⟨h1,h2⟩ := center_witness u hn
  exact h (witness u) h1 h2

theorem finite_affine_separation (i : Fin 8) :
    ¬ ∃ (l : GL5) (c : V), ∀ x, l x+c ∈ markedSet (ref i) ↔ x ∈ markedSet mask := by
  rintro ⟨l,c,hl⟩
  let u := l.symm (-c)
  have hu : l u = -c := l.apply_symm_apply _
  have hu0 : u=0 := by
    apply source_center_unique
    intro v hv hn
    have h := (hl _).mpr hn
    rw [map_sub, map_add, hu] at h
    apply ref_skew i _ ((hl v).mpr hv)
    convert h using 1
    abel
  have hc : c=0 := by simpa [hu0] using hu.symm
  have sep := separate (markedSet mask) (markedSet (ref i)) (frob^2) frob
    src_stable (ref_stable i) frob_sq_order frob_order (by
      intro j
      rw [stat_count, stat_count, source_count]
      exact target_counts i j)
  exact sep ⟨l,by simpa [hc] using hl⟩

#print axioms finite_affine_separation
end DicksonSymmetry

/-! ## Identification of the earlier polynomial images -/

open DicksonHigherOrders DicksonFinite155
namespace DicksonSymmetry

local instance referenceFieldFact : Fact (Irreducible defining) := ⟨defining_irreducible⟩

def powerV (v : V) (n : ℕ) : V :=
  if n=0 then point 1 else if v=0 then 0 else P ((index v*n : ℕ) : ZMod 242)

def unitV (positive : Bool) : V := if positive then point 1 else -point 1
def orderV (v : V) (positive : Bool) : ℕ → V
  | 0 => twoPoint
  | 1 => v
  | n+2 => multiplication v (orderV v positive (n+1)) -
        multiplication (unitV positive) (orderV v positive n)

private theorem eval_one : evaluate root (point 1) = 1 := by
  change evaluate root (1,0,0,0,0) = 1
  simp [evaluate]

private theorem eval_two : evaluate root twoPoint = 2 := by
  simp [evaluate,twoPoint]
  exact map_ofNat _ 2

private theorem eval_sub (v w : V) : evaluate root (v-w) = evaluate root v-evaluate root w := by
  rw [sub_eq_add_neg,evaluate_add,evaluate_neg,sub_eq_add_neg]

private theorem eval_power (v : V) (n : ℕ) : evaluate root (powerV v n) = (evaluate root v)^n := by
  by_cases hn : n=0
  · simp [powerV,hn,eval_one]
  by_cases hv : v=0
  · simp [powerV,hv,hn]
  rw [powerV, ite_eq_right hn, ite_eq_right hv, evaluate_P root root_relation (index v*n), pow_mul,
    ← evaluate_P root root_relation (index v), P_index v hv]

private theorem eval_order (v : V) (p : Bool) (n : ℕ) :
    evaluate root (orderV v p n) = dickson (evaluate root v) (if p then 1 else -1) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact eval_two
  | one => rfl
  | more k ih ih' =>
    rw [orderV, eval_sub, evaluate_multiplication root root_relation,
      evaluate_multiplication root root_relation, ih, ih', dickson]
    cases p <;> simp [unitV,evaluate_neg,eval_one]

/-- Inputs 0–6 give the seven Ding–Pott–Wang sets. Input 7 gives the
Coulter–Kosick class (vii). The input x ranges over all nonzero field elements. -/
def formula {T : Type*} [AddCommGroup T] (power : T → ℕ → T)
    (order : T → Bool → ℕ → T) (i : Fin 8) (x : T) : T :=
  let y := power x 2
  match i.val with
  | 0 => y
  | 1 => order y false 5
  | 2 => order y true 5
  | 3 => power y 57 + power y 27 - y
  | 4 => power y 57 - power y 27 - y
  | 5 => order y true 7
  | 6 => order y false 7
  | _ =>
    let z := power x 3 - x
    (-(power z 6)) - power z 36 + power z 30 + power z 28 + power z 4 - y

def fieldValue {K : Type*} [Field K] (i : Fin 8) (x : K) : K :=
  formula (fun t n => t^n) (fun y pos => dickson y (if pos then 1 else -1)) i x

def prior (K : Type*) [Field K] (i : Fin 8) : Set K :=
  {b | ∃ x : K, x≠0 ∧ fieldValue i x=b}

def valueV (i : Fin 8) (v : V) := formula powerV orderV i v

theorem eval_valueV (i : Fin 8) (v : V) :
    evaluate root (valueV i v) = fieldValue i (evaluate root v) := by
  fin_cases i <;> simp [valueV,fieldValue,formula,eval_power,eval_order,eval_sub,
    evaluate_add,evaluate_neg]

def computed (i : Fin 8) : Finset V :=
  (Finset.univ.filter (fun v : V => v ≠ 0)).image (valueV i)
def announced (i : Fin 8) : Finset V :=
  Finset.univ.filter (fun v : V => (ref i).testBit (code v))

set_option maxRecDepth 20000
set_option maxHeartbeats 0

/-- Exact coordinate codes for the eight earlier polynomial maps. -/
private def outputs : Array ℕ := #[
  0, 1, 1, 9, 16, 13, 9, 13, 16, 81, 100, 91, 144, 142, 157, 117, 112, 133, 81, 91, 100, 117, 133, 112,
  144, 157, 142, 15, 70, 43, 186, 238, 208, 105, 154, 130, 94, 140, 131, 76, 38, 8, 211, 179, 218, 92, 153, 108,
  47, 6, 66, 236, 192, 177, 15, 43, 70, 105, 130, 154, 186, 208, 238, 92, 108, 153, 236, 177, 192, 47, 66, 6,
  94, 131, 140, 211, 218, 179, 76, 8, 38, 135, 55, 217, 151, 68, 227, 149, 69, 225, 237, 148, 58, 190, 134, 41,
  170, 99, 12, 231, 160, 61, 184, 83, 17, 209, 111, 42, 132, 25, 241, 31, 164, 143, 191, 84, 60, 205, 89, 80,
  104, 63, 195, 72, 202, 88, 197, 96, 78, 147, 46, 169, 10, 239, 116, 87, 34, 223, 175, 119, 71, 11, 201, 150,
  185, 120, 57, 54, 187, 121, 115, 74, 176, 172, 128, 56, 53, 219, 90, 156, 7, 199, 135, 217, 55, 149, 225, 69,
  151, 227, 68, 231, 61, 160, 209, 42, 111, 184, 17, 83, 237, 58, 148, 170, 12, 99, 190, 41, 134, 87, 223, 34,
  11, 150, 201, 175, 71, 119, 172, 56, 128, 156, 199, 7, 53, 90, 219, 185, 57, 120, 115, 176, 74, 54, 121, 187,
  132, 241, 25, 191, 60, 84, 31, 143, 164, 197, 78, 96, 10, 116, 239, 147, 169, 46, 205, 80, 89, 72, 88, 202,
  104, 195, 63, 0, 2, 2, 25, 215, 160, 25, 160, 215, 214, 162, 228, 37, 212, 115, 123, 234, 4, 214, 228, 162,
  123, 4, 234, 37, 115, 212, 76, 124, 164, 3, 26, 11, 52, 227, 85, 41, 146, 177, 153, 134, 104, 171, 97, 12,
  152, 242, 60, 20, 28, 64, 205, 107, 61, 76, 164, 124, 52, 85, 227, 3, 11, 26, 152, 60, 242, 205, 61, 107,
  20, 64, 28, 41, 177, 146, 171, 12, 97, 153, 104, 134, 197, 168, 224, 159, 78, 241, 18, 128, 236, 21, 34, 63,
  36, 183, 142, 65, 157, 223, 210, 199, 195, 71, 167, 126, 93, 218, 53, 192, 80, 92, 98, 135, 131, 57, 240, 145,
  130, 207, 51, 86, 108, 143, 161, 50, 180, 106, 222, 42, 220, 230, 238, 48, 219, 94, 231, 156, 55, 147, 182, 35,
  77, 27, 17, 163, 154, 38, 165, 23, 95, 172, 191, 235, 7, 190, 140, 89, 217, 31, 173, 174, 179, 197, 224, 168,
  18, 236, 128, 159, 241, 78, 210, 195, 199, 93, 53, 218, 71, 126, 167, 21, 63, 34, 65, 223, 157, 36, 142, 183,
  231, 55, 156, 77, 17, 27, 147, 35, 182, 7, 140, 190, 173, 179, 174, 89, 31, 217, 163, 38, 154, 172, 235, 191,
  165, 95, 23, 192, 92, 80, 57, 145, 240, 98, 131, 135, 106, 42, 222, 48, 94, 219, 220, 238, 230, 130, 51, 207,
  161, 180, 50, 86, 143, 108, 0, 1, 1, 10, 226, 117, 10, 117, 226, 97, 143, 134, 105, 42, 224, 106, 177, 7,
  97, 134, 143, 106, 7, 177, 105, 224, 42, 16, 59, 47, 153, 15, 194, 211, 36, 115, 241, 167, 200, 28, 205, 129,
  84, 227, 51, 45, 52, 49, 85, 55, 195, 223, 3, 109, 16, 47, 59, 211, 115, 36, 153, 194, 15, 45, 49, 52,
  223, 109, 3, 85, 195, 55, 241, 200, 167, 84, 51, 227, 28, 129, 205, 19, 82, 171, 220, 201, 184, 114, 70, 187,
  14, 149, 202, 240, 188, 213, 126, 46, 208, 182, 38, 136, 139, 156, 148, 35, 186, 150, 196, 4, 135, 230, 172, 206,
  173, 96, 12, 22, 118, 222, 27, 53, 39, 61, 212, 92, 57, 144, 242, 9, 80, 30, 44, 237, 81, 141, 180, 41,
  233, 217, 239, 69, 190, 103, 26, 83, 175, 89, 145, 131, 169, 119, 77, 108, 165, 62, 199, 228, 178, 37, 203, 125,
  19, 171, 82, 114, 187, 70, 220, 184, 201, 182, 136, 38, 35, 150, 186, 139, 148, 156, 14, 202, 149, 126, 208, 46,
  240, 213, 188, 141, 41, 180, 69, 103, 190, 233, 239, 217, 108, 62, 165, 37, 125, 203, 199, 178, 228, 26, 175, 83,
  169, 77, 119, 89, 131, 145, 196, 135, 4, 173, 12, 96, 230, 206, 172, 57, 242, 144, 44, 81, 237, 9, 30, 80,
  22, 222, 118, 61, 92, 212, 27, 39, 53, 0, 1, 1, 69, 230, 47, 69, 47, 230, 208, 179, 77, 5, 31, 216,
  150, 197, 126, 208, 77, 179, 150, 126, 197, 5, 216, 31, 148, 3, 187, 78, 160, 127, 181, 189, 140, 59, 68, 180,
  145, 113, 153, 29, 192, 79, 20, 224, 131, 184, 35, 130, 44, 99, 28, 148, 187, 3, 181, 140, 189, 78, 127, 160,
  20, 131, 224, 44, 28, 99, 184, 130, 35, 59, 180, 68, 29, 79, 192, 145, 153, 113, 177, 214, 36, 17, 174, 46,
  27, 239, 202, 167, 9, 81, 51, 23, 61, 238, 152, 83, 120, 114, 228, 221, 191, 236, 11, 183, 119, 80, 85, 101,
  74, 14, 4, 158, 229, 231, 195, 123, 173, 111, 226, 165, 142, 169, 26, 104, 166, 155, 94, 218, 75, 182, 15, 117,
  156, 97, 122, 24, 157, 63, 164, 154, 33, 71, 168, 186, 220, 175, 60, 201, 207, 147, 67, 212, 190, 73, 106, 217,
  242, 50, 143, 177, 36, 214, 27, 202, 239, 17, 46, 174, 120, 228, 114, 11, 119, 183, 221, 236, 191, 167, 81, 9,
  238, 83, 152, 51, 61, 23, 156, 122, 97, 164, 33, 154, 24, 63, 157, 67, 190, 212, 242, 143, 50, 73, 217, 106,
  71, 186, 168, 201, 147, 207, 220, 60, 175, 80, 101, 85, 158, 231, 229, 74, 4, 14, 104, 155, 166, 182, 117, 15,
  94, 75, 218, 195, 173, 123, 142, 26, 169, 111, 165, 226, 0, 2, 2, 127, 116, 21, 127, 21, 116, 125, 45, 50,
  101, 161, 46, 19, 188, 214, 125, 50, 45, 19, 214, 188, 101, 46, 161, 33, 13, 48, 89, 111, 32, 122, 83, 64,
  211, 179, 87, 40, 154, 216, 113, 162, 186, 72, 114, 185, 22, 123, 203, 84, 60, 8, 33, 48, 13, 122, 64, 83,
  89, 32, 111, 72, 185, 114, 84, 8, 60, 22, 203, 123, 211, 87, 179, 113, 186, 162, 40, 216, 154, 209, 66, 226,
  175, 3, 31, 43, 221, 215, 225, 24, 124, 14, 100, 176, 150, 182, 140, 197, 96, 90, 102, 134, 120, 184, 230, 231,
  158, 110, 78, 130, 105, 132, 119, 73, 95, 151, 121, 59, 142, 144, 56, 118, 213, 23, 234, 67, 201, 99, 55, 232,
  58, 75, 18, 155, 137, 157, 138, 7, 74, 68, 92, 193, 169, 27, 192, 20, 49, 82, 104, 167, 208, 191, 198, 79,
  218, 204, 189, 44, 112, 170, 209, 226, 66, 43, 215, 221, 175, 31, 3, 197, 90, 96, 184, 231, 230, 102, 120, 134,
  225, 124, 24, 150, 140, 182, 14, 176, 100, 155, 157, 137, 68, 193, 92, 138, 74, 7, 191, 79, 198, 44, 170, 112,
  218, 189, 204, 169, 192, 27, 104, 208, 167, 20, 82, 49, 158, 78, 110, 119, 95, 73, 130, 132, 105, 234, 201, 67,
  58, 18, 75, 99, 232, 55, 151, 59, 121, 118, 23, 213, 142, 56, 144, 0, 1, 1, 91, 7, 232, 91, 232, 7,
  78, 64, 238, 84, 163, 225, 154, 95, 11, 78, 238, 64, 154, 11, 95, 84, 225, 163, 133, 55, 32, 175, 62, 120,
  96, 13, 93, 23, 41, 185, 94, 34, 67, 144, 235, 58, 9, 233, 228, 191, 17, 161, 123, 205, 209, 133, 32, 55,
  96, 93, 13, 175, 120, 62, 9, 228, 233, 123, 209, 205, 191, 161, 17, 23, 185, 41, 144, 58, 235, 94, 67, 34,
  165, 148, 103, 66, 115, 110, 89, 6, 193, 92, 54, 102, 30, 15, 4, 100, 227, 137, 199, 50, 176, 99, 208, 178,
  112, 57, 204, 113, 63, 128, 135, 214, 170, 43, 105, 159, 180, 239, 139, 108, 20, 151, 234, 218, 147, 65, 211, 116,
  129, 184, 68, 134, 88, 138, 73, 164, 25, 111, 150, 196, 141, 169, 74, 121, 12, 40, 71, 157, 162, 198, 42, 72,
  219, 160, 122, 76, 236, 101, 194, 69, 28, 165, 103, 148, 89, 193, 6, 66, 110, 115, 199, 176, 50, 112, 204, 57,
  99, 178, 208, 92, 102, 54, 100, 137, 227, 30, 4, 15, 73, 25, 164, 141, 74, 169, 111, 196, 150, 219, 122, 160,
  194, 28, 69, 76, 101, 236, 121, 40, 12, 198, 72, 42, 71, 162, 157, 113, 128, 63, 43, 159, 105, 135, 170, 214,
  65, 116, 211, 134, 138, 88, 129, 68, 184, 180, 139, 239, 234, 147, 218, 108, 151, 20, 0, 2, 2, 105, 92, 159,
  105, 159, 92, 101, 115, 58, 10, 196, 34, 113, 12, 116, 101, 58, 115, 113, 116, 12, 10, 34, 196, 84, 134, 163,
  238, 212, 179, 149, 76, 141, 6, 155, 138, 240, 36, 188, 16, 129, 219, 187, 200, 4, 67, 13, 42, 91, 216, 193,
  84, 163, 134, 149, 141, 76, 238, 179, 212, 187, 4, 200, 91, 193, 216, 67, 42, 13, 6, 138, 155, 16, 219, 129,
  240, 188, 36, 180, 117, 109, 146, 9, 153, 7, 144, 235, 55, 211, 65, 136, 202, 28, 107, 148, 217, 189, 54, 232,
  130, 17, 106, 86, 239, 80, 45, 52, 242, 158, 88, 32, 128, 237, 178, 228, 47, 39, 79, 133, 102, 57, 73, 225,
  62, 70, 25, 145, 147, 142, 89, 96, 93, 82, 171, 224, 60, 71, 85, 97, 11, 197, 210, 15, 190, 43, 122, 227,
  156, 69, 98, 173, 37, 203, 51, 222, 118, 206, 81, 165, 180, 109, 117, 7, 235, 144, 146, 153, 9, 189, 232, 54,
  86, 80, 239, 130, 106, 17, 55, 65, 211, 107, 217, 148, 136, 28, 202, 82, 224, 171, 97, 197, 11, 60, 85, 71,
  173, 203, 37, 206, 165, 81, 51, 118, 222, 210, 190, 15, 156, 98, 69, 43, 227, 122, 45, 242, 52, 128, 178, 237,
  158, 32, 88, 62, 25, 70, 89, 93, 96, 145, 142, 147, 228, 39, 47, 57, 225, 73, 79, 102, 133, 0, 2, 2,
  166, 168, 162, 166, 162, 168, 66, 77, 59, 10, 21, 6, 121, 126, 114, 66, 59, 77, 121, 114, 126, 10, 6, 21,
  181, 207, 234, 113, 142, 82, 149, 91, 124, 240, 170, 206, 193, 231, 180, 16, 48, 54, 227, 163, 208, 72, 14, 35,
  222, 185, 200, 181, 234, 207, 149, 124, 91, 113, 82, 142, 227, 208, 163, 222, 200, 185, 72, 35, 14, 240, 206, 170,
  16, 54, 48, 193, 180, 231, 175, 12, 93, 125, 199, 40, 152, 229, 64, 183, 5, 95, 235, 57, 150, 49, 108, 204,
  209, 37, 109, 45, 122, 197, 213, 41, 110, 165, 32, 140, 151, 171, 39, 133, 237, 18, 169, 42, 159, 176, 52, 136,
  26, 112, 226, 215, 70, 88, 60, 101, 203, 174, 29, 161, 4, 138, 192, 188, 73, 130, 179, 67, 118, 19, 135, 198,
  44, 100, 220, 137, 205, 22, 31, 102, 228, 104, 232, 28, 65, 115, 184, 175, 93, 12, 152, 64, 229, 125, 40, 199,
  209, 109, 37, 213, 110, 41, 45, 197, 122, 183, 95, 5, 49, 204, 108, 235, 150, 57, 4, 192, 138, 179, 118, 67,
  188, 130, 73, 31, 228, 102, 65, 184, 115, 104, 28, 232, 19, 198, 135, 137, 22, 205, 44, 220, 100, 165, 140, 32,
  133, 18, 237, 151, 39, 171, 215, 88, 70, 174, 161, 29, 60, 203, 101, 169, 159, 42, 26, 226, 112, 176, 136, 52]

/-- A nonzero input for every marked target point. -/
private def inputs : Array ℕ := #[
  0, 1, 0, 0, 0, 0, 49, 160, 41, 3, 132, 141, 98, 5, 0, 27, 4, 104, 0, 0, 0, 0, 0, 0,
  0, 109, 0, 0, 0, 0, 0, 111, 0, 0, 136, 0, 0, 0, 40, 0, 0, 95, 107, 29, 0, 0, 130, 48,
  0, 0, 0, 0, 0, 156, 147, 82, 155, 146, 92, 0, 116, 101, 0, 121, 0, 0, 50, 0, 85, 88, 28, 140,
  123, 0, 151, 0, 39, 0, 128, 0, 119, 9, 0, 103, 115, 0, 0, 135, 125, 118, 158, 11, 45, 0, 36, 0,
  127, 0, 0, 97, 10, 0, 0, 0, 120, 33, 0, 0, 47, 0, 0, 106, 16, 0, 0, 150, 134, 15, 0, 139,
  145, 149, 0, 0, 0, 0, 0, 0, 154, 0, 35, 38, 108, 17, 94, 81, 0, 0, 0, 0, 37, 0, 13, 113,
  12, 0, 0, 129, 91, 87, 143, 84, 0, 46, 34, 0, 159, 14, 0, 0, 100, 0, 0, 0, 112, 0, 0, 0,
  0, 131, 96, 0, 153, 0, 0, 138, 152, 53, 0, 43, 0, 0, 0, 0, 102, 144, 30, 148, 0, 0, 93, 114,
  52, 0, 0, 122, 0, 126, 0, 161, 0, 142, 124, 0, 0, 117, 0, 0, 32, 105, 0, 42, 0, 0, 0, 0,
  0, 83, 44, 157, 0, 0, 0, 137, 0, 89, 0, 86, 0, 0, 0, 99, 0, 0, 0, 0, 51, 90, 31, 133,
  0, 110, 0, 0, 0, 1, 30, 17, 0, 0, 153, 0, 0, 0, 32, 44, 0, 0, 0, 0, 143, 87, 0, 48,
  90, 0, 148, 0, 3, 31, 142, 49, 0, 0, 158, 0, 0, 91, 140, 93, 12, 146, 0, 0, 36, 128, 0, 0,
  0, 0, 0, 132, 0, 124, 119, 33, 107, 0, 137, 0, 114, 0, 0, 47, 53, 0, 92, 50, 96, 0, 0, 0,
  0, 0, 102, 0, 0, 0, 0, 27, 141, 85, 0, 109, 0, 0, 0, 0, 35, 120, 0, 0, 156, 0, 0, 110,
  105, 134, 149, 0, 43, 111, 0, 0, 0, 0, 0, 41, 0, 126, 52, 121, 0, 0, 0, 0, 0, 0, 14, 0,
  0, 0, 0, 0, 0, 0, 15, 28, 0, 104, 0, 88, 0, 117, 113, 0, 0, 40, 112, 0, 0, 0, 0, 155,
  0, 95, 122, 0, 116, 37, 138, 0, 0, 0, 0, 45, 39, 145, 0, 136, 97, 0, 84, 5, 123, 10, 144, 29,
  147, 0, 103, 82, 0, 0, 42, 150, 159, 160, 0, 0, 38, 0, 161, 125, 0, 139, 94, 0, 0, 0, 0, 0,
  0, 154, 151, 108, 0, 0, 101, 0, 81, 0, 100, 0, 0, 0, 0, 0, 51, 0, 118, 0, 0, 99, 0, 13,
  0, 9, 4, 0, 157, 106, 133, 129, 0, 127, 98, 83, 0, 0, 34, 11, 0, 130, 135, 0, 0, 16, 152, 89,
  0, 131, 0, 115, 86, 46, 0, 1, 0, 52, 109, 0, 0, 17, 0, 129, 3, 0, 116, 0, 90, 31, 27, 0,
  0, 81, 0, 0, 117, 0, 0, 0, 144, 120, 39, 0, 131, 0, 0, 0, 0, 105, 34, 159, 100, 122, 0, 137,
  13, 0, 132, 45, 97, 29, 0, 47, 0, 44, 46, 121, 0, 49, 0, 126, 0, 28, 0, 123, 155, 0, 0, 0,
  0, 0, 0, 141, 88, 0, 0, 0, 0, 0, 0, 152, 0, 0, 130, 134, 82, 145, 42, 48, 0, 0, 0, 147,
  0, 0, 125, 0, 0, 0, 115, 9, 0, 0, 0, 0, 0, 143, 0, 12, 15, 0, 153, 53, 0, 0, 0, 0,
  87, 35, 0, 5, 118, 151, 0, 0, 0, 0, 0, 161, 96, 0, 0, 41, 0, 149, 0, 0, 11, 110, 101, 0,
  0, 102, 0, 135, 0, 10, 127, 148, 0, 0, 104, 91, 107, 0, 0, 30, 0, 0, 103, 0, 0, 0, 0, 0,
  0, 0, 0, 154, 0, 37, 0, 150, 0, 83, 112, 114, 0, 146, 0, 16, 158, 0, 136, 0, 99, 0, 86, 0,
  106, 89, 94, 0, 142, 0, 0, 0, 32, 50, 108, 0, 0, 156, 38, 85, 92, 160, 0, 40, 113, 0, 98, 0,
  0, 33, 124, 95, 0, 0, 0, 139, 0, 0, 84, 0, 119, 51, 14, 0, 4, 43, 157, 0, 111, 0, 0, 138,
  0, 0, 0, 133, 0, 140, 93, 36, 128, 0, 1, 0, 28, 113, 12, 0, 0, 0, 91, 0, 105, 0, 0, 112,
  133, 0, 84, 0, 0, 45, 0, 0, 94, 138, 0, 125, 87, 53, 42, 0, 13, 0, 143, 0, 49, 83, 0, 0,
  0, 0, 0, 0, 0, 51, 0, 86, 5, 0, 0, 160, 93, 0, 0, 0, 0, 0, 0, 0, 36, 149, 95, 0,
  140, 0, 0, 0, 153, 37, 3, 0, 144, 0, 156, 111, 131, 0, 11, 30, 44, 108, 92, 0, 98, 0, 109, 0,
  0, 0, 0, 0, 0, 0, 0, 129, 0, 0, 136, 0, 52, 0, 110, 0, 0, 126, 0, 157, 0, 0, 0, 0,
  120, 0, 40, 100, 0, 0, 134, 0, 107, 99, 0, 137, 118, 0, 0, 17, 32, 0, 0, 50, 47, 0, 0, 0,
  0, 0, 0, 0, 0, 35, 0, 123, 161, 0, 39, 0, 152, 27, 0, 15, 0, 97, 41, 142, 128, 135, 139, 114,
  0, 31, 0, 0, 0, 141, 122, 127, 90, 145, 124, 0, 0, 0, 119, 85, 148, 0, 81, 0, 10, 38, 33, 132,
  106, 48, 0, 146, 29, 0, 34, 155, 103, 43, 0, 0, 117, 0, 16, 0, 0, 0, 150, 89, 0, 0, 0, 0,
  151, 9, 0, 0, 0, 154, 0, 82, 0, 14, 158, 130, 0, 147, 102, 0, 0, 46, 0, 121, 0, 101, 115, 4,
  116, 0, 0, 0, 0, 104, 0, 96, 88, 0, 0, 159, 0, 0, 1, 85, 0, 0, 0, 139, 53, 0, 0, 0,
  0, 28, 93, 0, 0, 0, 134, 15, 147, 5, 48, 125, 91, 0, 0, 145, 0, 0, 0, 86, 32, 27, 0, 0,
  0, 0, 0, 0, 39, 0, 0, 87, 159, 10, 14, 0, 29, 148, 11, 0, 0, 0, 0, 130, 122, 0, 132, 119,
  52, 0, 0, 0, 35, 0, 82, 127, 141, 0, 0, 0, 45, 115, 140, 133, 0, 0, 110, 155, 0, 0, 149, 34,
  51, 0, 0, 38, 0, 30, 101, 0, 142, 0, 0, 116, 100, 0, 0, 129, 94, 12, 102, 0, 150, 112, 0, 0,
  0, 0, 109, 31, 160, 42, 46, 0, 4, 0, 123, 114, 104, 118, 33, 49, 92, 9, 0, 3, 0, 0, 111, 0,
  113, 0, 103, 0, 0, 136, 138, 0, 98, 0, 120, 0, 121, 0, 0, 0, 0, 0, 96, 117, 0, 0, 40, 135,
  0, 137, 108, 0, 0, 13, 43, 0, 0, 0, 0, 151, 0, 144, 161, 0, 0, 0, 0, 84, 95, 0, 0, 37,
  0, 0, 97, 0, 105, 47, 44, 0, 16, 158, 0, 153, 146, 143, 0, 0, 0, 99, 154, 0, 0, 128, 0, 50,
  157, 0, 0, 0, 152, 81, 0, 36, 0, 124, 17, 89, 41, 0, 156, 0, 0, 88, 0, 0, 0, 90, 83, 0,
  0, 0, 106, 107, 131, 0, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 95, 0, 88, 4, 0,
  45, 0, 17, 145, 34, 0, 94, 0, 49, 0, 0, 121, 0, 0, 36, 0, 137, 0, 0, 161, 0, 93, 0, 29,
  0, 40, 0, 0, 0, 0, 0, 146, 37, 151, 114, 0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 91, 28, 0,
  106, 44, 0, 0, 0, 31, 109, 10, 126, 84, 41, 131, 160, 0, 147, 152, 135, 143, 0, 156, 0, 9, 0, 0,
  0, 0, 0, 12, 0, 0, 0, 133, 87, 0, 3, 90, 35, 39, 16, 33, 0, 0, 102, 96, 158, 92, 83, 0,
  115, 0, 0, 120, 0, 86, 138, 105, 108, 0, 85, 128, 0, 0, 0, 32, 144, 155, 51, 0, 0, 0, 0, 110,
  129, 0, 0, 0, 27, 132, 111, 0, 98, 134, 119, 0, 141, 0, 0, 42, 0, 0, 125, 82, 0, 139, 122, 0,
  0, 15, 0, 0, 148, 0, 116, 154, 50, 149, 13, 136, 81, 0, 0, 0, 142, 113, 0, 0, 0, 0, 30, 101,
  0, 104, 0, 117, 0, 0, 0, 130, 38, 0, 0, 0, 0, 0, 48, 0, 89, 159, 0, 140, 0, 150, 99, 0,
  0, 0, 0, 107, 52, 0, 0, 103, 53, 0, 127, 0, 0, 112, 0, 0, 0, 124, 153, 0, 0, 0, 0, 0,
  14, 0, 97, 47, 0, 0, 0, 5, 46, 123, 43, 157, 0, 11, 118, 0, 0, 0, 0, 0, 1, 0, 47, 0,
  36, 87, 0, 85, 12, 142, 16, 49, 0, 145, 42, 103, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 95, 0,
  0, 0, 113, 0, 14, 0, 40, 154, 0, 119, 0, 0, 50, 147, 0, 108, 0, 118, 0, 0, 0, 156, 109, 0,
  100, 90, 0, 123, 11, 0, 138, 0, 126, 0, 0, 92, 0, 48, 0, 151, 127, 139, 0, 124, 0, 0, 34, 0,
  0, 120, 107, 160, 135, 0, 27, 140, 105, 0, 112, 132, 0, 51, 4, 134, 0, 0, 133, 141, 152, 0, 0, 9,
  122, 0, 0, 3, 104, 96, 0, 83, 0, 0, 0, 15, 0, 10, 17, 82, 158, 0, 0, 0, 148, 0, 0, 0,
  0, 0, 114, 43, 102, 0, 0, 121, 28, 0, 93, 0, 38, 0, 0, 35, 131, 0, 88, 129, 84, 130, 97, 33,
  0, 0, 0, 86, 0, 37, 150, 0, 111, 5, 0, 0, 0, 29, 0, 161, 0, 0, 0, 0, 0, 136, 0, 153,
  0, 0, 0, 0, 116, 32, 81, 0, 0, 0, 0, 0, 0, 45, 41, 99, 146, 0, 0, 53, 0, 0, 13, 143,
  0, 0, 46, 0, 94, 155, 0, 0, 159, 0, 0, 0, 144, 91, 31, 0, 0, 0, 52, 98, 0, 44, 0, 0,
  157, 0, 137, 125, 0, 149, 117, 0, 0, 0, 101, 0, 0, 89, 0, 115, 30, 106, 39, 0, 110, 0, 0, 1,
  0, 135, 91, 14, 0, 0, 0, 12, 0, 82, 0, 49, 0, 42, 0, 116, 144, 0, 13, 152, 0, 0, 0, 123,
  0, 158, 133, 0, 153, 109, 0, 0, 50, 0, 100, 0, 113, 86, 106, 118, 0, 147, 102, 0, 0, 43, 96, 0,
  0, 121, 0, 44, 0, 0, 94, 0, 11, 129, 0, 0, 0, 89, 159, 9, 142, 0, 0, 127, 0, 48, 139, 0,
  0, 0, 10, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 128, 0, 0, 34, 0, 83, 0, 92, 0, 0, 0,
  0, 148, 130, 154, 0, 156, 0, 0, 0, 97, 101, 107, 0, 124, 30, 17, 160, 0, 0, 143, 0, 0, 15, 103,
  0, 35, 84, 16, 0, 0, 0, 140, 0, 0, 114, 0, 145, 122, 150, 136, 0, 110, 0, 31, 0, 0, 0, 0,
  0, 0, 33, 95, 111, 87, 0, 0, 0, 0, 0, 0, 119, 0, 134, 5, 46, 0, 108, 3, 0, 4, 117, 37,
  112, 0, 0, 132, 81, 120, 0, 0, 141, 41, 27, 0, 90, 161, 52, 0, 0, 138, 0, 0, 0, 137, 39, 0,
  0, 0, 104, 146, 85, 53, 0, 0, 131, 98, 151, 38, 28, 47, 99, 0, 0, 0, 105, 0, 126, 0, 0, 0,
  0, 149, 0, 51, 0, 0, 0, 125, 45, 155, 88, 0, 40, 157, 0, 29, 93, 0, 115, 0, 0, 36, 0, 0]

private def tabulated (i : Fin 8) (v : V) : V := point (outputs[243*i.val+code v]!)
private def preimageV (i : Fin 8) (v : V) : V := point (inputs[243*i.val+code v]!)

private theorem split_points {p : V → Prop}
    (h : ∀ (a : Fin 27) (b : Fin 9), p (point (9*a.val+b.val))) : ∀ v, p v := by
  intro v
  let n := code v
  have hn : n < 243 := code_lt v
  let a : Fin 27 := ⟨n/9, by omega⟩
  let b : Fin 9 := ⟨n%9, by omega⟩
  have hab : 9*a.val+b.val = n := by change 9*(n/9)+n%9=n; omega
  simpa only [hab, n, point_code] using h a b

private theorem tabulated_correct (i : Fin 8) : ∀ v : V, valueV i v = tabulated i v := by
  apply split_points
  intro a
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem outputs_marked : ∀ (i : Fin 8) (v : V), v≠0 →
    (ref i).testBit (code (tabulated i v))=true := by
  intro i
  apply split_points
  intro a
  fin_cases i <;> fin_cases a <;> decide +kernel

private theorem inverse_correct : ∀ (i : Fin 8) (v : V), (ref i).testBit (code v)=true →
    preimageV i v≠0 ∧ tabulated i (preimageV i v)=v := by
  intro i
  apply split_points
  intro a
  fin_cases i <;> fin_cases a <;> decide +kernel


theorem refs_equal (i : Fin 8) : computed i = announced i := by
  ext v
  simp only [computed, announced, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [tabulated_correct]
    exact outputs_marked i u hu
  · intro hv
    obtain ⟨hu,he⟩ := inverse_correct i v hv
    exact ⟨preimageV i v,hu,(tabulated_correct i _).trans he⟩

theorem mem_prior (i : Fin 8) (v : V) :
    coordinateEquivalence v ∈ prior K243 i ↔ v ∈ markedSet (ref i) := by
  change _ ↔ (ref i).testBit (code v)=true
  have eq : (ref i).testBit (code v)=true ↔ v ∈ computed i := by
    rw [refs_equal]
    simp [announced]
  rw [eq]
  constructor
  · rintro ⟨x,hx,ex⟩
    obtain ⟨u,rfl⟩ := coordinateEquivalence.surjective x
    refine Finset.mem_image.mpr ⟨u,?_,?_⟩
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact fun h => hx (h ▸ coordinateEquivalence.map_zero)
    · apply coordinateEquivalence.injective
      simpa only [coord_apply,eval_valueV] using ex
  · intro hh
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hh
    refine ⟨coordinateEquivalence u,?_,?_⟩
    · intro hz
      exact (Finset.mem_filter.mp hu).2 (coordinateEquivalence.injective
        (hz.trans coordinateEquivalence.map_zero.symm))
    · simp only [coord_apply,eval_valueV]

#print axioms mem_prior
end DicksonSymmetry

/-! ## Transport to an arbitrary field of order 243 -/

open DicksonHigherOrders DicksonFinite155
namespace DicksonSymmetry

local instance transportFieldFact : Fact (Irreducible defining) := ⟨defining_irreducible⟩

private theorem mapD {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (x a : K)
    (n : ℕ) : e (dickson x a n) = dickson (e x) (e a) n := by
  induction n using Nat.twoStepInduction with
  | zero => exact map_ofNat e 2
  | one => rfl
  | more n ih ih' => simp only [dickson, map_sub, map_mul, ih, ih']

private theorem map_value {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (i : Fin 8)
    (x : K) : e (fieldValue i x) = fieldValue i (e x) := by
  fin_cases i <;> simp [fieldValue,formula,mapD]

theorem target_transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (i : Fin 8)
    (y : K) : e y ∈ prior L i ↔ y ∈ prior K i := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,rfl⟩ := e.surjective a
    refine ⟨b,fun he => ha (he ▸ e.map_zero),e.injective ?_⟩
    simpa only [map_value] using h
  · rintro ⟨b,hb,rfl⟩
    exact ⟨e b,fun h => hb (e.injective (h.trans e.map_zero.symm)),(map_value e i b).symm⟩

theorem source_transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (y : K) :
    e y ∈ dicksonSquareImage L ↔ y ∈ dicksonSquareImage K := by
  constructor
  · rintro ⟨a,ha,h⟩
    obtain ⟨b,rfl⟩ := e.surjective a
    refine ⟨b,fun he => ha (he ▸ e.map_zero),e.injective ?_⟩
    simpa only [mapD,map_pow,map_one] using h
  · rintro ⟨b,hb,rfl⟩
    refine ⟨e b,fun h => hb (e.injective (h.trans e.map_zero.symm)),?_⟩
    rw [mapD,map_pow,map_one]

private theorem source_coords (v : V) :
    coordinateEquivalence v ∈ dicksonSquareImage K243 ↔ v ∈ markedSet mask := by
  change coordinateEquivalence v ∈ polynomialImage ↔ marked v=true
  rw [polynomialImage_eq, ← mem_D]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain rfl := coordinateEquivalence.injective h
    exact hw
  · exact fun h => ⟨v,h,rfl⟩

/-- No additive group automorphism followed by a translation identifies the order-155
image with any of the seven Ding–Pott–Wang examples or the Coulter–Kosick class (vii). -/
theorem dickson_155_inequivalent (L : Type*) [Field L] (hc : Nat.card L=243) (i : Fin 8) :
    ¬ ∃ (A : L ≃+ L) (t : L), ∀ x : L,
      A x+t ∈ prior L i ↔ x ∈ dicksonSquareImage L := by
  classical
  let : Finite K243 := Nat.finite_of_card_ne_zero (field_card ▸ by decide)
  let : Finite L := Nat.finite_of_card_ne_zero (hc ▸ by decide)
  let : Fintype K243 := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  let e := FiniteField.ringEquivOfCardEq (K := K243) (K' := L)
    (by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, field_card, hc])
  let c := coordinateEquivalence.trans e.toAddEquiv
  have target (v : V) : c v ∈ prior L i ↔ v ∈ markedSet (ref i) :=
    (target_transfer e i _).trans (mem_prior i v)
  have source (v : V) : c v ∈ dicksonSquareImage L ↔ v ∈ markedSet mask :=
    (source_transfer e _).trans (source_coords v)
  rintro ⟨A,t,h⟩
  let a := (c.trans A).trans c.symm
  let l : GL5 := {a with map_smul' := ZMod.map_smul a.toAddMonoidHom}
  apply finite_affine_separation i
  refine ⟨l,c.symm t,?_⟩
  intro x
  rw [← target, ← source, c.map_add, c.apply_symm_apply]
  change c (c.symm (A (c x)))+t ∈ prior L i ↔ c x ∈ dicksonSquareImage L
  rw [c.apply_symm_apply]
  exact h _

#print axioms dickson_155_inequivalent
end DicksonSymmetry

/-! ## Bit counts for a complete period of the multiplicative group -/

namespace DicksonDual155

def bitTotal : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => (m.testBit 0).toNat + bitTotal n (m/2)

theorem bitTotal_sum (n m : ℕ) :
    bitTotal n m = ∑ j : Fin n, (m.testBit j.val).toNat := by
  induction n generalizing m with
  | zero => simp [bitTotal]
  | succ n ih =>
    rw [Fin.sum_univ_succ, bitTotal, ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hh := Nat.testBit_div_two_pow (n := 1) m i.val
    simpa only [pow_one, Fin.val_succ] using congrArg Bool.toNat hh

theorem bitTotal_low (n m : ℕ) : bitTotal n (m % 2^n) = bitTotal n m := by
  rw [bitTotal_sum, bitTotal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [Nat.testBit_mod_two_pow,i.isLt]

theorem bitTotal_add (k n m : ℕ) :
    bitTotal (k+n) m = bitTotal k m + bitTotal n (m/2^k) := by
  induction k generalizing m with
  | zero => simp [bitTotal]
  | succ k ih =>
    rw [Nat.succ_add, bitTotal, ih, bitTotal, Nat.div_div_eq_div_mul, pow_succ', add_assoc]

private def byteCounts : Array Nat := #[
  0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4,
  1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5,
  1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5,
  2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6,
  1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5,
  2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6,
  2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6,
  3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7,
  1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5,
  2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6,
  2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6,
  3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7,
  2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6,
  3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7,
  3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7,
  4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 7, 6, 7, 7, 8]

private theorem byte_ok : ∀ i : Fin 256, byteCounts[i.val]! = bitTotal 8 i.val := by
  decide +kernel

def chunkTotal : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, m => byteCounts[m%256]! + chunkTotal k (m/256)

theorem chunk_correct (k m : ℕ) : chunkTotal k m = bitTotal (8*k) m := by
  induction k generalizing m with
  | zero => simp [chunkTotal,bitTotal]
  | succ k ih =>
    rw [chunkTotal, ih, Nat.mul_succ, Nat.add_comm (8*k) 8, bitTotal_add]
    have h := byte_ok ⟨m%256,Nat.mod_lt _ (by decide)⟩
    change byteCounts[m%256]! = bitTotal 8 (m%2^8) at h
    rw [bitTotal_low] at h
    rw [h]
    rfl

def bitCard (m : ℕ) := chunkTotal 30 m + bitTotal 2 (m/2^240)

theorem bitCard_correct (m : ℕ) :
    ({i : Fin 242 | m.testBit i.val=true} : Set (Fin 242)).ncard = bitCard m := by
  have eq : ({i : Fin 242 | m.testBit i.val=true} : Set (Fin 242)) =
      ↑(Finset.univ.filter (fun i : Fin 242 => m.testBit i.val=true)) := by
    ext i
    simp
  rw [eq, Set.ncard_coe_finset, bitCard, chunk_correct]
  change _ = bitTotal 240 m + bitTotal 2 (m/2^240)
  rw [← bitTotal_add, bitTotal_sum]
  simp only [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  cases m.testBit i.val <;> decide

#print axioms bitCard_correct
end DicksonDual155

/-! ## Identifying the nine character duals from the absolute field trace -/

open DicksonFinite155 DicksonSymmetry
namespace DicksonDual155

local instance : Fact (Irreducible defining) := ⟨defining_irreducible⟩

def traceFive {K : Type*} [Field K] (x : K) := x+x^3+x^9+x^27+x^81
def characterDual {K : Type*} [Field K] (S : Set K) : Set K :=
  {b | {x : K | x∈S ∧ traceFive (b*x)=(-1)}.ncard <
    {x : K | x∈S ∧ traceFive (b*x)=1}.ncard}

def family (K : Type*) [Field K] : Fin 9 → Set K := Fin.cases (dicksonSquareImage K) (prior K)
def directMasks : Fin 9 → ℕ := Fin.cases mask ref

private theorem source_mem_D (v : V) :
    coordinateEquivalence v ∈ dicksonSquareImage K243 ↔ v ∈ markedSet mask := by
  change coordinateEquivalence v ∈ polynomialImage ↔ marked v=true
  rw [polynomialImage_eq, ← mem_D]
  constructor
  · rintro ⟨w,hw,h⟩
    obtain rfl := coordinateEquivalence.injective h
    exact hw
  · exact fun h => ⟨v,h,rfl⟩

theorem family_coord (i : Fin 9) (v : V) :
    coordinateEquivalence v ∈ family K243 i ↔ v ∈ markedSet (directMasks i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact source_mem_D v
  · exact mem_prior j v

def pos (s : Bool) {K : Type*} [Ring K] : K := if s then 1 else -1
def coordSign (s : Bool) : V := if s then point 1 else -point 1

private theorem sign_eval (s : Bool) : evaluate root (coordSign s) = pos s := by
  have h : evaluate root (point 1) = 1 := by
    change evaluate root (1,0,0,0,0)=1
    simp [evaluate]
  cases s <;> simp [coordSign, pos, h, evaluate_neg]

abbrev Ex := Fin 242
def expV (k : ℕ) : V := P (k : ZMod 242)
noncomputable def expK (k : Ex) : K243 := coordinateEquivalence (expV k.val)
theorem expK_pow (k : Ex) : expK k = root^k.val := evaluate_P root root_relation _
private theorem expK_inj : Function.Injective expK := by
  have hl : ∀ k : Ex, index (expV k.val)=k.val := by decide +kernel
  intro k l h
  have hv := coordinateEquivalence.injective h
  apply Fin.ext
  exact (hl k).symm.trans ((congrArg index hv).trans (hl l))

private theorem index_lt : ∀ v : V, index v < 242 := by decide +kernel
private theorem nonzero_covered (w : K243) (hw : w≠0) : ∃ k : Ex, expK k=w := by
  obtain ⟨v,rfl⟩ := coordinateEquivalence.surjective w
  have vn : v≠0 := fun h => hw (h ▸ coordinateEquivalence.map_zero)
  exact ⟨⟨index v,index_lt v⟩, congrArg coordinateEquivalence (P_index v vn)⟩

private def trVec (a : ℕ) : V := expV a+expV (a*3)+expV (a*9)+expV (a*27)+expV (a*81)
private theorem trVec_eval (a : ℕ) : evaluate root (trVec a) = traceFive (root^a) := by
  simp only [trVec, expV, traceFive, evaluate_add, evaluate_P root root_relation, pow_mul]

private def expCodes : Array ℕ := #[
  1933888383792289869566839234361655851983407387315283041642572389546043947,
  2355796086371179106111063334323891354436645195834158610828808268390159701,
  7063344265867184407962027308157807411317644616608442843934647581396321034,
  2628207797070316167691381116362344510894295078449339245597064692830067679,
  1971094618078159493035846174582927351087165906717687192809063433444962943,
  11810386424261225676762858988861673146273428325751386115798186719405706,
  4432331867756309110175939510986473650837298579601100895623359748416890181,
  6584533154900568517107350429911209304814851098710379548676706374847331540,
  4663316091828969653047946427932523175939420238059892135144805420919990688]
private def dualCodes : Array ℕ := #[
  11618705103787585465704872037472681532490826393104844675156765151422087738,
  5193848684359254776806519010747242391592472812791264951029977023842074562,
  13698884976084550039026302001657747510857073946484882087270836307273902748,
  9455266104316053861718656435059954573931248420580587911683953158794917946,
  14094925723782435195401275954721394192080090070170653778855956994765069938,
  5625214006334546193041903553367891063883886213219985913531666899544126916,
  1594900531395956723744760188132129270400518307402867474330457188398788306,
  9858210264447163237829020006884945605321732967597704214929347927615263388,
  1836037023860665351536407130030982831079884673030116403486241180805259716]
private def positiveTrace : ℕ := 47744854562142662508931057640445783808015297393565927826260304694955053937492912324843585865620398635818931161218409233547786361974384805841965360
private def negativeTrace : ℕ := 1812391502627687364561974473255684365205757581711222632502697853117536598900841402972614011744986630428950248287522153089492367676191217912669185


def dualMask (i : Fin 9) : ℕ := dualCodes[i.val]!
private def expMask (i : Fin 9) : ℕ := expCodes[i.val]!
private def signMask (s : Bool) : ℕ := if s then positiveTrace else negativeTrace
private def sliceMask (i : Fin 9) (b : Ex) (s : Bool) : ℕ := expMask i &&& (signMask s >>> b.val)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem tr_bits : ∀ (s : Bool) (k : Fin 484),
    (signMask s).testBit k.val=true ↔ trVec k.val=coordSign s := by
  have step (s : Bool) (a : Fin 22) : ∀ b : Fin 22,
      (signMask s).testBit (22*a.val+b.val)=true ↔ trVec (22*a.val+b.val)=coordSign s := by
    cases s <;> fin_cases a <;> decide +kernel
  intro s k
  let a : Fin 22 := ⟨k.val/22,by omega⟩
  let b : Fin 22 := ⟨k.val%22,by omega⟩
  have he : 22*a.val+b.val=k.val := by change 22*(k.val/22)+k.val%22=k.val; omega
  simpa only [he] using step s a b

private theorem exp_bits : ∀ (i : Fin 9) (k : Ex),
    (expMask i).testBit k.val=true ↔ expV k.val∈markedSet (directMasks i) := by
  change ∀ (i : Fin 9) (k : Ex), (expMask i).testBit k.val=true ↔
    (directMasks i).testBit (code (expV k.val))=true
  intro i
  fin_cases i <;> decide +kernel

private theorem direct_zero : ∀ i : Fin 9, (directMasks i).testBit (code 0)=false := by decide +kernel
private theorem dual_zero : ∀ i : Fin 9, (dualMask i).testBit (code 0)=false := by decide +kernel

private theorem sign_bits (s : Bool) (i k : Ex) :
    (signMask s).testBit (i.val+k.val)=true ↔ traceFive (expK i*expK k)=pos s := by
  have h := tr_bits s ⟨i.val+k.val,by omega⟩
  rw [h, expK_pow, expK_pow, ← pow_add, ← trVec_eval, ← sign_eval]
  exact evaluate_injective root root_relation |>.eq_iff.symm

private theorem slice_bits (i : Fin 9) (b k : Ex) (s : Bool) :
    (sliceMask i b s).testBit k.val=true ↔
      expK k∈family K243 i ∧ traceFive (expK b*expK k)=pos s := by
  rw [sliceMask, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    sign_bits, exp_bits, ←family_coord]
  rfl

private theorem slice_count (i : Fin 9) (b : Ex) (s : Bool) :
    {w : K243 | w∈family K243 i ∧ traceFive (expK b*w)=pos s}.ncard = bitCard (sliceMask i b s) := by
  have h : {w : K243 | w∈family K243 i ∧ traceFive (expK b*w)=pos s} =
      expK '' {k : Ex | (sliceMask i b s).testBit k.val=true} := by
    ext w
    constructor
    · intro hw
      obtain ⟨hs,ht⟩ := hw
      have hn : w≠0 := by
        rintro rfl
        rw [←coordinateEquivalence.map_zero, family_coord] at hs
        change (directMasks i).testBit (code 0)=true at hs
        rw [direct_zero] at hs
        contradiction
      obtain ⟨k,rfl⟩ := nonzero_covered w hn
      exact ⟨k,(slice_bits i b k s).mpr ⟨hs,ht⟩,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact (slice_bits i b k s).mp hk
  rw [h, Set.ncard_image_of_injective _ expK_inj, bitCard_correct]

private theorem small_exponents {p : Ex → Prop}
    (h : ∀ (a : Fin 22) (b : Fin 11), p ⟨11*a.val+b.val,by omega⟩) : ∀ i, p i := by
  intro i
  let a : Fin 22 := ⟨i.val/11,by omega⟩
  let b : Fin 11 := ⟨i.val%11,by omega⟩
  have eq : (⟨11*a.val+b.val,by omega⟩ : Ex)=i := by
    apply Fin.ext
    change 11*(i.val/11)+i.val%11=i.val
    omega
  exact eq ▸ h a b

private theorem verified_dual_counts (i : Fin 9) : ∀ k : Ex,
    bitCard (sliceMask i k false) < bitCard (sliceMask i k true) ↔
    (dualMask i).testBit (code (expV k.val))=true := by
  apply small_exponents
  intro a
  fin_cases i <;> fin_cases a <;> decide +kernel

theorem zero_outside_dual {K : Type*} [Field K] (S : Set K) : 0 ∉ characterDual S := by
  simp [characterDual, traceFive]

theorem dual_coord (i : Fin 9) (v : V) :
    coordinateEquivalence v ∈ characterDual (family K243 i) ↔ v∈markedSet (dualMask i) := by
  by_cases hn : v=0
  · subst v
    simp only [map_zero, zero_outside_dual, false_iff]
    change ¬(dualMask i).testBit (code 0)=true
    rw [dual_zero]
    decide
  let k : Ex := ⟨index v,index_lt v⟩
  obtain ⟨w, hw⟩ : ∃ w : Ex, expV w.val=v := ⟨k,P_index v hn⟩
  subst v
  change {x : K243 | x∈family K243 i ∧ traceFive (expK w*x)=pos false}.ncard <
      {x : K243 | x∈family K243 i ∧ traceFive (expK w*x)=pos true}.ncard ↔ _
  rw [slice_count,slice_count]
  exact verified_dual_counts i w

#print axioms dual_coord
end DicksonDual155

/-! ## Separating the eighteen patterns by a signed Frobenius statistic -/

open DicksonFinite155 DicksonSymmetry
namespace DicksonDual155

def maskFor (dual : Bool) (i : Fin 9) : ℕ := if dual then dualMask i else directMasks i

private theorem align (A B : Set V) (g f l : GL5)
    (ga : g ∈ stabilizer A) (fb : f ∈ stabilizer B)
    (hg : orderOf g=5) (hf : orderOf f=5) (hl : ∀ x, l x ∈ B ↔ x ∈ A) :
    ∃ (a : GL5) (j : Fin 5), (∀ x, a x ∈ B ↔ x ∈ A) ∧ a*g*a⁻¹=f^j.val := by
  let : Finite GL5 := Finite.of_injective (fun u : GL5 => (u : V → V))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  let z : GL5 := MulAut.conj l g
  have hz : z ∈ stabilizer B := by
    intro x
    obtain ⟨v,rfl⟩ := l.surjective x
    change (l*g*l⁻¹) (l v) ∈ B ↔ l v ∈ B
    simp only [mul_apply_eq_comp, LinearEquiv.coe_inv, l.symm_apply_apply, hl]
    exact ga v
  let h : stabilizer B := ⟨z,hz⟩
  let k : stabilizer B := ⟨f,fb⟩
  have hho : orderOf h=5 := (Subgroup.orderOf_mk _ _).trans (((MulAut.conj l).orderOf_eq g).trans hg)
  have hko : orderOf k=5 := (Subgroup.orderOf_mk _ _).trans hf
  have small : ¬25 ∣ Nat.card (stabilizer B) :=
    fun hd => gl5_no25 (dvd_trans hd (Subgroup.card_subgroup_dvd_card _))
  obtain ⟨a,j,hj⟩ := conjugate_to_fifth_power h k hho hko small
  have eq := congrArg (fun w : stabilizer B => (w : GL5)) hj
  change (a:GL5)*(l*g*l⁻¹)*(a:GL5)⁻¹=f^j.val at eq
  refine ⟨(a:GL5)*l,j,fun x => (a.2 (l x)).trans (hl x),?_⟩
  simpa only [mul_inv_rev, mul_assoc] using eq

def signedSet (D : Set V) (g : GL5) : Set V :=
  {x | x∈D ∧ x-g x∈D ∧ x+g x+g (g x)∈D}

private theorem signed_card (A B : Set V) (g l : GL5) (h : ∀ x, l x∈B ↔ x∈A) :
    (signedSet A g).ncard = (signedSet B (l*g*l⁻¹)).ncard := by
  have him : signedSet B (l*g*l⁻¹) = l '' signedSet A g := by
    ext y
    obtain ⟨x,rfl⟩ := l.surjective y
    rw [Set.mem_image_iff_of_inverse (f := (l : V → V)) (g := (l.symm : V → V))
      l.symm_apply_apply l.apply_symm_apply, l.symm_apply_apply]
    change (_ ∈ B ∧ _ ∈ B ∧ _ ∈ B) ↔ (_ ∈ A ∧ _ ∈ A ∧ _ ∈ A)
    simp only [mul_apply_eq_comp, LinearEquiv.coe_inv, l.symm_apply_apply, ← map_add, ← map_sub, h]
  rw [him, Set.ncard_image_of_injective _ l.injective]

private def signedCount (m j : ℕ) : ℕ := (Finset.univ.filter (fun x : V =>
  let y := cube^[j] x
  let z := cube^[j] y
  m.testBit (code x) && m.testBit (code (x-y)) && m.testBit (code (x+y+z)))).card

private theorem count_eq (m j : ℕ) :
    (signedSet (markedSet m) (frob^j)).ncard = signedCount m j := by
  unfold signedCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [signedSet, markedSet, pow_apply, and_assoc]

private def diagnosticPower (d : Bool) : ℕ := if d then 4 else 1
private def diagnosticCount (d : Bool) : ℕ := if d then 15 else 30

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem stable (d : Bool) (i : Fin 9) : frob ∈ stabilizer (markedSet (maskFor d i)) := by
  change ∀ x : V, (maskFor d i).testBit (code (cube x))=true ↔ (maskFor d i).testBit (code x)=true
  cases d <;> fin_cases i <;> decide +kernel

private theorem skew (d : Bool) (i : Fin 9) : ∀ x : V, x∈markedSet (maskFor d i) →
    -x ∉ markedSet (maskFor d i) := by
  change ∀ x : V, (maskFor d i).testBit (code x)=true → ¬(maskFor d i).testBit (code (-x))=true
  cases d <;> fin_cases i <;> decide +kernel

private def centerWitness (m : ℕ) (u : V) := point (((List.range 243).find? (fun i =>
  let v := point i
  m.testBit (code v) && m.testBit (code (u+u-v)))).getD 0)

private theorem uniqueCenter (d : Bool) (u : V)
    (h : ∀ v ∈ markedSet (maskFor d 0), u+u-v ∉ markedSet (maskFor d 0)) : u=0 := by
  by_contra hn
  have test : ∀ v : V, v≠0 →
      (maskFor d 0).testBit (code (centerWitness (maskFor d 0) v))=true ∧
      (maskFor d 0).testBit (code (v+v-centerWitness (maskFor d 0) v))=true := by
    cases d <;> decide +kernel
  obtain ⟨ha,hb⟩ := test u hn
  exact h _ ha hb

private theorem power_order (d : Bool) : orderOf (frob^(diagnosticPower d))=5 := by
  cases d
  · simpa [diagnosticPower] using frob_order
  · change orderOf (frob^4)=5
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    apply orderOf_eq_prime
    · rw [←pow_mul, Nat.mul_comm, pow_mul, frob_five, one_pow]
    · intro h
      have eq := congrArg (fun g : GL5 => g (point 3)) h
      have ne : cube (cube (cube (cube (point 3)))) ≠ point 3 := by decide +kernel
      exact ne eq

private theorem source_test (d : Bool) :
    signedCount (maskFor d 0) (diagnosticPower d) = diagnosticCount d := by
  cases d <;> decide +kernel

private theorem target_test (d t : Bool) (i : Fin 9) (j : Fin 5) :
    i≠0 ∨ d≠t → signedCount (maskFor t i) j.val ≠ diagnosticCount d := by
  cases d <;> cases t <;> fin_cases i <;> fin_cases j <;> decide +kernel

theorem finite_dual_separation (d t : Bool) (i : Fin 9) (ne : i≠0 ∨ d≠t) :
    ¬ ∃ (l : GL5) (c : V), ∀ x, l x+c∈markedSet (maskFor t i) ↔ x∈markedSet (maskFor d 0) := by
  rintro ⟨l,c,hl⟩
  let u := l.symm (-c)
  have hu : l u = -c := l.apply_symm_apply _
  have hu0 : u=0 := by
    apply uniqueCenter d
    intro v hv hn
    have h := (hl _).mpr hn
    rw [map_sub, map_add, hu] at h
    apply skew t i _ ((hl v).mpr hv)
    convert h using 1
    abel
  have hc : c=0 := by simpa [hu0] using hu.symm
  obtain ⟨a,j,ha,eq⟩ := align _ _ (frob^(diagnosticPower d)) frob l
    ((stabilizer _).pow_mem (stable d 0) _) (stable t i) (power_order d) frob_order
    (by simpa [hc] using hl)
  have he := signed_card _ _ (frob^(diagnosticPower d)) a ha
  rw [eq,count_eq,count_eq,source_test] at he
  exact target_test d t i j ne he.symm

#print axioms finite_dual_separation
end DicksonDual155

/-! ## Affine inequivalence and the difference-set parameters in any field of order 243 -/

open DicksonFinite155 DicksonSymmetry
namespace DicksonDual155

local instance transportIrreducible : Fact (Irreducible defining) := ⟨defining_irreducible⟩

/-- The family with index zero is the order-155 square image. The remaining
indices give the seven Ding–Pott–Wang patterns and the Coulter–Kosick class (vii).
Setting the last argument to true takes the positive character dual. -/
def pattern (L : Type*) [Field L] (i : Fin 9) (dual : Bool) : Set L :=
  if dual then characterDual (family L i) else family L i

private theorem raw_transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (i : Fin 9) (x : K) :
    e x∈family L i ↔ x∈family K i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact source_transfer e x
  · exact target_transfer e j x

theorem dual_transfer {K L : Type*} [Field K] [Field L] (e : K ≃+* L) (A : Set K) (B : Set L)
    (h : ∀ v, e v∈B ↔ v∈A) (x : K) : e x∈characterDual B ↔ x∈characterDual A := by
  have count (s : K) : {y : L | y∈B ∧ traceFive (e x*y)=e s}.ncard =
      {z : K | z∈A ∧ traceFive (x*z)=s}.ncard := by
    have eq : {y : L | y∈B ∧ traceFive (e x*y)=e s} = e '' {z : K | z∈A ∧ traceFive (x*z)=s} := by
      ext y
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [Set.mem_image_iff_of_inverse (f := (e : K → L)) (g := (e.symm : L → K))
        e.symm_apply_apply e.apply_symm_apply, e.symm_apply_apply]
      simp only [Set.mem_ofPred_eq, h, ←map_mul, traceFive, ←map_pow, ←map_add, e.injective.eq_iff]
    rw [eq,Set.ncard_image_of_injective _ e.injective]
  have lo := count (-1)
  have hi := count 1
  rw [map_neg, map_one] at lo
  rw [map_one] at hi
  simp only [characterDual,Set.mem_ofPred_eq,lo,hi]

private noncomputable def fieldEquiv (L : Type*) [Field L] (hc : Nat.card L=243) : K243 ≃+* L := by
  let : Finite K243 := Nat.finite_of_card_ne_zero (field_card ▸ by decide)
  let : Finite L := Nat.finite_of_card_ne_zero (hc ▸ by decide)
  let : Fintype K243 := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  exact FiniteField.ringEquivOfCardEq (K := K243) (K' := L)
    (by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, field_card, hc])

private noncomputable def model (L : Type*) [Field L] (hc : Nat.card L=243) : V ≃+ L :=
  coordinateEquivalence.trans (fieldEquiv L hc).toAddEquiv

private theorem model_membership (L : Type*) [Field L] (hc : Nat.card L=243) (i : Fin 9) (d : Bool)
    (v : V) : model L hc v∈pattern L i d ↔ v∈markedSet (maskFor d i) := by
  let e := fieldEquiv L hc
  cases d
  · exact (raw_transfer e i _).trans (family_coord i v)
  · exact (dual_transfer e _ _ (raw_transfer e i) _).trans (dual_coord i v)

/-- In every field of size 243 the order-155 pattern and its Fourier dual are
affinely inequivalent to one another and to all eight earlier patterns and their duals. -/
theorem dickson_155_fourier_inequivalent (L : Type*) [Field L] (hc : Nat.card L=243)
    (d t : Bool) (i : Fin 9) (ne : i≠0 ∨ d≠t) :
    ¬ ∃ (A : L ≃+ L) (u : L), ∀ x, A x+u∈pattern L i t ↔ x∈pattern L 0 d := by
  let c := model L hc
  rintro ⟨A,u,h⟩
  let a := (c.trans A).trans c.symm
  let l : GL5 := {a with map_smul' := ZMod.map_smul a.toAddMonoidHom}
  apply finite_dual_separation d t i ne
  refine ⟨l,c.symm u,?_⟩
  intro x
  have target (w : V) : c w∈pattern L i t ↔ w∈markedSet (maskFor t i) := model_membership L hc i t w
  have source (w : V) : c w∈pattern L 0 d ↔ w∈markedSet (maskFor d 0) := model_membership L hc 0 d w
  rw [←target,←source,c.map_add,c.apply_symm_apply]
  change c (c.symm (A (c x)))+u∈pattern L i t ↔ c x∈pattern L 0 d
  rw [c.apply_symm_apply]
  exact h _

#print axioms dickson_155_fourier_inequivalent

private def dualPoints : Finset V := Finset.univ.filter (fun v : V => (dualMask 0).testBit (code v))

private theorem mem_dualPoints (v : V) : v∈dualPoints ↔ v∈markedSet (dualMask 0) := by
  simp [dualPoints,markedSet]

private theorem dualPoints_card : dualPoints.card=121 := by decide +kernel

private theorem dualPoints_skew : ∀ v : V, v≠0 →
    ((dualMask 0).testBit (code v)=true ↔ ¬(dualMask 0).testBit (code (-v))=true) := by
  decide +kernel

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem dualPoints_shifts (t : V) (ht : t≠0) :
    (dualPoints.filter (fun v => (dualMask 0).testBit (code (v+t)))).card=60 := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin 243, point i = t := ⟨⟨code t, code_lt t⟩, point_code t⟩
  fin_cases i <;> first | exact (ht rfl).elim | decide +kernel

/-- The actual positive Fourier dual of the order-155 square image is itself a skew
(243,121,60) difference set in every field of order 243. -/
theorem dickson_155_dual_in_every_field (L : Type*) [Field L] (hc : Nat.card L=243) :
    let S := characterDual (dicksonSquareImage L)
    S.ncard=121 ∧ 0∉S ∧ (∀ x : L, x≠0 → (x∈S ↔ -x∉S)) ∧
      ∀ u : L, u≠0 → {x : L | x∈S ∧ x+u∈S}.ncard=60 := by
  let c := model L hc
  let S := characterDual (dicksonSquareImage L)
  have mem (v : V) : c v∈S ↔ v∈markedSet (dualMask 0) := model_membership L hc 0 true v
  have img (D : Set V) (v : V) : c v ∈ c '' D ↔ v∈D :=
    (Set.mem_image_iff_of_inverse (f := (c : V → L)) (g := (c.symm : L → V))
      c.symm_apply_apply c.apply_symm_apply).trans (by rw [c.symm_apply_apply])
  refine ⟨?_,zero_outside_dual _,?_,?_⟩
  · have eq : S=c '' (dualPoints : Set V) := by
      ext x
      obtain ⟨v,rfl⟩ := c.surjective x
      rw [img,mem]
      exact (mem_dualPoints v).symm
    change S.ncard=121
    rw [eq,Set.ncard_image_of_injective _ c.injective,Set.ncard_coe_finset,dualPoints_card]
  · intro x hx
    obtain ⟨v,rfl⟩ := c.surjective x
    change c v∈S ↔ -(c v)∉S
    rw [←c.map_neg,mem,mem]
    exact dualPoints_skew v (fun hv => hx (hv ▸ c.map_zero))
  · intro u hu
    obtain ⟨t,rfl⟩ := c.surjective u
    have eq : {x : L | x∈S ∧ x+c t∈S} =
        c '' (↑(dualPoints.filter (fun v => (dualMask 0).testBit (code (v+t)))) : Set V) := by
      ext x
      obtain ⟨v,rfl⟩ := c.surjective x
      rw [img]
      simp only [Set.mem_ofPred_eq,←map_add,mem,Finset.mem_coe,Finset.mem_filter,mem_dualPoints]
      rfl
    change {x : L | x∈S ∧ x+c t∈S}.ncard=60
    rw [eq,Set.ncard_image_of_injective _ c.injective,Set.ncard_coe_finset]
    exact dualPoints_shifts t (fun ht => hu (ht ▸ c.map_zero))

#print axioms dickson_155_dual_in_every_field
end DicksonDual155
