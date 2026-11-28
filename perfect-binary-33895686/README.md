STATUS: PROVED

# No binary sequence of period 33,895,686 has all off-peak autocorrelations equal to +2

Jungnickel and Pott listed this period in their Table 3. Niu, Cao and Feng left its existence undecided in Table 1 of arXiv:1804.03808, after excluding the preceding three entries. Every periodic word of this length over {−1,+1} has at least one nonzero shift whose periodic autocorrelation differs from +2. Equivalently, the cyclic difference set with parameters (33,895,686, 16,942,801, 8,468,880) does not exist. [Jungnickel and Pott, §2](https://doi.org/10.1016/S0166-218X(99)00085-2) · [Niu, Cao and Feng, §3 and Table 1](https://arxiv.org/pdf/1804.03808#page=10) · [Journal article](https://doi.org/10.1016/j.disc.2019.111723)

The proof applies the classical self-conjugacy restriction on intersection numbers and the least possible square sum of integers with a given total. For this period the required square sum is 4,455,361 and the minimum is 4,456,535, a deficit of 1,174. The congruence also follows from the extended Mann test as presented by Arasu, Burkett and Linger in Theorem 2.3. The direct proof below allows the whole argument to be checked in Lean. [Arasu, Burkett and Linger](https://doi.org/10.1016/j.disc.2005.06.031)

**Lean checked.** Run `python check.py` in this directory to reproduce the arithmetic, and `lake build` at the repository root to check the proof for every binary sign word of the given length. Both main theorems report only `propext`, `Classical.choice` and `Quot.sound`. [Exact verifier](check.py) · [Lean proof](Proof.lean)

## From a word to a cyclic difference set

Let v=33,895,686. Write D for the positions of the minus signs and k for their number. At shift t the correlation is v−4(k−|D∩(D+t)|). Summing the correlations over all shifts gives the square of the sum of the signs. If every off-peak correlation equals +2, then (v−2k)²=3v−2=10,084². Negating all signs preserves the correlations, so choose the orientation with k≤v/2. This gives k=16,942,801 and |D∩(D+t)|=λ=8,468,880 for every nonzero t.

## Counts in residue classes

Set e=12,786 and p=71. Write aⱼ for the number of elements of D congruent to j modulo e. Their sum is k. Counting ordered pairs according to their displacement modulo e gives

$$
\sum_{j\bmod e}a_j a_{j+h}=2651\lambda+(k-\lambda)\mathbf{1}_{h=0}.
$$

Indeed, v/e=2,651 displacements lie over each residue. Both λ and k−λ are multiples of p, so all these sums vanish modulo p. In the cyclic group algebra over the field with p elements this means that the polynomial with coefficients aⱼ, called A, satisfies A(X)A(X⁻¹)=0 modulo Xᵉ−1. At any e-th root of unity ω in the algebraic closure, the exact congruence 71³⁵⁵≡−1 modulo e gives

$$
A(\omega^{-1})=A(\omega)^{71^{355}}.
$$

Consequently A(ω)=0. There are e distinct roots since p does not divide e. Choosing the representative of A of degree less than e shows that every count aⱼ is divisible by 71. The Lean proof obtains the same conclusion by applying Frobenius twice in the cyclic group algebra.

## The integer obstruction

Write yⱼ=aⱼ/71. Their sum is 238,631. The zero-displacement identity requires their square sum to be 4,455,361. With this total, the smallest square sum of 12,786 integers occurs with 8,483 entries equal to 19 and the rest equal to 18. Transferring one unit between entries differing by at least two strictly decreases their square sum. The minimum is 4,456,535. This contradiction proves the assertion.
