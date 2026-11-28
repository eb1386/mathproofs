STATUS: PROVED

# An order-155 polynomial gives a different skew Hadamard pattern

Mark 121 of the 243 points in a five-dimensional space over the three-element field. After **any** nonzero translation, exactly 60 marked points overlap their original positions. A polynomial of order 155 gives a pattern with this property that differs from all seven patterns compared by Cunsheng Ding, Alexander Pott and Qi Wang, even after arbitrary invertible additive relabeling and translation. Their concluding remark (1) reported numerical evidence suggesting that higher Dickson orders would yield no new examples. This is a counterexample to that informal expectation. Their separate Conjecture 1 concerns the particular families already in their table. [Original paper, concluding remark (1)](https://arxiv.org/pdf/1305.1831#page=12) · [Published version on the author's site](https://cse.hkust.edu.hk/faculty/cding/Seventy/jcd151.pdf)

**A way to see the difference.** An affine plane in this space contains nine points. The new pattern contains 15 entirely marked planes. Exactly **55** marked points belong to at least two of these planes. The corresponding counts for the seven earlier patterns, in the paper's order, are **0, 35, 80, 70, 60, 36 and 90**. Any allowed change of labels takes planes to planes and preserves the count. [Exact plane enumeration](check.py)

## Exact statement

Let $K$ be any field of size 243 and let $D_n(x,u)$ be the first-kind Dickson polynomial. Its initial values are $D_0=2$ and $D_1=x$, and its recurrence is $D_{n+2}=xD_{n+1}-uD_n$. Set

```math
S=\{D_{155}(x^2,1): x\in K,\ x\ne0\}.
```

Then $|S|=121$, zero lies outside $S$, and each nonzero pair $\{x,-x\}$ contains exactly one point of $S$. For every nonzero $t$, there are exactly 60 elements $x\in S$ such that $x+t\in S$. These are the skew $(243,121,60)$ difference-set conditions. Two sets are equivalent here if an additive automorphism followed by translation carries one to the other.

The comparison also includes the further degree-five construction in Coulter and Kosick's class (vii). For each of these eight earlier patterns, include its positive Fourier dual: the nonzero $b\in K$ for which more marked points $x$ satisfy $\mathrm{Tr}(bx)=1$ than satisfy $\mathrm{Tr}(bx)=-1$. Reversing this sign convention negates the dual, an allowed relabeling. Both $S$ and its dual are skew $(243,121,60)$ difference sets. They are inequivalent to each other and to all sixteen earlier patterns and duals. The claim of novelty is relative to these specified comparisons. [Coulter and Kosick](https://doi.org/10.1090/conm/518/10201) · [Weng and Hu on duality](https://doi.org/10.1007/s10623-008-9216-4)

## Proof

Work in the quotient of the ternary polynomial ring by $X^5-X+1$. The certificate verifies irreducibility and tabulates every nonzero field element as a power of the root. It proves the Dickson doubling identities from the defining recurrence, computes the image of every nonzero square, and checks skewness and all 242 nonzero differences. For the duals it evaluates the absolute trace $x+x^3+x^9+x^{27}+x^{81}$. In the multiplicative power table, multiplying by a fixed character index shifts this trace sequence. Counting its positive and negative entries on each indicated pattern gives the actual Fourier duals. A field isomorphism transports these statements to every field with 243 elements. [Lean proof](Proof.lean)

To compare affine equivalences, first pin the origin. Skewness makes it a center for each target. For both source patterns the certificate exhibits, for every proposed nonzero center $c$, two marked points summing to $2c$. Thus any affine equivalence between these patterns fixes zero. An additive automorphism is linear over the three-element field.

The cubing map $F(x)=x^3$ stabilizes every pattern. The general linear group has order $(243-1)(243-3)(243-9)(243-27)(243-81)$, divisible by 5 exactly once. Hence $F$ generates a Sylow 5-subgroup in each pattern's stabilizer. If two patterns were linearly equivalent, Sylow conjugacy in the target stabilizer would let us choose an equivalence carrying any fixed source generator to one of $F,F^2,F^3,F^4$ in the target.

For a generator $g$, count the marked points $x$ for which $x-g(x)$ and $x+g(x)+g^2(x)$ are also marked. A change of labels conjugating the generator preserves that count. For the four powers of $F$ the order-155 pattern gives $30,20,35,5$ and its dual gives $20,50,5,15$. None of the sixteen earlier patterns attains 30 or 15. The order-155 pattern alone attains 30 and its dual alone attains 15, proving the claimed separations. [Independent exact calculations](check.py) · [Formal proof](Proof.lean)

## Reproduce

From the repository root, run

```sh
python dickson-order-155/check.py
lake build
```

The Python checker uses only the standard library. It constructs the field operations, computes the polynomial images and their duals, and enumerates all 32,670 affine planes using their unique reduced row-echelon directions and translates. Its first four lines report

```text
243 points in the field, 121 marked
60 overlaps after each of the 242 nonzero shifts
15 fully marked planes; 55 points lie on at least two
points on at least two fully marked planes in the seven earlier patterns: 0, 35, 80, 70, 60, 36, 90
```

**lean checked.** The difference-set statements for the order-155 image and its actual Fourier dual, and the full affine inequivalence statements above, are formal theorems. The two dual-level declarations are `DicksonDual155.dickson_155_fourier_inequivalent` and `DicksonDual155.dickson_155_dual_in_every_field`. The plane counts are independent exact Python certificates. [Formal declarations](Proof.lean)
