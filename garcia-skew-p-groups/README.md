STATUS: PROVED

# Groups admitting skew Hadamard difference sets have prime-power order

Vitor Araujo Garcia's Conjecture 2.9 asks whether every finite group admitting a skew Hadamard difference set is a $`p`$-group. **Yes.** If its order is $`v>1`$, then $`v=p^{2a+1}`$ for a prime $`p\equiv 3\pmod 4`$ and an integer $`a\ge 0`$. In particular, the centerless group $`C_{49}\rtimes C_3`$ of order 147 singled out after the conjecture has no such difference set. [Garcia, *Australasian Journal of Combinatorics* 95 (2026), 248–256, Corollary 2.8 and Conjecture 2.9](https://arxiv.org/pdf/2606.13536#page=8)

Garcia proved the nilpotent case and obtained a cyclotomic restriction from the abelianization. His group-ring identity also acts on a space attached to **each cyclic subgroup of the original group**. Its odd dimension yields the missing restriction. The proof below also gives a second argument using rational inner products. [Garcia, Theorem 2.2 and Corollaries 2.3–2.8](https://arxiv.org/pdf/2606.13536#page=6)

A seven-player example makes the conditions visible. Seat the players in a circle and give each player wins against the players one, two and four places clockwise. Exactly one of every pair beats the other, and any two players beat exactly one common opponent. Here is the verifier's output after checking all 21 pairs. [check.py](check.py)

```text
on 7 seats, beat the players 1, 2 and 4 places clockwise; every pair has 1 common win.
```

## The signed group-ring identity

Let $`G`$ be a group of order $`v>1`$. A skew Hadamard difference set is a subset $`D`$ such that $`D,D^{-1},\{1\}`$ partition $`G`$, and every nonidentity $`g`$ occurs equally often, say $`\lambda`$ times, as $`xy^{-1}`$ with $`x,y\in D`$. Writing $`k=|D|`$, skewness gives $`k=(v-1)/2`$. Counting ordered pairs with $`x\ne y`$ gives $`k(k-1)=\lambda(v-1)`$. Thus $`v=4\lambda+3`$ and $`k=2\lambda+1`$.

In the integral group ring let $`J=\sum_{g\in G}g`$, $`B=\sum_{x\in D}x`$, and $`B^*=\sum_{x\in D}x^{-1}`$. The partition gives $`B+B^*=J-1`$. Since $`J`$ is central, $`B`$ and $`B^*`$ commute. The difference counts give $`BB^*=(\lambda+1)1+\lambda J`$. With $`T=B-B^*`$ and $`J^2=vJ`$, this proves Garcia's identity. [Garcia, proof of Theorem 2.2](https://arxiv.org/pdf/2606.13536#page=6)

```math
T^2=(J-1)^2-4BB^*=J-v\,1 .
```

## Proof using a cyclic subgroup

Take $`h\in G`$ of order $`d>1`$ and a primitive complex $`d`$th root $`\zeta`$. On $`\mathbb Q(\zeta)[G]`$, let $`W`$ be the $`\zeta`$-eigenspace for **right** multiplication by $`h`$. Each right-multiplication cycle $`g,gh,\ldots,gh^{d-1}`$ supplies one eigenvector $`\sum_{j=0}^{d-1}\zeta^{-j}gh^j`$. Its first coefficient determines all the others on that cycle. The cycles partition $`G`$, so $`W`$ has dimension $`r=v/d`$, an odd integer.

**Left** multiplication by $`T`$ preserves $`W`$ by associativity. The coefficients of each displayed vector sum to zero, and $`Jg=J`$ for every $`g`$, so left multiplication by $`J`$ kills $`W`$. The matrix $`M`$ of left multiplication by $`T`$ on $`W`$ therefore satisfies

```math
M^2=-vI_r,\qquad \det(M)^2=(-v)^r.
```

The element $`\det(M)/(-v)^{(r-1)/2}`$ is a square root of $`-v`$ in $`\mathbb Q(\zeta)`$. This works for every $`h`$ regardless of whether its subgroup is normal.

For every prime $`p\mid v`$, Cauchy's theorem supplies an element of order $`p`$. Hence $`\mathbb Q(\zeta_p)`$ contains $`\sqrt{-v}`$. For distinct primes $`p,\ell`$ the fields $`\mathbb Q(\zeta_p)`$ and $`\mathbb Q(\zeta_\ell)`$ have intersection $`\mathbb Q`$. Indeed their compositum is $`\mathbb Q(\zeta_{p\ell})`$, whose degree $`(p-1)(\ell-1)`$ equals the product of their degrees. Any common subfield of degree greater than one would decrease the maximum possible degree of the compositum by the tower law. The two possible square roots differ by a sign, and a negative rational number has no rational square root. Thus $`v`$ has a single prime divisor. Since $`v\equiv3\pmod 4`$, its prime and its exponent have the claimed congruences.

## A second proof using rational inner products

Let $`S`$ represent left multiplication by $`T`$ in the group basis over $`\mathbb Q`$. Inversion takes $`T`$ to $`-T`$, so $`S`$ is skew-symmetric. The partition gives $`S\mathbf1=0`$, and the signed identity gives $`S^2=\mathbf1\mathbf1^T-vI`$.

Consider any group of permutations of the coordinates that commutes with $`S`$. Write $`s_1,\ldots,s_r`$ for its orbit sizes. The invariant vectors are constant on those orbits. Their indicator basis is orthogonal with Gram determinant $`\prod_i s_i`$. Split off the constant vector, whose squared length is $`v`$. On its orthogonal complement, $`S^2=-vI`$. For each nonzero rational vector $`w`$ there, the vectors $`w,Sw`$ are orthogonal, and $`\|Sw\|^2=v\|w\|^2`$. Their span is $`S`$-stable, and skew symmetry makes its orthogonal complement stable as well. Repetition decomposes the complement into rational planes. Hence $`r`$ is odd and each plane contributes $`v`$ times a rational square to the Gram determinant. A rational change of basis changes a Gram determinant by a square. Therefore

```math
\frac{\prod_{i=1}^r s_i}{v^{(r+1)/2}}\ \text{is a nonzero rational square}.
```

Apply this to right multiplication by a subgroup of prime order $`p`$. It acts freely, so $`s_i=p`$ and $`r=v/p`$. If $`r\equiv3\pmod4`$, the displayed identity would make $`p`$ a rational square. Thus $`r\equiv1\pmod4`$, and the identity makes $`v/p`$ a rational square. For each prime $`p\mid v`$, the exponent of $`p`$ in $`v`$ must consequently be odd and every other prime exponent even. Two distinct prime divisors are impossible.

## An exact check at order 147

In Garcia's centerless example the right action of an element of order seven splits 147 coordinates into 21 cycles. The residue $`7`$ has order seven modulo $`29`$, so the first proof also runs over this finite field. A putative determinant would square to $`(-147)^{21}\equiv12\pmod{29}`$. Checking the 29 residues shows that 12 is a nonsquare. The verifier prints this line from its computation.

```text
order 147, centerless C49 semidirect C3: 21 right cycles of length 7; determinant square would be 12 modulo 29 (a nonsquare)
```

The verifier also checks an actual skew Hadamard difference set in the nonabelian group $`C_9\rtimes C_3`$ of order 27, whose existence Garcia credits to Kibler. It checks every difference count and each of eight restricted determinants. It tests the rational orbit calculation on equal and unequal orbit sizes. [Garcia on the order-27 example](https://arxiv.org/pdf/2606.13536#page=8)

## Verification

The main conjecture is **Lean checked**. The theorem `GarciaConjecture.of_skew_difference_set` takes the skew partition and the constant ordered-difference counts as hypotheses. It derives the parameters and proves that the group is a $`p`$-group, including the one-element boundary if an empty difference set is allowed. The formal proof uses the cyclotomic argument. The rational Gram determinant argument is a second written proof. [Proof.lean](Proof.lean) · [check.py](check.py)

Run the following from the repository root. The Python check uses only the standard library.

```sh
python garcia-skew-p-groups/check.py
lake build garcia-skew-p-groups
```
