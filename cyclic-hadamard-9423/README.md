STATUS: PROVED

# No cyclic Paley–Hadamard difference set of length 9,423

No periodic sign sequence of length $9423$ has autocorrelation $-1$ at every nonzero shift. More generally, no abelian group of order $9423$ contains a $(9423,4711,2355)$ difference set. Here a difference set has the specified size $4711$, and each nonidentity group element occurs exactly $2355$ times as an ordered difference of its elements.

This settles the last entry of Baumert and Gordon's Table 5, one of seven exceptional lengths below $10,000$ in their study of the Song–Golomb conjecture. Gordon's April 2026 archive lists all three abelian groups of this order as open. Searches by parameters, group invariant factors, the seven-period list and ideal periodic autocorrelation did not locate an earlier proof. The general Song–Golomb conjecture remains open. [Song and Golomb, 1994](https://coding.yonsei.ac.kr/publications/international_journal/pdf/1266song.pdf) · [Baumert and Gordon, Table 5, arXiv:math/0304502](https://arxiv.org/pdf/math/0304502#page=7) · [Gordon, Zenodo v1.3](https://zenodo.org/records/19740740)

**Verification status.** Lean proves the cyclic difference-set and sign-sequence statements from their original definitions. For every abelian group of order 27 times the cyclic group of order 349, it also proves the signed obstruction after multiplier normalization. The extension to arbitrary abelian difference sets uses the published Hall–Menon multiplier theorem and the written argument below. [Formal proof](Proof.lean)

## Proof

If a sign word of length $v$ has every off-peak periodic autocorrelation $-1$, the square of its sum is $v-(v-1)=1$. Negate if necessary to obtain total $-1$. At $v=9423$ the support of positive signs has size $k=4711$. Writing $f=2\mathbf{1}_D-1$ and expanding its autocorrelation shows that $|D\cap(D+s)|=2355$ at every nonzero shift. The converse follows by the same expansion.

Let $D$ be such a difference set in an abelian group $G$ of order $9423=27\cdot349$, and write $G=H\times C_{349}$ with $|H|=27$. Its difference-set order is $n=4711-2355=2356=2^2\cdot19\cdot31$, coprime to $9423$. Take $t=1135$. Modular exponentiation gives

$$
2^{720}\equiv19^{39}\equiv31^{18}\equiv1135\pmod{9423}.
$$

These congruences hold modulo the exponent of $G$, which divides $9423$. The abelian second multiplier theorem of Hall and Menon applies with its divisor $n_1=n$ since $2356>2355$, and every prime factor of $n_1$ has a power equal to $t$. Thus $tD$ is a translate of $D$. As $k$ is coprime to $|G|$, translation uniquely normalizes the sum of the elements of $D$ to zero in $G$. Multiplication by $t$ preserves this condition, so $tD=D$ after normalization. [Second multiplier theorem, Result 1.3](https://www3.ntu.edu.sg/home/Bernhard/Publications/pub/Multiplier_Survey.pdf#page=2) · [Cyclic formulation, Theorem 3.2](https://arxiv.org/pdf/math/0304502#page=5)

The multiplier is one modulo 27, so it fixes $H$ pointwise. On $C_{349}$ it acts as $88$, of order $29$. There is one fixed point and twelve orbits of size $29$. In each of the 27 rows $\{i\}\times C_{349}$ the support size is $29j+e$ for $e\in\{0,1\}$. Its signed sum therefore satisfies $s_i=2(29j+e)-349\equiv\pm1\pmod{58}$.

Group all same-row pairs by their possible differences $(0,z)$ with $z\in C_{349}$. Summing the corresponding correlations gives

$$
\sum_{i\in H}s_i^2=9423-348=9075.
$$

Every $|s_i|$ is at most $95$, and the congruence gives the three possibilities $1,57,59$. If $A$ rows have magnitude $57$ and $B$ have magnitude $59$, subtracting the contribution of 27 unit squares gives

$$
3248A+3480B=9048,\qquad 14A+15B=39.
$$

If $A+B\le2$ the left side is at most $30$. If $A+B\ge3$ it is at least $42$. This contradiction proves the result.

## Reproduction and audit

Run `python check.py` to regenerate the multiplier congruences, every orbit on $C_{349}$, the possible row magnitudes, and the final contradiction. The script has no external dependencies. In the containing Lean project, run `lake build`. For a direct check under the project's pinned Mathlib environment, run `lake env lean Proof.lean` from this folder. The final cyclic theorems print only `propext`, `Classical.choice` and `Quot.sound`.

The three abelian exponents are $9423,3141,1047$. The verifier checks the common powers for all three. Reversing all signs accounts for the other possible total. The fixed point can contribute either sign, every other second-coordinate orbit has full length 29, and the norm bound applies to each of the 27 rows individually. The multiplier acts before the fibers are formed.

The standalone verifier prints the following result.

```text
period 9423, multiplier 1135, 27 squared row sums total 9075, zero compatible profiles
```
