STATUS: PROVED

# An exponent bound for groups admitting skew Hadamard difference sets

If a group of order $`p^{2a+1}`$ admits a skew Hadamard difference set, then **every element has order dividing $`p^{a+1}`$**. Here $`p\equiv3\pmod4`$ is prime and $`a\ge0`$. The exponent of a finite group is the least common multiple of its element orders, so the same bound holds for the exponent. In the nonabelian group $`C_9\rtimes C_3`$ of order 27, the bound is nine and equality holds. [Garcia's question and discussion of the order-27 example](https://arxiv.org/pdf/2606.13536#page=8)

In the discussion following Conjecture 2.9, Vitor Araujo Garcia asks about exponent restrictions for nonabelian groups. His numbered conjecture concerns the **group order** and has a separate proof. Johnsen's exponent bound already gives this numerical inequality for abelian groups. Chen, Xiang and Sehgal obtained the stronger inequality $`2s\le a+1`$ for non-elementary abelian groups of exponent $`p^s`$. The order-27 example has $`a=1`$ and $`s=2`$. [Proof of the group-order conjecture](../garcia-skew-p-groups/) · [Johnsen](https://doi.org/10.1016/0021-8693(66)90029-9) · [Chen, Xiang and Sehgal](https://doi.org/10.1007/BF01388647) · [Salazar-Lazaro, Propositions 7.2–7.3](https://arxiv.org/pdf/1405.0045#page=23)

## A group of order 27 attaining the bound

In $`C_9\rtimes C_3`$, let $`(x,i)(y,j)=(x+4^i y\bmod9,i+j\bmod3)`$. Label $`(x,i)`$ by $`x+9i`$ using representatives $`0\le x<9`$ and $`0\le i<3`$. A skew Hadamard difference set has the following thirteen labels.

```text
2, 3, 4, 8, 9, 12, 14, 15, 16, 17, 20, 22, 26
```

The verifier checks that the set and its inverses partition the 26 nonidentity elements, and that each nonidentity element occurs six times as an ordered difference. It then computes the element orders and prints the following line. In particular, an element can require nine repetitions to reach the identity. Garcia credits Kibler for existence in this group. [Kibler's catalogue](https://doi.org/10.1016/0097-3165(78)90031-6) · [check.py](check.py)

```text
of the 26 nonidentity elements, 18 have order 9 and 8 have order 3.
```

## Proof

Let $`G`$ have order $`v=p^{2a+1}`$, and let $`D`$ be a skew Hadamard difference set. This means that $`D,D^{-1},\{1\}`$ partition $`G`$, and each nonidentity $`g`$ has the same number $`\lambda`$ of representations as $`xy^{-1}`$ with $`x,y\in D`$. In the integral group ring set $`B=\sum_{x\in D}x`$, $`B^*=\sum_{x\in D}x^{-1}`$, $`T=B-B^*`$ and $`J=\sum_{g\in G}g`$. Write $`\tau(g)`$ for the coefficient of $`g`$ in $`T`$. Thus $`\tau(1)=0`$ and $`\tau(g)=\pm1`$ otherwise.

The partition gives $`|D|=(v-1)/2`$ and $`B+B^*=J-1`$. Counting ordered differences gives $`\lambda=(v-3)/4`$ and $`BB^*=(\lambda+1)1+\lambda J`$. Since $`J`$ is central, $`B`$ commutes with $`B^*`$, and $`J^2=vJ`$. These identities give the signed-square equation used by Garcia. [Garcia, proof of Theorem 2.2](https://arxiv.org/pdf/2606.13536#page=6)

```math
T^2=(J-1)^2-4BB^*=J-v\,1 .
```

### A trace on cyclic cosets

Choose a nonidentity $`h\in G`$. Its order is $`q=p^s`$ with $`s\ge1`$. Put $`b=p^{s-1}`$ and $`m=v/q`$, and choose a primitive complex $`q`$th root $`\zeta`$. In the complex group algebra, the $`\zeta`$-eigenspace $`W`$ of right multiplication by $`h`$ has a basis indexed by representatives $`x`$ of the sets $`x\langle h\rangle`$.

```math
v_x=\sum_{j=0}^{q-1}\zeta^{-j}xh^j .
```

Indeed, on each cycle its first coefficient determines the others. These $`m`$ cycles partition the group basis. Left multiplication by $`T`$ preserves $`W`$ by associativity. Each $`v_x`$ has coefficient sum zero, so $`Jv_x=0`$. The restricted operator $`M=L_T|_W`$ satisfies $`M^2=-vI`$.

Let $`\omega=\zeta^b`$, let $`\chi`$ denote the quadratic character modulo $`p`$ with $`\chi(0)=0`$, and form the Gauss sum $`\gamma=\sum_{t=1}^{p-1}\chi(t)\omega^t`$. Since $`\chi(-1)=-1`$, conjugation yields $`\overline\gamma=-\gamma`$. To calculate $`|\gamma|^2`$, write the two nonzero indices in the product as $`ut`$ and $`t`$. Their character product is $`\chi(u)`$. The sum of $`\omega^{(u-1)t}`$ over $`t\ne0`$ is $`p-1`$ for $`u=1`$ and $`-1`$ otherwise. Since $`\sum_{u\ne0}\chi(u)=0`$, this gives $`|\gamma|^2=p`$ and $`\gamma^2=-p`$.

The two roots of $`X^2+v`$ are the distinct numbers $`\pm p^a\gamma`$. Consequently $`M`$ is diagonalizable, and its trace is the difference of the two eigenvalue multiplicities times $`p^a\gamma`$. Those multiplicities sum to the odd dimension $`m`$. Their difference $`u`$ is therefore a nonzero odd integer with $`|u|\le m`$, and $`\operatorname{tr}(M)=up^a\gamma`$.

### Recovering one coefficient

If $`gx=yh^j`$ with $`x,y`$ among the representatives, then $`g v_x=\zeta^j v_y`$. Thus a left translation enters the diagonal term at $`v_x`$ precisely for $`g=xh^jx^{-1}`$. Summing over the basis gives the second trace expression

```math
\operatorname{tr}(M)=\sum_{j=0}^{q-1}c_j\zeta^j,\qquad
c_j=\sum_x\tau(xh^jx^{-1}),\qquad |c_j|\le m,\quad c_0=0 .
```

Replacing $`x`$ by another representative $`xh^i`$ gives the same conjugate $`xh^jx^{-1}`$, so the formula applies to arbitrary cyclic subgroups. Comparing the two trace expressions yields $`F(\zeta)=0`$ for the polynomial

```math
F(X)=\sum_{j=0}^{q-1}c_jX^j-up^a\sum_{t=1}^{p-1}\chi(t)X^{tb}.
```

The minimal polynomial of $`\zeta`$ over the rationals is $`\Phi_q(X)=1+X^b+\cdots+X^{(p-1)b}`$. It divides $`F`$. Since $`\deg F<q`$ when $`F\ne0`$, the quotient has degree below $`b`$. For $`F=0`$ take the zero quotient. Multiplying any such quotient by $`\Phi_q`$ repeats its coefficient at each $`r<b`$ in positions $`r,r+b,\ldots,r+(p-1)b`$. In particular, all coefficients of $`F`$ at positions $`tb`$ agree with its constant coefficient, which is zero. Hence $`c_{tb}=up^a\chi(t)`$ for $`1\le t<p`$. Taking $`t=1`$ gives

```math
p^a\le |u|p^a=|c_b|\le m=p^{2a+1-s}.
```

Thus $`s\le a+1`$. The identity has order one, so every element order divides $`p^{a+1}`$, as claimed.

## Verification

The full exponent theorem is **lean checked**. `GarciaExponent.exponent_of_skew_difference_set` takes the group order, the skew partition and the uniform difference counts as hypotheses. Its conclusion is that the group exponent divides $`p^{a+1}`$. The proof imports the signed group-ring identity from the group-order result and checks the coset action, both trace formulas and the coefficient bound. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [Proof.lean](Proof.lean)

The standard-library verifier multiplies every restricted matrix in the order-27 example using exact cyclotomic arithmetic. It independently computes each trace from the conjugate signs and checks the coefficient identity. It also checks the prime-order example at seven. Run these commands from the repository root. [check.py](check.py)

```sh
python -I -B garcia-skew-exponent/check.py
python -I -B -O garcia-skew-exponent/check.py
lake build garcia-skew-exponent
```
