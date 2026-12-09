STATUS: DISPROVED (counterexample)

# The first failure of the Shi–Tang Paley type conjecture

At matrix order 177,148, Chenlu Shi and Boxin Tang predicted type 22,038. The exact type is 22,039. This is the first counterexample. The formula below gives the type of the first Paley Hadamard construction at every admissible order. Shi and Tang stated their conjecture immediately after Lemma 3 in *Designs from good Hadamard matrices*, Bernoulli, 2018. [Original statement](https://doi.org/10.3150/16-BEJ891)

For four chosen columns, read the four signs in each row, identifying a sign pattern with its simultaneous negative. The type is the smallest count of a pattern class, across all patterns and all choices of four columns.

Run `python check.py` in this folder. From the repository root run `lake build`. The exact verifier prints the following values.

```text
eight small prime fields: direct all-column maxima match the formula
nonprime admissible field orders through 177147 = 14
field order = 177147, matrix order = 177148
normalized four-column cases = 177145
largest absolute four-column sum = 836, attained in 297 cases
four columns: infinity, 0, 1, 105; direct signed sum = 836
predicted type = 22038, actual type = 22039
```

The full result is **not lean checked yet**. The 35 checked declarations include the transformation and orthogonality of the actual Paley matrix, its four exceptional rows, and the Legendre elliptic curve’s point count. For the concrete Galois field of order 177,147, Lean proves that every row-pattern class contains at least 22,039 rows, assuming Hasse’s point-count bound. The written proof invokes Hasse’s theorem to discharge that hypothesis. The exact verifier supplies the quartet attaining 22,039. The formula for all orders also uses the classical classification of elliptic traces. [Lean declarations](Proof.lean)

## Corrected type

Let $q=p^a\equiv3\pmod4$ be a prime power, $n=q+1$, and let $b$ be the four-column type of the first Paley Hadamard matrix. Let $\ell$ be the lower bound in Lemma 3 of Chenlu Shi and Boxin Tang. They conjectured that $b=\ell$ at every admissible order. Write $T=4\lfloor\sqrt q/2\rfloor$, the greatest multiple of four at most $2\sqrt q$. Then

```math
 b=\begin{cases}
 \ell+1 & T>0,\quad p\mid T,\quad (n-T)/4\text{ odd},\\
 \ell   & \text{otherwise}.
 \end{cases}
```

The smallest exception has $q=3^{11}$ and $b=22039$, while $\ell=22038$. [Original conjecture, §2.3](https://doi.org/10.3150/16-BEJ891)

## Measuring four columns

Use projective representatives $v_\infty=(1,0)$ and $v_x=(x,1)$ over $\mathbb F_q$. Write $\chi$ for the quadratic character with $\chi(0)=0$. The Paley matrix is $H_{xx}=1$ and $H_{xy}=\chi(\det(v_x,v_y))$ for $x\ne y$. The infinity row is positive and its column has negative finite entries. A nonsquare dilation interchanges the conventions $x-y$ and $y-x$ on the finite core. This description fixes columns throughout the proof.

For four distinct columns $S$ put $J(S)=\sum_x\prod_{i\in S}H_{xi}$. Shi and Tang's Theorem 1 gives $8b=n-\max_S|J(S)|$. After normalizing one column to ones, a triple product in the reduced design is exactly the four-column product involving that column. For each individual $S$, multiply each row by its sign in the first chosen column. The other three signs each have zero first moment and their three pair products have zero sum by orthogonality. Expanding the indicator of a fixed sign pattern thus gives a count $(n\pm J(S))/8$. In particular $J(S)\equiv n\bmod8$, a residue unchanged by negation since $4\mid n$. [Shi and Tang, Theorem 1 and Appendix A](https://doi.org/10.3150/16-BEJ891)

## Trace and the four diagonal terms

Write $J=U+D$, where $D$ is the contribution of the four rows whose labels lie in $S$. In the product of these four row contributions, every off-diagonal pair occurs once in each orientation. There are six such pairs, giving product $\chi(-1)^6=1$. Therefore $D\in\{-4,0,4\}$.

For a projectivity $g$ represented by $`A\in\mathrm{GL}_2(q)`$, write $`v_{gx}=c_x A v_x`$. On a row $x\notin S$, the change in sign of the four-fold product is $\epsilon=\chi(\prod_{i\in S}c_i)$, since the row scale and determinant enter to the fourth power. On an exceptional row $x\in S$, the three off-diagonal factors give instead $\epsilon\chi(\det A)$: the remaining power of $c_x$ is even. Thus the new values are $\epsilon U,\epsilon\chi(\det A)D$. Projectivities of both determinant characters exist. As a consequence the largest magnitude in this projective orbit is $|U|+|D|$. This derivation accounts for the changing diagonal terms even for nonsquare determinant.

A projectivity sends three chosen labels to $\infty,0,1$. The fourth label becomes $\lambda\ne0,1$. For this representative the omitted rows remove exactly the roots and infinity. The nonexceptional sum is

```math
 U=-\sum_{x\in\mathbb F_q}\chi(x(x-1)(x-\lambda)).
```

This is the Frobenius trace $q+1-\lvert E_\lambda(\mathbb F_q)\rvert$ of the Legendre elliptic curve $E_\lambda:y^2=x(x-1)(x-\lambda)$. Its rational two-torsion makes $4\mid q+1-U$, hence $4\mid U$. From $U+D\equiv n\bmod8$ we obtain $|D|=0$ if $U\equiv n\bmod8$ and $|D|=4$ otherwise. Consequently the magnitude attainable from trace magnitude $t=|U|$ is

```math
 M(t)=t+4\,\mathbf 1_{(n-t)/4\ \mathrm{odd}} .
```

## Maximization

For nonsquare $q=p^a\equiv3\bmod4$, the possible trace magnitudes of Legendre curves are zero and exactly the multiples $t$ of four with $0<t\le2\sqrt q$ and $p\nmid t$. Indeed the ordinary elliptic traces are precisely the integers in the Hasse interval prime to $p$. The only nonzero supersingular candidates at odd exponent and odd characteristic occur for $p=3$, where their magnitudes $3^{(a+1)/2}$ are odd and cannot occur here. Trace zero exists. Auer and Top show that every elliptic curve whose rational group order is divisible by four is isogenous over the base field to a Legendre curve, with an exception only over square fields. Isogeny preserves the trace. These classical theorems give existence for every trace used in the maximum. Brouwer and Martin used related elliptic-curve arguments for triple intersections in undirected Paley graphs over fields of order $1\bmod4$. [Waterhouse, Theorem 4.1](https://www.numdam.org/articles/10.24033/asens.1183/) · [Auer and Top, Theorem 1.1](https://arxiv.org/pdf/math/0106273#page=2) · [Brouwer and Martin](https://arxiv.org/abs/2109.03654)

On the multiples of four, $M(t)$ rounds $t$ up to the nearest integer congruent to $n\bmod8$. It is nondecreasing. Directly comparing the two cases of Shi and Tang's Lemma 3 gives $n-8\ell=M(T)$, whether $n\equiv0$ or $4\bmod8$. If $T$ is eligible, the bound is attained. Otherwise $T>0$ and $p\mid T$. Now $T-4$ is eligible because $p$ is odd. When $T\equiv n\bmod8$, $M(T-4)=M(T)$; otherwise $M(T-4)=M(T)-8$. Dividing this last difference by eight proves the asserted correction. At $q=3$ we have $T=0$, which is eligible.

The original prediction also holds for every admissible cube $q=p^3$. If $T=4pu$, then the floor defining $T$ gives $0<p(\sqrt p-2u)<2$. The positive integer $p-4u^2$ is three modulo four, so it is at least three. Rationalizing the difference gives $p(\sqrt p-2u)=p(p-4u^2)/(\sqrt p+2u)>3\sqrt p/2>2$, a contradiction. Hence the endpoint at a cube is always eligible.

## The first failure

At $q=177147$, $841^2<4q<842^2$. Thus $T=840$, a multiple of three, and $(177148-840)/4=44077$ is odd. The predicted maximal correlation was 844 and the true value is 836. In the field with $\theta^{11}=\theta^2+2$, the four columns $\infty,0,1,\theta^4+2\theta^2+2\theta$ give signed sum $+836$. That last field element has base-three label 105. All primes satisfy the conjecture: for $p>4$, $2\sqrt p<p$, so no positive trace endpoint can be a multiple of $p$. The checker enumerates all 14 admissible nonprime field orders through $3^{11}$ and finds no smaller failure. [Exact verifier](check.py)

There is also a short independent exclusion of 844. Put $m=(3^{11}-1)/2=\sum_{i=0}^{10}3^i$ and $f=X(X-1)(X-\lambda)$. In characteristic three the residue of the character sum is $\sum_x f(x)^m$. Only the coefficient of $X^{q-1}$ contributes to this field sum, with a minus sign: the constant term is zero, the degree is $3m<2(q-1)$, and the nonzero field elements form a cyclic group. In the Frobenius product $f^m=\prod_{i=0}^{10}f^{3^i}$, the only choice of exponents adding up to $q-1=2m$ uses the middle term of every factor. Indeed subtracting $2m$ gives a balanced ternary sum with digits $-1,0,1$; its largest nonzero power exceeds the sum of all smaller ones. The coefficient is $(-(1+\lambda))^m$. Thus a trace divisible by three forces $\lambda=-1$. For this parameter the cubic is $X^3-X$, and pairing $x$ with $-x$ makes the integer sum zero. An absolute quartet sum of 844 would require trace magnitude 840 by the Hasse bound and the three possible diagonal corrections. This is impossible even without the trace-existence theorem.

## Independent computation

A determinant-square projectivity is a signed matrix symmetry. These projectivities are transitive on unordered triples: after sending a triple to $\{\infty,0,1\}$, composition with $x\mapsto1-x$ fixes that set and reverses determinant character. Thus all absolute correlations occur among the $q-2=177145$ fourth labels in the fixed triple normalization. They need not represent distinct four-set orbits.

Set $F(0)=1$ and $F(x)=\chi(x)$ elsewhere. For the normalized four columns the exact sum is $1-\sum_x F(x)F(x-1)F(x-\lambda)$. The standalone CPU verifier computes all these sums by additive convolution on $(\mathbb Z/3)^{11}$, using a ternary Fourier transform modulo 786433. The modulus exceeds $2q$, so the signed integers are recovered uniquely. It also evaluates the displayed witness directly on every row. A second program computes quadratic residues by squaring every field element, then sums the literal products for each fourth label on the GPU. All 31,380,705,315 finite row products gave the same 177,145 signed sums as the CPU computation. Exactly 297 fourth labels attain absolute sum 836. [CPU verifier](check.py)
