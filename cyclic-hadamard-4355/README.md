STATUS: PROVED

# No cyclic Paley–Hadamard difference set of length 4355

There is no sign sequence $f$ of period $4355$ satisfying $\sum_x f(x)f(x+s)=-1$ for every nonzero cyclic shift $s$. Equivalently, there is no cyclic $(4355,2177,1088)$ difference set. Such a set would have 2177 elements with each nonzero element occurring exactly 1088 times as an ordered difference. Since $4355=5\cdot13\cdot67$ is squarefree, every abelian group of this order is cyclic.

Song and Golomb identified this period in their 1994 classification problem. Kim and Song's later bound reaches 3435. Baumert and Gordon's Table 5 explicitly lists 4355 as one of seven outstanding cases below 10,000. Gordon's 2019 talk retains it. His April 24, 2026 archive marks the exact entry DS(4355,2177,1088,[4355]) open. A November 28, 2026 (UTC) search for the parameter triple, cyclic Paley–Hadamard sets, ideal binary autocorrelation, multiplier orbits and field descent found no later proof of this case. The full Song–Golomb conjecture remains open. [Song and Golomb](https://coding.yonsei.ac.kr/publications/international_journal/pdf/1266song.pdf) · [Kim and Song](https://doi.org/10.1109/JCN.1999.6596693) · [Baumert and Gordon, arXiv:math/0304502, Table 5](https://arxiv.org/pdf/math/0304502#page=7) · [Gordon, slide 42](https://cargo.wlu.ca/ArasuFest/ArasuFest_talks/Dan_Gordon.pdf#page=42) · [La Jolla archive v1.3](https://zenodo.org/records/19740740)

**Verification of the original statement.** Lean checks the nonexistence of both the cyclic difference set and the binary sequence of period 4355. The proof formalizes the multipliers, passes to the 335-element quotient, determines its full central fiber, and derives the finite-field contradiction. Each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`. [Lean source](Proof.lean)

## Proof of the period 4355 theorem

Suppose $f$ is a sign word on $G=C_{4355}$ with all off-peak autocorrelations $-1$. Write $S_K$ for the sum of the elements of a finite group $K$, $\delta$ for its identity basis element, and $*$ for the integral group ring involution induced by inversion. Then $ff^*=4356\delta-S_G$. The sum of the coefficients of $f$ has square one. Negate $f$ if necessary to make this sum $-1$. Its positive support $D$ satisfies $f=2D-S_G$ and $DD^*=1089\delta+1088S_G$, with $|D|=2177$. Conversely every difference set with these parameters gives such a sign word.

### The distinguished fiber

Translate $D$ so that the sum of its elements in $G$ is zero. This is possible since $\gcd(2177,4355)=1$. Its projection to every quotient then also has zero sum of positions, counted with multiplicities. Any numerical multiplier on that quotient therefore fixes the projection. A translation by $h$ would change the sum by $2177h$, which is zero only for $h=0$.

The order of $D$ is $1089=3^2 11^2$. Modulo $67$, the common power $3=11^{51}$ is a contracted multiplier, and $3^{11}=-1$. The signed projection to $C_{67}$ is therefore invariant under inversion. This uses both prime divisors of the order, as required by the contracted multiplier theorem. [Baumert and Gordon, Theorem 3.2](https://arxiv.org/pdf/math/0304502#page=5)

For a primitive complex $67$th root $\zeta$, its Fourier value $\alpha$ is real by inversion symmetry. Its squared absolute value is $4356$ by the correlation equation, so $\alpha=\pm66$. Since $\alpha$ is rational and all nonprincipal characters of $C_{67}$ are Galois conjugate, every such Fourier value equals $\alpha$. Fourier inversion gives the signed sum on the zero fiber as $(-1+66\alpha)/67$. Integrality forces $\alpha=66$, giving the sum $65$. Every one of the $65$ signs on this fiber is therefore $+1$.

### The norm of the orbit sums

Use the Chinese remainder coordinates $G=A\times C_{67}$, with $A=C_{65}$. Modulo $4355$ the common power $131=3^{12}=11^{84}$ is another numerical multiplier, now of the full group. It is one modulo 65 and has order 11 modulo 67. Thus its action fixes each first coordinate and partitions the nonzero second coordinates into six orbits of length 11. Choose one representative $z_j$ from each orbit and set

$$U_x=\frac12\sum_{j=1}^6 f(x,z_j)\qquad(x\in A).$$

These are integers since six signs have an even sum. The projection to $A$ is $s=S_A+22U$, where $\sum_x U_x=(-1-65)/22=-3$. Projection of the correlation identity gives $ss^*=4356\delta-67S_A$. On expanding the left side, its terms involving $S_A$ sum to $(65+44(-3))S_A=-67S_A$. Consequently

$$UU^*=9\delta.$$

### Vanishing modulo 11

Choose the order-five character $\chi(x)=3^x$ in $\mathbb F_{11}^\times$. For $0\le z<67$, set

$$b_z=\sum_{x\in A}f(x,z)\chi(x),\qquad c_z=\sum_{x\in A}f(x,-z)\chi(x)^{-1},$$

and use these coefficients to define $B(X)$ and $C(X)$. The constant coefficients vanish because the zero fiber is constant and each nontrivial character has sum zero. Evaluating the $A$ coordinate of $ff^*$ gives

$$B(X)C(X)=0\pmod {X^{67}-1}$$

over $\mathbb F_{11}$, since the scalar $4356$ is zero there and the group-sum term vanishes under $\chi$. The order of $11$ modulo $67$ is $66$, so the $67$th cyclotomic polynomial is irreducible over this field. It divides $B$ or $C$. Each has degree at most $66$ and constant coefficient zero. Since $\Phi_{67}$ is monic of degree $66$ and constant coefficient one, the divisible polynomial must be zero.

If $B=0$, summing over the six representatives gives $2U(\chi)=0$. If $C=0$, negation permutes the six orbits, giving $2U(\chi^{-1})=0$. But evaluation of $UU^*=9\delta$ gives $U(\chi)U(\chi^{-1})=9$ in $\mathbb F_{11}$. This contradiction proves the assertion.

### Quantifiers and compatibility

The two multipliers are applied to the same translated difference set. Only the projection onto $C_{67}$ needs to be inversion-invariant. The full common power fixes the $C_{65}$ coordinate pointwise. Both inversions in $C(X)$ derive from the single involution $*$ and permit either orientation of $\chi$ to vanish. The argument covers every choice of nonzero shift and either total sign. It proves one previously listed case of the general conjecture.

## Replaying the checks

From the repository root, run this command with Python 3. [check.py](check.py) uses the standard library and contains an independent polynomial gcd certificate over the field of eleven elements.

~~~text
python cyclic-hadamard-4355/check.py
~~~

From the repository root, build the pinned Lean and Mathlib project.

~~~text
lake build
~~~

To see the axiom reports for this file directly, use the following command from the same directory.

~~~text
lake env lean cyclic-hadamard-4355/Proof.lean
~~~

Lean 4.36.0 and Mathlib v4.36.0 check each printed theorem using propext, Classical.choice and Quot.sound.
