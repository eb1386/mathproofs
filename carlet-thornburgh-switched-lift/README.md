STATUS: PROVED

# An exact formula for the exclude parity adjoint of a switched cube

For every $n\ge6$ and every nonzero $d$ in $K=\mathbb{F}_{2^n}$, let $F_d(x)=x^3+dT(d^{-3}x^9)$, where $T$ is the absolute trace. For the exclude parity adjoint $\varepsilon_{F_d}$ of Carlet and Thornburgh, define $w=du^3$. Then for all $u\in K$,

$$
d\,\varepsilon_{F_d}(u)=w+w^3+w^6+w^{3/8}+w^{3/4}.
$$

Fractional exponents with power-of-two denominators use the unique inverse Frobenius. We identify field vectors and covectors by the trace pairing. Lilya Budaghyan, Claude Carlet and Gregor Leander constructed the input maps. Their first paper gives the case $d=1$, and their subsequent construction includes the general parameter. The adjoint and the hyperplane degree assertion appear in Claude Carlet and Darrion Thornburgh, arXiv:2608.23888v2, Definition 5.1 and Proposition 6.4. [Original cube switch](https://doi.org/10.1016/j.ffa.2008.10.001) · [General construction](https://doi.org/10.1109/ITW.2009.5351383) · [Definition 5.1](https://arxiv.org/html/2608.23888v2#S5) · [Proposition 6.4](https://arxiv.org/html/2608.23888v2#S6)

Definition 5.1 determines $\varepsilon(0)=0$ and, for each nonzero $u$ and $v$, the bit $T(v\varepsilon(u))=1+m_u(v)\pmod{2}$. Here $m_u(v)$ counts the two-dimensional linear subspaces of the hyperplane $T(ux)=0$ on which the four function values sum to $v$. Proposition 6.4 asserts that for every quadratic APN map in even dimension $n\ge4$, restriction to each linear hyperplane gives a near-bent component indicator of degree $n-1$. The classification below determines every exception in this switched family. The separate [finite counterexamples](../carlet-thornburgh-adjoint-zero/README.md) give the unrestricted disproof.

In even dimension the formula classifies every hyperplane $H=\{x:T(ux)=0\}$, $u\ne0$, for which the indicator of the near-bent components of $F_d|_H$ has degree below $n-1$. Among even dimensions in this family exceptions occur precisely when $10\mid n$. The number for each parameter is as follows.

- For a cube $d$, count 30 when $30\mid n$ and 105 when $70\mid n$, adding both contributions when both divisibilities hold. Each missing contribution counts as zero.
- For a noncube $d$, the count is 15 when $10\mid n$ and $30\nmid n$. It is zero in all other even dimensions.

In odd dimensions $n\ge7$ the adjoint has 35 nonzero roots if $35\mid n$, and zero otherwise. Each choice of $d\ne0$ gives the same count. This concerns the zero-fiber assertion following Theorem 5.5. Proposition 6.4 concerns even dimensions.

In dimension ten, a noncube gives 15 exceptional hyperplanes. One has 512 points and 43,435 two-dimensional planes. Across the 1,023 nonzero output labels every plane multiplicity is odd, with minimum 29 and maximum 57. In dimensions four and five, the adjoint has zero nonzero roots by direct verification and, in dimension five, parameter scaling.

## Recovering the polar form

Write $P=\pi_{F_d}$ for the unique normal to each nonzero derivative image, with $P(0)=0$. For any $v\in K$, put $f_v(x)=T(vP(x))$. Let $C_v(u)$ count the $x$ with both $f_v(x)=1$ and $T(ux)=1$. For $u\ne0$, the Walsh difference $W_{f_v}(u)-W_{f_v}(0)$ is $4C_v(u)-2^n$. Lemma 5.2 in the original paper shows that $C_v(u)$ is even and $C_v(u)/2\bmod 2=T(v\varepsilon(u))$. This also holds at zero since both sides vanish. In the identity $C_v(u)+C_v(t)-C_v(u+t)$, each input counted by both forms contributes twice. Trace nondegeneracy now gives the vector identity

$$
\varepsilon(u+t)+\varepsilon(u)+\varepsilon(t)
=\sum_{x\in K}P(x)T(ux)T(tx).
$$

In even dimension, let $\omega$ be a primitive cube root of unity. Then $P(\omega x)=P(x)$. This follows either from the derivative images of $F_d(\omega x)=F_d(x)$ or the explicit normal below. Changing variables in the count $C_v$ proves $\varepsilon(\omega u)=\varepsilon(u)$. Any two maps vanishing at zero with the same polar form differ by an additive map $L$. If both are invariant under multiplication by $\omega$, then $L((1+\omega)u)=0$ for all $u$, so $L=0$. This establishes uniqueness without assuming homogeneity. [Walsh identity, §5](https://arxiv.org/html/2608.23888v2#S5)

## The derivative normals

Write $c=d^{-3}$. For any nonzero direction $s$, the linear part of the cube derivative has image $U=\{z:T(s^{-3}z)=0\}$ and kernel $\{0,s\}$, by the substitution $z=s^3(w^2+w)$. The full polar map is obtained by composing this derivative with $z\mapsto z+dT(L_s z)$, where

$$
L_s=(cs^{-3})^{1/4}+(cs^3)^{1/2}+cs^6 .
$$

Indeed $w^8+w=(w^2+w)^4+(w^2+w)^2+(w^2+w)$, and the trace is Frobenius-invariant. Put $h=T(ds^{-3})$. Directly moving square and fourth roots across the trace gives $T(d L_s)=T(ds^{-3}+d^{-1}s^3+d^{-2}s^6)=h$. If $h=0$, the displayed linear transformation is invertible (its square is the identity) and preserves $U$. If $h=1$, its possible nonzero kernel vector $d$ is outside $U$, and every image value is orthogonal to $L_s$. Thus it is injective on $U$ in both cases, proving APN. The trace-zero branch of this computation also appears for general switched cubes in Lemma 3 of the earlier work on 0-extendability. [Earlier normal calculation](https://doi.org/10.1007/s10623-022-01111-6)

The normal at zero is zero. For a nonzero $s$, the result is $P(s)=s^{-3}$ when $h=0$ and $P(s)=L_s$ when $h=1$. For $d=1$ both branches were recorded explicitly by Budaghyan, Carlet and Helleseth. [Earlier two-branch computation](https://doi.org/10.1109/ITW.2011.6089365) · [Beierle and Carlet, Lemma 3 and Remark 2](https://doi.org/10.1007/s10623-022-01111-6)

## Binary weights in the trace expansion

The two branches above combine as follows.

$$
P(x)=x^{-3}+T(dx^{-3})\left(x^{-3}+c^{1/4}x^{-3/4}+c^{1/2}x^{3/2}+cx^6\right)
$$
for $x\ne0$.

Write $M=2^n-1$, and read bit indices cyclically modulo $n$. For one monomial $a x^h$ of $P$, its contribution to the polar form comes from pairs $i,j$ with $2^i+2^j=-h\pmod M$. Indeed, summing $x^{h+2^i+2^j}$ on $K^\times$ gives one at residue zero and zero otherwise. In even dimension every exponent of $P$ is divisible by three modulo $M$, so $i=j$ cannot contribute. In odd dimension the same exclusion follows directly from the two weight rules below: a nonzero residue of either form has at least two bits. A two-bit residue with bit set $\{i,j\}$ thus contributes exactly the polar form of $a u^{2^i+2^j}$. Two elementary rules give all two-bit residues.

* For $3(2^k+2^s)$, they occur at $k=s,s+1,s-1$, with bit sets $\{s+1,s+2\},\{s,s+3\},\{s-1,s+2\}$, respectively. This follows by adding the adjacent pairs $\{k,k+1\},\{s,s+1\}$. Disjoint pairs give four bits.
* For $3(2^k-2^s)$, they occur at $k=s+1,s+2$, with bit sets $\{s,s+1\},\{s,s+3\}$. Rotate by $-s$. At differences 1 and 2 the values are 3 and 9. For $3\le r\le n-2$, $3(2^r-1)=2^{r+1}+(2^r-3)$ has weight $r$. At $r=n-1$ its reduced representative is $2^{n-1}-2$, of weight $n-2$. Difference zero gives residue zero.

Applying these rules to the five summands gives the following contributions.

- $x^{-3}$ gives $\{0,1\}:1$.
- $T(dx^{-3})x^{-3}$ gives $\{1,2\}:d$, $\{0,3\}:d^2$, $\{-1,2\}:d^{1/2}$.
- $T(dx^{-3})c^{1/4}x^{-3/4}$ gives $\{-1,0\}:d^{-1/2}$, $\{-2,1\}:d^{-1/4}$, $\{-3,0\}:d^{-5/8}$.
- $T(dx^{-3})c^{1/2}x^{3/2}$ gives $\{-1,0\}:d^{-1/2}$, $\{-1,2\}:d^{1/2}$.
- $T(dx^{-3})cx^6$ gives $\{1,2\}:d$, $\{1,4\}:d^5$.

The resulting polynomial is

$$
u^3+d^2u^9+d^5u^{18}
+d^{-5/8}u^{1+2^{n-3}}+d^{-1/4}u^{2+2^{n-2}} .
$$

Coincident bit pairs in dimension six simply add. In even dimension all five exponents are divisible by three as residues modulo $M$, so this polynomial is invariant under $u\mapsto\omega u$. By polar uniqueness it is $\varepsilon(u)$. Multiplying by $d$ and using $w=du^3$ gives the stated formula at all inputs, including zero.

## The additive term in odd dimension

Work in $K=\mathbb{F}_{2^n}$, let $M=2^n-1$, and write $P$ for the trace-coordinate normal of the switched cube. Fix $v$ and put $f(s)=T(vP(s))$, $S=\{s:f(s)=1\}$. Since $P(0)=0$, the set $S$ excludes zero. The even number $C_v(u)=|\{s\in S:T(us)=1\}|$ satisfies $T(v\varepsilon(u))=C_v(u)/2\bmod2$ when $n\ge4$, including $u=0$. For even integers $h$, $\binom{h}{2}\equiv h/2\bmod2$. It follows that

$$
T(v\varepsilon(u))=\sum_{\{s,t\}\subset S,\ s\ne t}
T(us)T(ut),
$$

where each unordered pair occurs once. Expanding the traces gives two-bit exponents from distinct Frobenius powers. At equal powers indexed by $i$, the coefficient of $u^{2^{i+1}}$ is $e_2(S)^{2^i}$, where $e_2(S)=\sum_{\{s,t\}\subset S,\ s\ne t}st$. This accounts for all possible one-bit exponents, including $u^{2^n}=u$. We will prove $e_2(S)=0$.

Select one representative $r$ from each pair $\{r,r^{-1}\}$ in $K^\times\setminus\{1\}$. Each pair has two elements because $M$ is odd. Every unordered pair of distinct nonzero elements has a unique orientation $(s,rs)$ for exactly one representative. Consequently

$$
e_2(S)=\sum_r r\sum_{s\in K^\times}s^2 f(s)f(rs).
$$

For $f(s)=\sum_h a_hs^h$ on $K^\times$, the inner sums vanish whenever no two support exponents satisfy $h+h'=-2\bmod M$, allowing $h=h'$. This follows by summing each power of $s$ over the cyclic group $K^\times$. In particular the conclusion requires neither a choice of vector-space basis nor division in characteristic two.

## Excluding the dangerous exponents

The explicit formula for $P$ shows that every exponent of $f$ modulo $M$ is three times a signed sum of at most two powers of two. Expanding the trace rotates bit positions, preserving this property. If $h+h'=-2$, the residue $-2/3$ must therefore be a signed sum of at most four powers of two. Division by three is valid because $n$ is odd.

Count the runs of ones in the cyclic $n$-bit representation, representing zero by the all-zero word. Adding a power of two changes this count by at most one. Rotate to put the addition at the last bit. The carry turns a suffix of ones into zeros and the adjacent zero into one. There are at most two changed transitions after counting the internal transition that reverses orientation. If the result would be the all-ones representative, its residue is zero and the preceding word had a single run. A carry across the final bit wraps to the initial one, as $2^n=1\bmod M$. Subtraction has the same bound by reversal. Thus any signed sum of at most four powers has at most four cyclic runs. On the other hand,

$$
-2/3\equiv (2^{n+1}-4)/3=2^2+2^4+\cdots+2^{n-1}\pmod M .
$$

This word has $(n-1)/2$ runs, more than four for odd $n\ge11$. The dangerous pair cannot occur. Hence all one-bit coefficients of $T(v\varepsilon(u))$ vanish in those dimensions.

Write $E$ for the polynomial obtained from the polar calculation. Its polar computation also works in odd dimensions: the weight classification of $3(2^k\pm2^s)$ works for all $n\ge6$, and none has weight one. The candidate has only two-bit exponents, even after cyclic rotation in its scalar trace. Therefore $T(v(\varepsilon-E))$ is additive and has only two-bit exponents. It vanishes, since an additive map on a finite field has a unique reduced linearized polynomial, supported on single powers of two. Taking every $v$ proves $\varepsilon=E$ for odd $n\ge11$. For $n=7,9$, one exact table per dimension suffices since cubing is bijective. Indeed if $z^3=d$ then $F_d(zx)=dF_1(x)$ and $d\varepsilon_d(u)=\varepsilon_1(zu)$ by the Walsh identity. The standalone verifier tests every input. In these two dimensions it additionally enumerates every two-dimensional plane in every hyperplane and checks all output labels directly against Definition 5.1. At $n=5,d=1$ the true adjoint differs from the displayed expression by $u^2+u^4$.

## Why a zero is exactly a degree drop in even dimension

For even $n\ge4$, a quadratic APN $F$ and $H=u^\perp$, let $N$ be the set of near-bent output masks on $H$. Let $m(v)$ count binary planes in $H$ whose four $F$-values sum to $v$. The adjoint's definition is $v\cdot\varepsilon_F(u)\equiv1+m(v)\pmod2$ for nonzero $v$. The dot here denotes the chosen nondegenerate pairing.

Write $R(b\cdot F|_H)$ for the radical of the component's polar form. Count pairs $x,y\in H$ whose polar value $F(0)+F(x)+F(y)+F(x+y)$ equals $v\ne0$. Every such plane contributes six pairs. Character orthogonality gives

$$
6m(v)=\frac{1}{2}\sum_b(-1)^{b\cdot v}|R(b\cdot F|_H)|.
$$
The factor $1/2$ is $|H|/2^n$. Each scalar polar character sum on $H\times H$ is $|H|$ times its radical size. On the odd-dimensional space $H$, that size is two for a near-bent component and a multiple of eight otherwise. Consequently $\sum_{b\in N}(-1)^{b\cdot v}\equiv2m(v)\pmod4$, and $|N|$ is even. Subtract from $|N|$ and divide by two: the linear form $v\cdot(\sum_{b\in N}b+\varepsilon_F(u))$ equals the constant $|N|/2+1\bmod2$ on every nonzero vector. Such a linear form is zero, so $\sum_{b\in N}b=\varepsilon_F(u)$. Even total weight makes the degree-$n$ coefficient of the indicator vanish. The coefficient of degree $n-1$ omitting coordinate $j$ equals the parity of $|\{b\in N:b_j=0\}|$, hence the $j$th coordinate of this sum. This proves the criterion.

## All exceptional hyperplanes in this family

By the corrected top-coefficient criterion, a hyperplane $T(ux)=0$, $u\ne0$, fails the claimed degree precisely when $\varepsilon(u)=0$. Raise the formula to the eighth power. Its right side becomes

$$
w^{48}+w^{24}+w^8+w^6+w^3=w^3 A(w)B(w),
$$

where $A=w^{10}+w^7+1$ and $B=w^{35}+w^{32}+w^{29}+w^{26}+w^{25}+w^{23}+w^{20}+w^{19}+w^{17}+w^{15}+w^{14}+w^{13}+w^{12}+w^7+w^5+w^3+1$. Both binary factors are irreducible. The ten roots of $A$ are primitive in degree ten. Successive squaring interchanges the two noncube classes, giving five in each class. They belong to $K$ exactly when $10\mid n$. Under extension of degree $m=n/10$, their exponent relative to a primitive element acquires a multiplier congruent to $1+2^{10}+\cdots+2^{10(m-1)}\equiv m\pmod3$, times a unit modulo three. All ten become cubes exactly when $3\mid m$. The 35 roots of $B$ already are cubes in their odd-degree field since $3\nmid(2^{35}-1)$. They occur exactly when $35\mid n$, equivalently $70\mid n$ among the even dimensions. In even dimension, for each root $w$ in the coset $d(K^\times)^3$, the equation $du^3=w$ has exactly three solutions. Over the binary field each nonzero normal specifies a distinct hyperplane. This gives the even-dimensional counts. In odd dimension only the degree-35 factor can have roots, and each of its 35 roots has a unique preimage $u$ because cubing is bijective. [Source definitions and numbered claim](https://arxiv.org/html/2608.23888v2#S6)

## Verification

Run `python check.py` in this folder. It checks irreducibility by binary polynomial modular exponentiation and gcds, and verifies the orders $1023$ and $34359738367$ of the two roots. It reconstructs the normal vector for every direction from the polar matrix, computes the adjoint by integer Walsh transforms, and compares every value with the displayed formula in every dimension from 6 to 14. It takes representatives of all three cubic cosets in even dimensions. In dimensions 5, 7 and 9 it also enumerates all hyperplane-plane incidences for $d=1$, totaling 1,085, 82,677 and 5,516,245 respectively. In dimension four it enumerates all 15 parameters, without applying the formula. For the ten-variable witness, use the polynomial basis modulo $t^{10}+t^3+1$, $d=t^{-1}=516$, and $u=t^8+t^5+t=290$. The verifier also checks every full-domain derivative fiber and counts the hyperplane planes literally.

Run `lake build` at the repository root to replay the Lean certificate. It proves the factorization in every commutative ring of characteristic two. It checks the bit-polynomial Rabin residues for both factors and the degree-ten multiplicative-order residues. Each of its three axiom reports contains only **propext**. The finite-field interpretation of the residues, the adjoint identity in all dimensions at least six, and the resulting counts are established by the written proof above. The standalone Python verifier also checks the degree-35 multiplicative order. The full classification is **exact check, not lean checked yet**. [Lean certificate](Proof.lean) · [Exact verifier](check.py)
