STATUS: PROVED

# Periods of the exclude parity adjoint on the Budaghyan–Carlet–Leander binomials

The exclude parity adjoint can have exact period fourteen. The first example below acts on a field of size $2^{21}$, and the same period occurs in infinitely many dimensions. Within the family, the possible periods are 1, 2, 3, 6 and 14. In another infinite set of dimensions the first adjoint fails to be APN. These distinctions also determine which of the input maps have a self-adjoint representative under extended affine equivalence.

Claude Carlet and Darrion Thornburgh introduced the adjoint in Definition 5.1 of arXiv:2608.23888v2. Their Open Problems 5.18 and 5.10 ask for self-adjoint quadratic APN maps and for crooked maps whose ortho-derivatives have nonzero sums on every affine subspace of codimension two. Theorem 5.9 identifies the latter condition with the adjoint being APN. Lilya Budaghyan, Claude Carlet and Gregor Leander supplied the binomials and their APN and inequivalence results. Here we compute the adjoint and its iterates. [Questions and definitions](https://arxiv.org/html/2608.23888v2#S5) · [BCL, Corollaries 3 and 4](https://eprint.iacr.org/2006/445.pdf#page=13) · [Published construction](https://doi.org/10.1109/TIT.2008.928275)

## Formula and classification

Let $n=3k$ with $k\ge4$ and $3\nmid k$. Take $1\le s<n$ prime to $n$. In $K=\mathbb F_{2^n}$ use the pairing $T(xy)$, where $T$ is the absolute trace. Write $q=2^k$, $M=2^n-1$, $S=q^2+q+1$, $i=sk\bmod3$ and

$$
d=1+2^s,\qquad e=q^i+2^s q^{3-i}.
$$

Reduce Frobenius positions modulo $n$. Let $U$ be the subgroup of order $S$ of the multiplicative group of $K$. For nonzero $a,b$ take $r=b/a$ in $U$ outside its seventh powers. Set $z=r^{M/7}$, a nonidentity element of $\mathbb F_8^\times$. Then

$$
F(x)=ax^d+bx^e,\qquad
\varepsilon_F(x)=\frac{x^d}{a(1+z)}+\frac{z x^e}{b(1+z)}.
$$

The classification below counts distinct coefficient pairs at a fixed admissible $k,s$. Each of the six possible values of $z$ occurs for $MS/7$ pairs.

- For $k=0\bmod7$, every map has exact period fourteen.
- For $k=1\bmod7$, every first adjoint fails to be almost perfect nonlinear (APN). Iteration within the APN domain stops.
- For $k=2\bmod7$, exactly six maps are fixed. All others have period two.
- For $k=3,5\bmod7$, exactly six maps have period three. All others have period six.
- For $k=4,6\bmod7$, every map has period six.

For example take $k=7$, $s=1$ and let $g$ be a root of the primitive polynomial $X^{21}+X^2+1$. Start with $x^3+g^{127}x^{32896}$. Two applications multiply the two coefficients by reciprocal seventh roots. Seven such pairs of steps bring the coefficients back. The verifier prints `21 bits, exponents = (3, 32896), first return = 14`.

Every input here is a non-Gold quadratic APN map. Its extended affine (EA) class contains a self-adjoint representative exactly when $k=2\bmod7$. For every $k$ except $1\bmod7$ the family provides examples for Open Problem 5.10. The assertion is confined to the stated norm-one parameter classes.

## Why these are the allowed exponents

The image of $t\mapsto t^{e-d}$ on $K^\times$ is $U^7$. Indeed, modulo $M$,

$$
e-d=(q^i-1)(1+2^s(1+q^i)).
$$

Dividing the first factor by $q-1$ gives 1 or $q+1$, both prime to $S$. Multiplying the second factor by $q^i$ modulo $S$ gives $q^i-2^s$. Since $ik-s$ is divisible by three and prime to $k$, its gcd with $3k$ is three. Thus $\gcd(q^i-2^s,M)=7$. We have $7\mid S$ and $7\nmid(q-1)$, so $\gcd(e-d,M)=7(q-1)$. This also shows that $r\mapsto r^{M/7}$ has kernel $U^7$ on $U$.

[Bierbrauer, Theorem 1](https://doi.org/10.1007/s10623-008-9227-1) gives the positive coefficient condition. We derive it here from the generator case by scaling.

Every nontrivial coset of $U^7$ in $U$ contains a generator of $U$. Relative to any generator, prescribe its exponent modulo seven and prescribe one modulo every other prime divisor of $S$. The Chinese remainder theorem gives an exponent coprime to $S$. BCL Corollary 3 gives the APN property for this generator, by almost bentness in odd dimension. Corollary 4 gives inequivalence to Gold maps. Replacing the input by $tx$ and dividing the output by $t^d$ multiplies the ratio by $t^{e-d}$. Output scaling now covers every map in our statement.

For a quadratic APN map $F$, let $m_u(v)$ count the binary linear planes contained in the hyperplane $T(ux)=0$ whose four $F$-values sum to $v$. The adjoint is zero at zero and satisfies $T(v\varepsilon_F(u))=1+m_u(v)\bmod2$ for nonzero $u,v$. Reindexing the planes gives

$$
\varepsilon_{BFA+L}=B^{-T}\varepsilon_F A^{-T}
$$

for invertible binary-linear $A,B$ and affine $L$, with transposes taken in the trace pairing. An input translation for a quadratic map only adds affine terms. Multiplication by a field scalar is self-transpose. We therefore work first with $a=1$ and $b=r$. [Definition 5.1, Lemma 5.2, Theorem 5.5 and Proposition 5.11](https://arxiv.org/html/2608.23888v2#S5)

Write $P(x)$ for the trace normal of the polar derivative image of $F$ at $x\ne0$, with $P(0)=0$. The Walsh difference in Lemma 5.2 gives the bit $T(v\varepsilon_F(u))$ as half the number of $x$ with $T(vP(x))=T(ux)=1$, reduced modulo two. Indeed the difference is four times that number minus $2^n$ when $u\ne0$. At zero the half-count identity is immediate. Expanding the xor of two integer bits as their sum minus twice their product gives

$$
\varepsilon_F(u+w)+\varepsilon_F(u)+\varepsilon_F(w)
=\sum_{x\in K} P(x)T(ux)T(wx).
$$

This expression is bilinear, so the adjoint has binary degree at most two. Its reduced polynomial uses only exponents of binary weight one or two, by writing binary linear forms as linearized polynomials. For $t^{e-d}=1$ the scaling law above gives $\varepsilon_F(tx)=t^d\varepsilon_F(x)$. Polynomial uniqueness forces each exponent to be $d$ modulo $7(q-1)$. Reducing modulo $q-1$ first, at most two powers of two between 1 and $q/2$ have sum congruent to $1+2^{s\bmod k}$. The target is odd, at least three and less than $q-1$, and the sum is at most $q$. Thus both bits are required, at positions congruent to $0,s$ modulo $k$.

Write the candidate as $q^u+2^s q^v$ modulo $M$, for $u,v$ between 0 and 2. Put $D_j=(q^j-1)/(q-1)$. We require $D_u+2^sD_v=0\bmod7$. The triple of $D_j$ is $(0,1,3)$ or $(0,1,5)$ modulo seven according as $k$ is one or two modulo three. Substitution of $2^s=2,4\bmod7$ gives just $(0,0)$ and $(i,3-i)$ in each case. This rules out all other terms, including any linear part.

## Computing the coefficients

Use the $n$ conjugate coordinates $X_j=x^{2^{sj}}$ with subscripts modulo $n$. Write $L=k$ if $k=1\bmod3$ and $L=2k$ otherwise. Then $sL=ik\bmod n$ and $L=1\bmod3$. Output coordinate $j$ is

$$
X_j X_{j+1}+r^{2^{sj}}X_{j+L} X_{j+2L+1}.
$$

View the two monomials as undirected edges of color $j$. Call them standard and twisted respectively, with weights 1 and $r^{2^{sj}}$. We need the weight sums of connected cycles choosing one edge per color, separated according to the choice at color zero.

To justify this rule, let $J$ be the Jacobian of the conjugate forms. At a field direction $x$ it is the polar derivative in conjugate coordinates. The coordinate change from a binary basis is invertible by the Moore determinant criterion, since the $s$-step Frobenius generates the Galois group. It acts on both sides of the derivative by similarity. For $x\ne0$, the binary matrix has rank $n-1$, since a polar kernel has size two by APN. Its adjugate is the outer product of the direction and its nonzero left normal, with scalar one over the binary field. In conjugate coordinates the normal row consists of the conjugates of $P(x)$ since the dot product of conjugate vectors is the trace pairing.

Multiply each column $v$ of the polynomial matrix by $X_v$, delete row zero and column $a$, and expand the minor by rows. Each edge contributes its weight times the product of its two variables times its incidence row. The reduced incidence determinant vanishes on a cycle and equals one on a spanning tree by deleting leaves. Cancelling the product of the retained column factors in the polynomial ring gives the original cofactor as

$$
X_a\sum_D w(D)\prod_v X_v^{\deg_D(v)-1},
$$

where $D$ ranges over trees using every color except zero once and $w(D)$ is the product of their weights. Comparison with the adjugate at nonzero inputs identifies the sum with $P(x)$. At zero both sides vanish.

In the polar sum above, a product of fewer than $n$ binary linear forms sums to zero. A repeated conjugate variable reduces the degree, because its square is another conjugate. The product of all $n$ distinct conjugates sums to one. Its squarefree coefficient in binary coordinates is the determinant of the conjugate basis matrix, nonzero and fixed by the generating Frobenius permuting its rows. Hence only trees of maximum degree two contribute. Such a tree is a spanning path, and the two trace factors supply its leaves. The two orders of the leaves give the two distinct terms in the polar of a single quadratic monomial.

For each of the two permitted monomials, close the path by the corresponding color-zero edge. This is a bijection with cycles containing that edge. The coefficient of $x^d$ is the total weight for a standard edge at zero. The coefficient of $x^e$ is the total weight for a twisted edge at zero divided by $r$, the weight used in closing the path.

## Counting the cycles

Let $t_j$ equal 1 for a twisted choice and 0 for a standard choice. Counting incidences at vertex $j$ in ordinary integers, degree two is equivalent to

$$
t_j-t_{j-L}=t_{j+L-1}-t_{j-1}.
$$

The difference $t_j-t_{j+L-1}$ is therefore constant on each three-element layer modulo $k$. A layer with all bits equal forces the same property on the preceding layer. Otherwise every layer is mixed, the constant difference must be zero, and $\gcd(L-1,3k)=3$ forces the bits to depend only on $j\bmod3$.

With constant layers there is one incoming and one outgoing edge per vertex. Traversing $k$ layers advances the index by $k+hL$ where $h$ counts twisted layers. Connectivity requires a nonzero shift on the three-element fiber. This excludes $h=2\bmod3$ if $k=1\bmod3$ and $h=1\bmod3$ otherwise. All three twists in one layer contribute product one by $r^S=1$. Fixing the choice at zero, the remaining layer counts by size modulo three have parity given by $(1+Y)^{k-1}$ modulo $Y^3-1$ over the binary field. Since $(1+Y)^3=Y+Y^2$ is idempotent there, the polynomial is $Y+Y^2$ or $1+Y$, respectively. In each case exactly one odd contribution survives for either choice at zero.

Every mixed pattern is connected. If one residue is twisted, rotate it to zero. From a vertex $x=1\bmod3$ two standard edges forward and one twisted edge backward reach $x+1-L$. If two residues are twisted, rotate the sole standard residue to zero. From $x=0\bmod3$ two twisted edges forward and one standard edge backward reach $x+2L+1$. Both three-step walks visit all three residues. The strides $(1-L)/3$ and $(2L+1)/3$ are prime to $k$, since the numerators are $1\bmod k$ and $3\nmid k$. Thus each walk covers all vertices.

The weights for twisting whole residue classes modulo three are $z,z^2,z^4$, with the last two possibly interchanged. Indeed multiplication by $s$ permutes the Frobenius positions and the exponent sum on residue zero is $1+8+\cdots+8^{k-1}=M/7$. Including the constant layers gives the two sums

$$
A=1+z^2+z^4+z^6=\frac{1}{1+z},\qquad
B=1+z+z^3+z^5=\frac{z}{1+z}.
$$

The equalities follow by multiplying by $1+z$ and using the order-seven relation. For normalized input the coefficients are $A,B/r$. Output scaling by $a$ gives the formula asserted at the start.

## Periods and the EA obstruction

The coefficient update is $(a,b)\mapsto(A/a,B/b)$ and the new ratio is $z/r$. The seven-element subgroup lies in $U$. Since $M=8^k-1$ gives $M/7=k\bmod7$, the new value of the parameter is $z^{k-1}$. When it is one the new ratio is in $U^7$ and scalar rescaling reduces it to one. The resulting map $x^d+x^e$ vanishes on the entire subfield of order $q$, so a nonzero subfield direction gives at least $q$ solutions to a single derivative equation.

In the remaining cases put $f=k-1\bmod7$. For $f=-1$ the second step multiplies the pair by $(z,z^{-1})$ because inversion of $z$ exchanges $A$ and $B$. This proves exact period fourteen. For $f=1$ the step is an involution. Each parameter has one fixed pair, obtained from $a^2=A$ and $b^2=B$. The ratio is the square root of $z$ and its parameter is $z$ since $k=2\bmod7$.

For $f=2,4$ the parameter has order three under iteration. Three steps send $(a,b)$ to $(C/a,D/b)$ with $C,D$ nonzero in the eight-element field. This action squares to the identity. Its unique fixed pair lies in the required parameter class. Indeed it sends $r$ to $(D/C)/r$ in that same class, so $(D/C)^{M/7}=z^2$. The square root of $D/C$ lies in the class of $z$. Thus one pair per parameter has period three and all remaining pairs have period six.

For $f=3,5$ the parameter has period six. The three even iterates of $z$ form its Frobenius orbit, and the three odd iterates form a second orbit. Products of the corresponding three $A$ values or three $B$ values are norms to the binary field and hence are one. The alternating products in the sixth iterate cancel. This proves the exact periods.

Finally, if an EA representative $G=BFA+L$ is fixed, its adjoint is APN, as is the adjoint of $F$ by covariance. Applying covariance twice shows that $\varepsilon_F^2-F$ must be affine, where the superscript denotes iteration of adjunction. Two different polynomials on our support have a nonzero quadratic difference by uniqueness of the reduced polynomial. Thus periods exceeding two rule out every fixed EA representative. When $k=2\bmod7$, input and output scalings reach the fixed pair in each parameter class, proving sufficiency.

## Verification

Run `python check.py` here. The verifier checks all 42 parameter transitions. In twelve bits it counts 698,027 planes in each of two hyperplanes per test map, comparing the resulting adjoint coefficients with the formula for the norm-one representatives. Two additional twelve-bit examples from the wider Edel–Kyureghyan–Pott family serve as controls. In fifteen bits it checks all 32,767 derivative directions and 121 interpolation points per test. The interpolation points are zero, the binary basis and all pairwise sums. They determine a quadratic map. [Twelve-bit binomials, Theorem 3](https://arxiv.org/pdf/math/0506420#page=7)

Run `lake build` at the repository root for the accompanying Lean certificates. Lean checks the logarithm table in the eight-element field, the coefficient updates on arbitrary units, the two-, six- and fourteen-step returns, and the exclusion of earlier returns in the fourteen-step case. It verifies the derivative obstruction for the cubic input exponent under the explicit scaling hypothesis. The cycle count, the parameter law, the short-orbit counts and the EA conclusion use the written proof. The full theorem is not lean checked yet.
