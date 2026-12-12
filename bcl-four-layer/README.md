STATUS: PROVED

# A thirty-step adjoint cycle and the norm-one APN criterion

In dimension 60, choose a generator $g$ of the multiplicative group of the binary field. Start with

$$
x^3+g^{32767}x^{2^{45}+2^{16}}.
$$

Each step replaces the function by its exclude parity adjoint for the absolute trace pairing. The first return is at step 30. The coefficient ratio alternates between two classes, and every pair of steps multiplies the first coefficient by an element of order fifteen.

This example belongs to the construction of Lilya Budaghyan, Claude Carlet and Gregor Leander. We determine its adjoint, the exact periods, and which norm-one coefficients give an almost perfect nonlinear (APN) map. Claude Carlet and Darrion Thornburgh introduced the adjoint in Definition 5.1 of arXiv:2608.23888v2. Their Open Problems 5.10 and 5.18 concern the APN property of the adjoint and self-adjoint representatives. Theorem 5.9 gives the connection to their condition on codimension-two subspaces. [Original questions](https://arxiv.org/html/2608.23888v2#S5) · [BCL, ePrint 2006/428, Theorem 1](https://opencryptology.org/2006/428.pdf#page=5) · [Published construction](https://doi.org/10.1109/TIT.2008.928275)

## Theorem

Take odd $k\ge3$, $n=4k$, $1\le s<n$ with $\gcd(s,n)=1$, $q=2^k$, $h=2^s$, $M=q^4-1$, $i=sk\bmod4$, and

$$
d=1+h,\qquad e=q^i+hq^{4-i}.
$$

Use Frobenius positions modulo $n$. Let $K=\mathbb F_{q^4}$ and let $U$ be its norm-one subgroup over $\mathbb F_q$, of order $S=(q+1)(q^2+1)$. For $a,b$ nonzero in $K$ with $r=b/a$ in $U$, put $z=r^{M/15}$. The binomial $F(x)=ax^d+bx^e$ is APN exactly when $z$ has order fifteen. Thus $8S/15$ ratios work. Each resulting APN function is inequivalent to a Gold function even under CCZ equivalence.

For those functions let $T$ denote absolute trace on the sixteen-element field. Then

$$
A=T(z)+z+z^{-1},\qquad B=T(z^{-1})+z+z^{-1},\qquad
\varepsilon_F(x)=\frac{A}{a}x^d+\frac{B}{b}x^e.
$$

Put $f=2k-1\bmod15$. If $\gcd(f,15)>1$, the first adjoint fails to be APN. Otherwise it remains APN at every step, and the following list is exhaustive at fixed $k,s$.

- For $f=1$, eight coefficient pairs are fixed. Every other pair has exact period two.
- For $f=4$, all have exact period ten.
- For $f=2,7,8,13$, all have exact period twelve.
- For $f=11,14$, all have exact period thirty.

An extended affine equivalence class of these inputs contains a self-adjoint representative precisely when $f=1$. Each case occurs in infinitely many dimensions, since odd $k$ in any specified residue class modulo fifteen recur with step thirty. Only norm-one ratios are covered.

## Scalar equivalence and the APN criterion

Normalize by dividing the output by $a$. Replacing $x$ by $cx$ and dividing by $c^d$ takes $r$ to $rc^{e-d}$. The image of the power $e-d$ on $K^\times$ is exactly $U^{15}$. Indeed, modulo $M$,

$$
e-d=(q^i-1)(1-hq^{4-i}).
$$

The factor $(q^i-1)/(q-1)$ is prime to $S$, by $\gcd(i,4)=1$ and $\gcd(q^i-1,M)=q-1$. Multiplying the second factor by $q^i$ gives $q^i-h$ modulo $M$. We have $\gcd(ik-s,4k)=4$, since $ik=s\bmod4$ and $\gcd(s,k)=1$. Hence $\gcd(q^i-h,M)=15$. As $15$ divides $S$ and is prime to $q-1$, this gives $\gcd(e-d,M)=15(q-1)$. On $U$ the map $r\mapsto r^{M/15}$ has image of order fifteen and kernel $U^{15}$.

[Bierbrauer, Theorem 1](https://doi.org/10.1007/s10623-008-9227-1) gives the positive coefficient condition. We derive it here from the generator case by scaling.

Each class with $z$ of order fifteen contains a generator of $U$. Relative to any generator, the index of the class is a unit modulo fifteen. Prescribe this index modulo fifteen and one modulo every other prime dividing $S$. The Chinese remainder theorem gives an exponent prime to $S$. Now apply BCL Theorem 1 to the resulting generator and use scalar equivalence. Their inequivalence to Gold also transfers by these scalings. [Theorem 1 and Propositions 1–3](https://opencryptology.org/2006/428.pdf#page=5)

If $z=1$ take $r=1$. Then $F$ vanishes on the subfield of size $q$, giving more than two solutions of a single derivative equation. We next construct a failing representative for each of the remaining two possible orders $\ell=3,5$. Squaring the ratio is Frobenius conjugation. It runs through all primitive roots of either order in the quotient, so one representative per order suffices.

Choose $\lambda$ of order $\ell$ in $\mathbb F_{16}$ and $P$ there with $P^{h-1}=\lambda$. This is possible since $\gcd(s,4)=1$. For $v=Pu$ with $u$ in $\mathbb F_q^\times$, the value $t=u^{h-1}$ runs through all of $\mathbb F_q^\times$. The $q^i$ and $hq^{4-i}$ powers on $P$ are respectively its $h$-th power and itself. Thus the polar derivative in direction one vanishes at $v$ for

$$
r=\frac{v+v^h}{v^{q^i}+v^{hq^{4-i}}}=\frac{1+t\lambda}{\lambda+t}.
$$

Neither factor vanishes since $\lambda$ lies outside $\mathbb F_q$. Also $P$ is outside $\mathbb F_q$, so $0,1,v,1+v$ are four distinct kernel elements.

For $\ell=3$, $\lambda^q=\lambda^{-1}$ gives $r^{q+1}=1$. For $\ell=5$, $\lambda^{q^2}=\lambda^{-1}$ gives $r^{q^2+1}=1$. These subgroups of $U$ have images of order three and five respectively under the map to $z$. Indeed their indices in $U$ are $q^2+1$ and $q+1$, with respective gcds five and three with fifteen. Thus it suffices to find a ratio whose power $D=(q+1)/3$ or $D=(q^2+1)/5$ respectively differs from one.

Write $D=Cq+E$ with $0<E<q$. For order three we have $C=0$, $E=(q+1)/3$. For order five let $j=q\bmod5$ in $\{2,3\}$, giving $C=(q-j)/5$ and $E=(jq+1)/5$. In both cases $C+E<q-1$ for $q\ge8$. If all ratios had $r^D=1$, the polynomial

$$
(1+X\lambda^q)^C(1+X\lambda)^E-(\lambda^q+X)^C(\lambda+X)^E
$$

would vanish on $\mathbb F_q^\times$ by $t^q=t$. Yet its degree is less than $q-1$ and it is nonzero at $X=\lambda^{-1}$. Indeed the first product vanishes, the factor $\lambda+X$ is nonzero, and if $C>0$ then $q$ is neither $-1$ nor $1$ modulo five. This proves the required exclusions. The lower bound on $k$ matters. For $k=1$ the two powers coincide and any normalized coefficient other than one gives a scalar Gold function.

## Why the adjoint has only two terms

Write the trace pairing on $K$ as $\langle x,y\rangle$. For a quadratic APN function let $P(x)$ now denote the nonzero trace normal to its polar derivative image in direction $x\ne0$, with $P(0)=0$. The binary image has codimension one since its kernel is exactly $\{0,x\}$. By the Walsh difference formula of Carlet and Thornburgh, the bit $\langle v,\varepsilon_F(u)\rangle$ is the parity of half the number of $x$ with $\langle u,x\rangle=\langle v,P(x)\rangle=1$. For $u\ne0$ this follows because the Walsh difference is four times that count minus $2^n$, and at zero both expressions vanish. Polarizing in $u$ by the integer xor identity gives

$$
\varepsilon_F(u+w)+\varepsilon_F(u)+\varepsilon_F(w)
=\sum_x P(x)\langle u,x\rangle\langle w,x\rangle.
$$

The sum is bilinear. Thus only binary weights one and two can occur in the reduced polynomial of the adjoint, using linearized polynomials for binary linear forms. The defining plane counts also give the covariance

$$
\varepsilon_{V F W+H}=V^{-T}\varepsilon_F W^{-T}
$$

for invertible binary linear $V,W$ and affine $H$. An input translation for quadratic $F$ changes only affine terms. [Definition 5.1, Lemma 5.2 and Proposition 5.11](https://arxiv.org/html/2608.23888v2#S5)

Since scalars are self-transpose, the symmetry $F(cx)=c^dF(x)$ for $c^{e-d}=1$ is inherited by the adjoint. Thus every exponent must be $d$ modulo $15(q-1)$. Modulo $q-1$ we need one or two powers of two, at most $q/2$ each, to sum to $1+2^{s\bmod k}$. This target is odd, between three and $q-2$, while the sum is at most $q$. Both bits are forced. Therefore the exponent is $q^u+hq^v$ modulo $M$, with $0\le u,v<4$. Put $D_j=(q^j-1)/(q-1)$. Substitution of $q,h\in\{2,8\}\bmod15$ into $D_u+hD_v=0\bmod15$ leaves just $(0,0)$ and $(i,4-i)$. In detail, the four $D_j$ are $(0,1,3,7)$ for $q=2\bmod15$ and $(0,1,9,13)$ for $q=8\bmod15$. Equal residues of $q,h$ give $i=1$ and unequal residues give $i=3$.

## Computing the coefficients by closing spanning paths

In conjugate coordinates $X_j=x^{2^{sj}}$, use indices modulo $4k$ and $L=(k\bmod4)k$. Then $sL=ik\bmod4k$, and the normalized output in coordinate $j$ is

$$
X_jX_{j+1}+r^{2^{sj}}X_{j+L}X_{j-L+1}.
$$

Each row offers two undirected edges of color $j$, standard with weight one or twisted with weight $r^{2^{sj}}$. We show that summing the weights of spanning cycles with one edge per color gives the two desired coefficients, separated by the choice at zero and divided by the weight of that edge.

The Jacobian of the displayed forms represents the polar derivative. The conjugate basis matrix is invertible by the Moore determinant criterion since $\gcd(s,n)=1$. In a binary basis the derivative has adjugate equal to the direction column times the nonzero normal row, as the only nonzero binary scalar is one. Similarity carries this to the conjugate coordinates, in which the row consists of the conjugates of $P(x)$ since the trace pairing is their dot product.

Scale column $v$ by $X_v$ and delete row zero and column $a$. Each row becomes a weighted incidence row with an extra factor equal to the product of the endpoint variables. In the determinant expansion a cycle gives a dependence of incidence rows. A spanning tree gives reduced determinant one by leaf deletion. Cancelling the retained column factors in the polynomial ring gives the unscaled cofactor

$$
X_a\sum_D w(D)\prod_v X_v^{\deg_D(v)-1},
$$

where $D$ ranges over spanning trees with one edge of every color other than zero. Comparison at nonzero inputs identifies the sum with $P(x)$, and at zero both vanish. In the polar formula, each term including the two trace factors has degree $n$ in conjugates. A repeated variable reduces the degree since its square is another conjugate. Any product of fewer than $n$ binary linear forms sums to zero over the binary space by coordinate expansion. The product of all distinct conjugates sums to one since it is the norm, equal to one on each nonzero input. Thus precisely spanning paths can contribute, with the two trace factors supplying the leaves in both orders. These orders give the polarization of the monomial on the two leaves. Closing the path with a specified edge of color zero is a bijection onto the spanning cycles using that edge. Division by the closing weight recovers the path weight. Linear terms have already been excluded.

## Counting the cycles

Let $t_j$ be the indicator of a twisted choice. Degree two at each vertex in ordinary integer arithmetic is equivalent to

$$
t_j-t_{j-L}=t_{j+L-1}-t_{j-1}.
$$

So $t_j-t_{j+L-1}$ is constant on each layer modulo $k$. If some layer is constant then the preceding layer is too and this propagates around all layers. Otherwise all differences must vanish and $\gcd(L-1,4k)=4$ forces dependence only on $j\bmod4$.

For constant layers every vertex has one outgoing edge toward the next layer. After $k$ edges with $p$ twisted layers the displacement is $k-2pL$. Its quotient by $k$ is odd, so the walk visits all four vertices of the initial layer and the graph is connected. Each twisted layer has weight $r^S=1$. With the choice at zero prescribed, the $2^{k-1}$ patterns give total weight zero in characteristic two.

In a nonconstant pattern modulo four, let $p$ be the number of twisted residues. Since $L=1\bmod4$, from each vertex of residue $c$ the edge toward residue $c+1$ advances by one if $t_c=0$, and by $2L-1$ if $t_c=1$ using the twisted edge backwards. Four steps advance by $4+2p(L-1)$. After division by four the stride on the $k$ points of a residue class is prime to $k$ exactly when $\gcd(2-p,k)=1$. Hence precisely $p=1,3$ give connected graphs.

The four products for twisting one residue each are $z,z^2,z^4,z^8$, since the Frobenius indices in a residue give a geometric series of ratio sixteen, with residue zero contributing $r^{M/15}$. Excluding zero from the twisted residues gives $z^2+z^4+z^8+z^{14}=A$. Including it gives $z+z^7+z^{11}+z^{13}=B$. The closing weights are one and $r$. Undoing the initial output scaling yields the asserted coefficients $A/a,B/b$.

## Exact periods and self-adjoint representatives

Use a primitive root $g$ with $g^4=g+1$ in the field of size sixteen. At $z=g$ and $g^7$ the discrete logarithms of $(A,B)$ are respectively $(7,9)$ and $(12,11)$, by substitution. Squaring covers the two Frobenius orbits, so $B/A=z^2$ for every primitive $z$. The new ratio is $z^2/r$ in $U$, and $M/15=1+16+\cdots+16^{k-1}=k\bmod15$. Hence the new parameter is $z^f$. The APN criterion proves the nonunit cases.

For $f=1$ the coefficient update is an involution. Its unique fixed pair per parameter solves $a^2=A$, $b^2=B$. The ratio is $z$, in the required class since $k=1\bmod15$.

For other units, start at $z=g$. After the first return of the parameter, the two coefficients are multiplied by $g^x,g^y$. The following values are obtained by starting at $(x,y)=(0,0)$ and replacing the pair by $(\log_g A-x,\log_g B-y)$ modulo fifteen at each step, using the current parameter before raising it to $f$.

- For $f=4,11,14$ the parameter returns after two steps. The shifts are respectively $(6,12),(14,4),(2,13)$ of joint orders $5,15,15$.
- For $f=2,7,8,13$ it returns after four steps. The shifts are respectively $(5,0),(10,10),(5,0),(10,10)$, all of joint order three.

These return lengths are even, so the multiplier is independent of the initial coefficients and repeats unchanged at every return. An earlier return of the function would force the same coefficients by distinct reduced exponents, hence also the same parameter. Thus the exact period is the phase length times the joint order. Squaring doubles both shifts. Replacing the starting parameter with its inverse exchanges $A,B$ throughout and swaps the shifts. Together these operations cover all eight starting parameters. At $k=15,s=1$ a generator of $K^\times$ raised to $q-1$ generates $U$, and $f=14$, proving the opening example.

Finally, if an EA representative is fixed, covariance ensures that the original adjoint is APN. Applying covariance twice forces the second adjoint to differ from $F$ by an affine map only. Any nonzero difference on the two distinct quadratic exponents has degree two. Thus the period must divide two. When $f=1$, the scalings within a coefficient class reach its unique fixed pair, giving the converse.

## Reproducing the calculations

Run `python check.py` in this folder with Python 3.10 or later. The verifier uses only the standard library. It computes the fifteen residue transitions for all eight possible starting classes, the two support exponents and the minimal returns. In twelve bits it computes every derivative direction of each passing representative and finds a deficient rank for each failing one. It then evaluates the adjoint by the Walsh congruence on every input of every passing representative. The output includes the following lines.

```text
f=14 phase return=2 log shifts=(2,13) period=30
phase transitions checked = 120, possible exact periods = 1, 2, 10, 12, 30
s=1, exponents=(3,528), APN ratios = 312 of 585
12 bits, 60 classes, 32 APN, 131072 adjoint evaluations, 0 APN adjoints
```

Here the 60 cases are the fifteen coefficient classes for each of four steps $s$. Different steps may describe equivalent functions. The period-thirty example uses the theorem, with no enumeration of a field of size $2^{60}$.

Run `lake build` from the repository root. Lean checks the field coefficient formulas at primitive parameters, the quotient $B/A$, the symbolic coefficient updates, the stated returns and the exclusion of earlier returns for $f\ne1$ a unit. It also checks that nonunits leave the primitive classes. The APN criterion, the derivation of the adjoint by counting paths, the fixed-point count and the EA conclusion are written proofs. For the full theorem the status is exact check, not lean checked yet.
