STATUS: PROVED

# Self-adjoint Taniguchi maps

Claude Carlet and Darrion Thornburgh ask for new examples of quadratic APN maps that equal their exclude parity adjoint. This holds for an infinite family of Hiroaki Taniguchi's maps. The smallest dimension in the theorem is ten, where it gives two examples in different CCZ equivalence classes from one another and from every Gold function. [Open Problem 5.18 and Proposition 5.17, arXiv:2608.23888v2](https://arxiv.org/html/2608.23888v2#S5.SS2) · [Taniguchi's APN family](https://doi.org/10.1007/s10623-018-00598-2)

Let $K=\mathbb F_{2^m}$ with $m\ge5$, $3\nmid m$, $1\le k<m$, $\gcd(k,m)=1$, and $h=2^k$. Write $T$ for the absolute trace on $K$. Use the pairing $\langle (u,v),(x,y)\rangle=T(ux+vy)$ on $K^2$. Put

$$
F_h(x,y)=(x^{h+1}+xy^h+y^{h+1}, xy^{h^2}).
$$

If $m\equiv2\pmod3$, then $\varepsilon_{F_h}=F_h$. Varying $k$ gives exactly $\varphi(m)/2$ non-Gold CCZ equivalence classes in binary dimension $2m$. If $m\equiv1\pmod3$, the adjoint in these same coordinates is

$$
\varepsilon_{F_h}(x,y)=(xy^h, x^{h^2+1}+xy^{h^2}+y^{h^2+1}).
$$

For example, let $m=5$ and $t^5=t^2+1$. At $(1,t)$ the two ten-bit maps and their respective adjoints take the values $(1+t^2+t^3,t^4)$ for $h=2$ and $(t^2+t^4,1+t+t^3+t^4)$ for $h=4$.

The same family gives non-Gold examples for Carlet and Thornburgh's Open Problem 5.10. Their Theorem 5.9 states that the adjoint is APN if and only if the ortho-derivative sums to a nonzero vector on every affine subspace of codimension two. For $m\equiv2\pmod3$, the adjoint equals the APN map $F_h$, so the stated sum is nonzero on every such subspace of $K^2$. [Theorem 5.9 and Open Problem 5.10](https://arxiv.org/html/2608.23888v2#S5)

Run the command below from this folder with Python 3.10 or newer. The standard-library verifier checks both ten-bit cases directly from the original definition and enumerates the paths used in the general proof for $5\le m\le10$. The infinite theorem uses the written proof below and is not lean checked yet.

~~~sh
python check.py
~~~

Run the following from the repository root to verify the accompanying Lean certificates.

~~~sh
lake build
~~~

Lean checks both ten-bit field formulas and trace pairings, the inverse bases for the derivative images, both complete plane-polynomial coefficient matrices, and the general interpolation and fiber-counting lemmas. The interpretation of the packed coefficient computation as the defining plane count has a written proof and independent direct Python verification. The argument for arbitrary $m$ is given below.

The direct finite check prints the following. The integer labels give coefficients in the polynomial basis $1,t,t^2,t^3,t^4$, starting with the constant term.

~~~text
h = 2, APN directions = 1023, orbit representatives = 33
planes counted = 1433355, nonzero-label parity checks = 33759, normals covered = 1023
F(1,t) = adjoint(1,t) = (13, 16) in polynomial-basis integer labels
h = 4, APN directions = 1023, orbit representatives = 33
planes counted = 1433355, nonzero-label parity checks = 33759, normals covered = 1023
F(1,t) = adjoint(1,t) = (20, 27) in polynomial-basis integer labels
~~~

## Definition and APN property

For $u,v\ne0$, count the binary two-dimensional subspaces $E$ of $u^\perp$ for which $\sum_{x\in E}F(x)=v$ and denote their number by $m_u(v)$. The exclude parity adjoint is determined by $\langle v,\varepsilon_F(u)\rangle=1+m_u(v)$ in $\mathbb F_2$, with $\varepsilon_F(0)=0$. A trace-orthonormal basis of $K$ identifies our pairing with the ordinary binary dot product in the question. For the finite examples the verifier uses the basis with polynomial labels $(3,5,17,12,26)$ and checks each of its 25 pairings. [Carlet–Thornburgh, Definition 5.1](https://arxiv.org/html/2608.23888v2#S5)

The displayed polynomials are quadratic in binary coordinates. They are the $d=1$ members of the Taniguchi family in Table 2.1 of Göloğlu and Kölsch. Its APN criterion requires $X^{h+1}+X+1$ to have no field root. A root $z$ is nonzero and satisfies $z^h=1+1/z$. The right side is a fractional linear transformation of order three over $\mathbb F_2$, so commuting it with Frobenius gives $z^{h^3}=z$. Thus $z\in\mathbb F_{2^{\gcd(3k,m)}}=\mathbb F_2$, where neither element is a root. [Göloğlu–Kölsch, Table 2.1](https://arxiv.org/pdf/2111.04197#page=5)

## The equivalence classes

Kaspers and Zhou write their $\alpha=\beta=1$ Taniguchi map as $(a^{h^2(h+1)}+a^{h^2}b^h+b^{h+1},ab)$. Substitute $a=x^{1/h^2}$, using the inverse Frobenius, and $b=y$. Raise the second output to the $h^2$ power. These binary-linear bijections give exactly the displayed $F_h$. Their Proposition 4.4(c) identifies $k$ and $m-k$ up to linear equivalence. Their Theorem 4.5 distinguishes all the coprime $k$ strictly between 0 and $m/2$ in the CCZ sense. Thus the number of CCZ classes is $\varphi(m)/2$. Göloğlu and Kölsch's Theorem 6.1 separates each of these Taniguchi classes from every Gold class. Its conditions $m>2$, $m\ne6$ and $(h,m)\ne(2,4)$ hold throughout our parameter range. The fixed-point equation is proved in the stated coordinates. [Kaspers–Zhou, Proposition 4.4 and Theorem 4.5](https://arxiv.org/pdf/2004.11896#page=13) · [Göloğlu–Kölsch, Theorem 6.1](https://arxiv.org/pdf/2111.04197#page=17)

## Computing the polar form by spanning trees

Write $n=2m$. Index $X_i=x^{h^i}$ and $Y_i=y^{h^i}$ cyclically for $i\bmod m$. Taking Frobenius coordinates in the output gives the $n$ forms

$$
Z_i=X_iX_{i+1}+X_iY_{i+1}+Y_iY_{i+1},\qquad
W_i=X_iY_{i+2}.
$$

Make a graph with $n$ vertices named by the variables. Each monomial is an edge, colored by its output form. For any output color $c$, the coordinate of the derivative normal $P=\pi_F$ indexed by $c$ is the following homogeneous polynomial evaluated at the Frobenius coordinates:

$$
P_c=\sum_{\mathcal T}\prod_v X_v^{\deg_{\mathcal T}(v)-1}.
$$

Here $X_v$ denotes the variable at either type of vertex; the sum runs over spanning trees using one edge of every color except $c$. To verify this, let $J$ be the Jacobian matrix of the displayed quadratic forms, so $J$ at direction $s$ represents the linear part of the derivative there. Multiply its columns by their variable. Each row of this new matrix is a sum of binary incidence rows of its edges, weighted by the product of their two variables. Delete row $c$ and column $a$ and expand the determinant by rows. A choice of $n-1$ edges contributes exactly when it forms a spanning tree: a cycle gives a row dependence; for a tree remove leaves successively in the incidence minor, starting away from $a$. The product of edge weights is $\prod_v X_v^{\deg(v)}$. Cancel the product of the retained column variables in the polynomial ring. The resulting cofactor equals $X_a P_c$, as a polynomial identity even when some coordinates of the evaluation are zero.

For clarity about normalization, choose the same binary field basis for inputs and outputs, with both factors ordered alike. If $A$ sends binary coordinates to the conjugate coordinates, $J$ at an actual direction is $A J_{\rm bin} A^{-1}$. The two agree on all binary vectors by polarization, and such vectors span after scalar extension. The rank of $J_{\rm bin}$ is $n-1$ away from zero. Its adjugate equals the column of the direction times the row of the unique nonzero binary derivative normal: the possible nonzero scalar is one in $\mathbb F_2$. Under similarity the right column becomes the conjugate coordinates of the direction and the row becomes the conjugate coordinates of the trace normal, because $T(bx)=\sum_i b^{h^i}x^{h^i}$. At least one coordinate of the direction is nonzero, so cancellation in that cofactor identifies the displayed tree polynomial with the actual normal. At zero the homogeneous polynomial vanishes.

For a fixed binary output label $b$, write $f_b(s)=\langle b,P(s)\rangle\in\{0,1\}$. By the source Walsh identity, the bit $\langle b,\varepsilon(u)\rangle$ equals $\tfrac12\sum_s f_b(s)\langle u,s\rangle$ modulo two. Indeed the Walsh difference $W_P(u,b)-W_P(0,b)$ at $u\ne0$ is $-2^n+4\sum_s f_b(s)\langle u,s\rangle$. Dividing by eight gives the asserted parity, since $n\ge10$. At $u=0$ both sides vanish. Replacing $u$ by $u+v$ and expanding the xor of two bits as their integer sum minus twice their product gives the vector identity below. [Carlet–Thornburgh, proof of Lemma 5.2](https://arxiv.org/html/2608.23888v2#S5)

$$
\varepsilon(u+v)+\varepsilon(u)+\varepsilon(v)
=\sum_s P(s)\langle u,s\rangle\langle v,s\rangle .
$$

To evaluate the sum, a product of fewer than $n$ binary linear forms sums to zero on $\mathbb F_2^n$. Squares of individual conjugate variables evaluate to a different conjugate variable and therefore reduce the degree. The product of all $n$ distinct conjugate coordinates sums to one: after expanding in binary coordinates the only surviving squarefree coefficient is $\det A$, and this is one. Indeed each Moore basis matrix has nonzero determinant, and raising that determinant to $h$ cyclically permutes its rows, fixing it in characteristic two. The fixed field is $\mathbb F_2$. In a surviving term of the tree polynomial, the tree must therefore have degree at most two at every vertex. It is a spanning path. The two extra linear forms supply its two leaves. Hence the polar coefficients of $\varepsilon_c$ count, modulo two, spanning paths with the indicated leaves, using each color except $c$ once.

It remains to justify reconstruction from the polar coefficients. For $\lambda\in K^\times$, scaling the input by $\lambda$ scales the two output coordinates by $\lambda^{h+1}$ and $\lambda^{h^2+1}$. The adjoint has the same scaling law. Indeed scaling the planes in the defining count by $\lambda$ takes the hyperplane with trace normal $u$ to the one with normal $u/\lambda$, and scales its output label by the displayed diagonal action. Nondegeneracy of the trace pairing gives the claim. The polar identity makes the adjoint quadratic up to an additive map. No linearized monomial has either required weight since the two distinct bit positions in $h+1$ or $h^2+1$ cannot represent a power of two modulo $2^m-1$. The constant vanishes at zero. The only possible quadratic terms at output $Z_0$ have endpoint types $X_0X_1,Y_0X_1,X_0Y_1,Y_0Y_1$. At $W_0$ replace index 1 by 2. All other conjugate outputs follow by rotation. This also proves that we only need to count the eight listed endpoint types.

## The path counts

First put every edge of color $W_i$ in a prospective Hamiltonian cycle. These forced edges form a matching. Contract $X_i,Y_{i+2}$ to supervertex $i$. All remaining edges join consecutive supervertices around a ring. The gap from $i$ to $i+1$ admits the type $(X,X)$ of color $Z_i$, type $(Y,X)$ of color $Z_{i+1}$, and type $(Y,Y)$ of color $Z_{i+2}$, where endpoints are ordered from left to right.

Let $r_i=0$ if the right-hand port at $i$ is $X$, and $r_i=1$ if it is $Y$. The left port must be the other one. The missing edge type $X,Y$ forbids consecutive zeroes. With all $r_i=1$, the gap $i$ uses color $Z_{i+1}$. Changing an isolated bit $r_i$ to zero swaps the two colors on the adjacent gaps. All admissible changes act on disjoint pairs of gaps. Thus the cycles using each color exactly once correspond bijectively to the independent sets $I=\{i:r_i=0\}$ on the cyclic ring.

If color $Z_0$ is omitted, all matching edges remain. A contracted Hamiltonian path uses every ring gap except one, with adjacent endpoint supervertices. The endpoints $Y_0,X_1$ contract to $-2,1$, which are not adjacent for $m\ge5$, so their count is zero. For the three other endpoint pairs the path closes uniquely by the omitted edge of color $Z_0$; conversely removing that edge gives the path. For $X_0,X_1$, the counted independent sets contain 0. For $Y_0,Y_1$ they contain $-1$. For $X_0,Y_1$ neither $-1$ nor 0 is in the set. Write $f_0=0,f_1=1,f_{i+2}=f_{i+1}+f_i$. A linear string of $\ell$ positions has $f_{\ell+2}$ independent sets. The four counts in the specified order are consequently $(f_{m-1},0,f_m,f_{m-1})$.

If color $W_0$ is omitted, the supervertex at zero splits into singletons $X_0$ and $Y_2$. The coefficient of $X_0Y_2$ counts all Hamiltonian cycles before removing this edge, hence equals $f_{m-1}+f_{m+1}$. The coefficient of $Y_0X_2$ is zero. If both split vertices were internal they would both join the same two distinct neighbors $-1$ and 1, producing a cycle in a path. For endpoints $X_0,X_2$, the projected path is forced to visit $X_0,1,Y_2,-1,-2,\ldots,2$ in that order. In fact $Y_2$ must use both neighbors, leaving precisely that traversal of the line on $1,\ldots,m-1$ when the terminal vertex is 2. Starting towards $-1$ gives the other end $-2$, distinct from 2. The first three gaps must use colors $Z_0,Z_2,Z_1$, respectively: inspection of the available types forces $X,X$ first, $Y,Y$ next, then $Y,Y$ at gap $-1$. On the remaining arc the boundary right ports at 2 and $-1$ are both $Y$; the remaining choices are the independent zero positions among $3,\ldots,m-2$. They preserve the remaining colors by the same swap argument. There are $f_{m-2}$ choices. The involution $X_i\leftrightarrow Y_{2-i}$ preserves the graph and the missing color and exchanges this case with endpoints $Y_0,Y_2$. Thus the four counts here are $(f_{m-2},0,f_{m-1}+f_{m+1},f_{m-2})$.

Fibonacci residues modulo two repeat $0,1,1$. Substituting the two nonzero residue classes of $m\bmod3$ gives precisely the two adjoint formulas stated above. This counting proof is independent of evaluating the normal tables for individual fields.
