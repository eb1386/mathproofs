STATUS: PROVED

# A single Hermitian orbit for each triplicate APN class

On the Hermitian plane over the field of four elements there are 20,160 invertible binary changes of input. Exactly 360 can be completed to a self-equivalence of the map $x\mapsto xx^*$. Half are linear over the four-element field. The others conjugate its scalars. This split illustrates the general restriction below.

## Bellini’s converse

Emanuele Bellini describes ten-bit quadratic almost perfect nonlinear (APN) functions of type 64 by spaces of Hermitian matrices. In the final paragraph of §VII-A he observes that equivalent spaces give extended affine (EA) equivalent functions and leaves the converse unclear. **The converse holds.** The linear part of every EA input transformation between canonical representatives is semilinear over the four-element field. [Bellini, arXiv:2611.18358, Proposition 18 and §VII-A](https://arxiv.org/html/2611.18358v1#S7.SS1)

More generally, let $m\ge2$ and let $V,V'$ be binary subspaces of dimension $2m$ in the Hermitian $m$ by $m$ matrices over $\mathbb F_4$. Choose a binary basis $H_i$ of $V$ and form the map $F_V(x)=(x^*H_i x)_i$, where the star means conjugate transpose. Do the same for $V'$. Assume both maps are APN, so every derivative in a nonzero direction takes each value at most twice.

**Theorem.** The two maps are EA-equivalent if and only if $V'$ consists of the matrices $P^*H^\sigma P$ for $H\in V$, for one invertible matrix $P$ over $\mathbb F_4$ and one field automorphism $\sigma$. In fact the linear parts of the given EA equivalence already give linear equivalence of the canonical maps.

For $m=5$, the admissible spaces are precisely the ones in which each projective point is annihilated by a unique nonzero matrix, by Bellini’s Proposition 18. One representative per EA class therefore suffices as a starting space for his switching search up to semilinear transformations. Identifying the resulting spaces by a fingerprint is a separate issue. **Conjecture 19, the proposed completeness of the sixteen classes, remains open here.** [Bellini, §§VII-B and VII-C](https://arxiv.org/html/2611.18358v1#S7.SS2)

Using Bellini’s classification for the other prime-order types, we obtain an equivalent target for a counterexample. It would be exactly an admissible space with trivial stabilizer in the projective semilinear group. The final part of the proof explains why even a possible order-nine lift causes no exception.

## Recognition without a search over invertible matrices

For an $n$-bit quadratic APN map, $n\ge3$, let $B$ be its bilinear polar form. Solve the binary linear equations

$$B(Sx,y)+B(x,Sy)=B(x,y)$$

for the entries of $S$. The coefficient rank is always $n^2-1$. The system is consistent precisely when the input admits a nonidentity symmetry of the polar form acting trivially on output. Its two solutions are the two possible generators of the four-element scalar field. For ten bits this gives an exact type-64 test with 450 scalar equations, 100 unknowns and coefficient rank 99.

## Credit

The small kernel behind the converse is prior work. Yoshiara bounds it by three. Dempwolff and Edel identify it with the nonzero elements of a nucleus of order two or four. The proof below gives the deduction for Bellini’s question, an elementary derivation using the polar form, and the explicit linear test. [Yoshiara, Proposition 4.5](https://msp.org/iig/2008/8-1/iig-v8-n1-p08-s.pdf#page=13) · [Dempwolff and Edel, Proposition 3.9](https://www.yvesedel.de/Papers/eqdho.pdf#page=13) · [Budaghyan, Ivković and Kaleyski on triplicate functions](https://doi.org/10.1007/s12095-022-00587-2)

## Which transformations can preserve every polar value?

Let $U$ be a binary vector space of dimension $n\ge3$. The polar

$$B(x,y)=F(x+y)+F(x)+F(y)+F(0)$$

of a quadratic function is symmetric, bilinear and alternating. For $x\ne0$, the APN condition says exactly that the kernel of $B(x,\cdot)$ consists of $0,x$, since the derivatives differ from these linear maps by constants. Let $K$ consist of the invertible binary linear maps $P$ preserving $B$ with the output held fixed.

If $P\in K$ fixes a nonzero $x$, then $B(x,Py+y)=0$ for all $y$. Thus the image of $P+I$ lies in the binary line of $x$, so its kernel has dimension at least $n-1\ge2$. Another independent fixed vector puts the image in a second line. Their intersection is zero, forcing $P=I$.

Now let $P\ne I$ in $K$. Symmetry gives $B(x,P^{-1}x)=B(Px,x)=B(x,Px)$. Hence $P^{-1}x+Px$ equals zero or $x$. For nonzero $x$ the first possibility would give $P^2x=x$, making $Px+x$ fixed, hence zero, and then $x$ fixed, a contradiction. We have proved

$$P^{-1}=P+I,\qquad P^2=P+I,\qquad P^3=I.$$

Suppose another $S$ belongs to $K$ outside $I,P,P^{-1}$. The same inverse formula for $PS$ gives

$$PS+I=(S+I)(P+I),\qquad PS+SP=P+S.$$

We can replace $S$ by $S^{-1}=S+I$ as well. The left side of the second equality stays unchanged while the right side changes by $I$. This is impossible. Thus if the kernel is nontrivial it has exactly three elements.

## Recovering the field from an EA equivalence

In the Hermitian setting fix $\omega\in\mathbb F_4$ satisfying $\omega^2+\omega+1=0$. Multiplication by $\omega$ preserves every canonical coordinate because $\omega^3=1$. The input-only kernel on either side is therefore exactly the three nonzero scalars.

Write $F=F_V$ and $G=F_{V'}$. An EA equivalence has the form

$$G(Ax+b)=C F(x)+Lx+c$$

for invertible binary linear $A,C$ and binary linear $L$. Taking polars cancels the affine terms and the translation of the quadratic function, yielding $B_G(Ax,Ay)=C B_F(x,y)$. This polar identity conjugates the two input-only kernels by $A$. Conjugation takes a generator to a generator, so for one fixed $\sigma$, either identity or squaring,

$$A(\omega x)=\omega^\sigma A(x).$$

Together with binary linearity this proves semilinearity, since $1,\omega$ span the field. Moreover $B_F(\omega x,x)=F(x)$, as $F(0)=0$ and all three nonzero scalar multiples have the same value. The same identity on the target with generator $\omega^\sigma$ now gives $G(Ax)=C F(x)$.

Write $Ax=T x^\sigma$. Pulling a target form $H$ back along $A$ gives the matrix $(T^*HT)^{\sigma^{-1}}$ because each evaluated value belongs to the binary field. Matrices are determined by these evaluations. Indeed, for a nonzero Hermitian matrix $D$ choose $q$ with $Dq\ne0$ and then $y$ with $(Dq)^*y=\omega$. The polar of the evaluation of $D$ at $q,y$ is $\omega+\omega^2=1$. Thus even the polar determines the matrix. It follows that the pullback sends $V'$ onto $V$ because $C$ is an invertible binary change of coordinate basis. Inverting this congruence gives the stated form of $V'$. Conversely a semilinear congruence and the corresponding binary change of basis exhibit a linear equivalence.

This proof uses the APN kernel condition. It makes no assertion about general Hermitian spaces without that condition.

## A linear test for the two generators

For any nonidentity $P$ in the kernel, $B(Px,y)=B(x,P^{-1}y)=B(x,Py+y)$. This proves necessity of the linear system. Because both sides are alternating and bilinear, evaluating on unordered pairs of distinct basis vectors suffices.

For sufficiency take a solution $S$, without assuming invertibility. Substitution of $y=Sx$ gives $B(x,(S+I)Sx)=0$. Hence $(S+I)S$ sends every vector to itself or zero. Such a linear map is scalar. Otherwise the sum of a nonzero fixed vector and a nonzero kernel vector would map to neither zero nor itself. If the scalar were zero, $S$ would be idempotent, with the zero and one eigenspaces spanning $U$. On each of these spaces the equation forces $B$ to vanish identically. Each space would have dimension at most one, contrary to $n\ge3$. Thus $S^2+S=I$, and

$$B(Sx,Sy)=B(x,(S+I)Sy)=B(x,y).$$

So $S$ is an input-only symmetry with inverse $S+I$. Its minimal polynomial is the irreducible binary polynomial $X^2+X+1$, giving scalar multiplication by $\mathbb F_4$.

In fact $x\mapsto B(x,Sx)$ is a canonical representative. It is invariant under $S$ since $S$ preserves $B$, and its polar is exactly the left side of the recognition equations. It therefore differs from the original function by an affine map. After choosing coordinates over the recovered field, this is precisely the scalar input action with identity output required by type 64 in dimension ten.

To compute the rank even when the system is inconsistent, take a homogeneous solution $D$. It satisfies $B(Dx,y)=B(x,Dy)$. Thus $B(x,D^2x)=0$, and the same pointwise argument gives $D^2=0$ or $I$. In the first case the image lies in the kernel, which has dimension at least $\lceil n/2\rceil\ge2$. For each nonzero $x$ in the kernel, $B(x,Dy)=0$ for every $y$. Taking two independent such $x$ shows $D=0$. In the second case $D+I$ is a square-zero homogeneous solution, so $D=I$. This proves nullity one and coefficient rank $n^2-1$. In particular a consistent system has exactly two solutions. For $n=10$ the number of rows is $10\binom{10}{2}=450$.

## Implication for the search in dimension ten

This last deduction uses [Bellini’s Theorem 1, §VII-B and Table VIII](https://arxiv.org/html/2611.18358v1#S8). A space satisfying Proposition 18 would supply a new class exactly when its projective semilinear stabilizer is trivial.

Indeed, the input projection of the group of polar pairs is faithful since the polar values span the output. For these maps this also follows from independence of the coordinate matrices and injectivity of their polar evaluations. The argument above identifies the projected group with the semilinear stabilizer. Passing to the projective group divides out its three scalar elements.

If the stabilizer is larger than the scalars and its order has another prime divisor, Cauchy’s theorem gives a prime-order type other than 64. In a group of order a power of three, any nonscalar element of order three likewise has nontrivial output and gives another type. Otherwise a nonscalar element must have order at least nine, and taking a power gives an element of order nine whose cube is a nonidentity scalar. Every eigenvalue must then have order nine, since the cube has no eigenvalue one. Over the binary field those constituents have degree six, because $2^3\equiv-1\bmod 9$ and $2^2\not\equiv1\bmod9$. Their dimensions cannot sum to ten.

Therefore a nontrivial projective stabilizer forces one of the other prime-order types, covered by Bellini’s classification. Among those classes exactly sixteen admit type 64. The rank test independently recovers that membership. In the order of Bellini’s data file, rows 7 through 12, 18 through 20 and 26 through 29 have augmented rank 100. These are the six F12 representatives, three Beierle–Leander representatives and four new classes. The other sixteen rows have augmented rank 99 and two explicit generators. This calculation tests the representatives. The completeness of the list for the other prime-order types is Bellini’s result.

Conversely every one of the sixteen admits type 73 of order five by Table VIII and thus has nontrivial projective stabilizer. This reduces the outstanding classification question to an existence question about spaces with trivial stabilizer. It does not assert that such a space exists or that all spaces have symmetry.


## Verification

Run `python check.py` here with Python 3.12. The verifier tests all 20,160 invertible binary inputs of the Hermitian plane, with 180 linear and 180 conjugate-linear successes. It also checks all 512 binary endomorphisms in a three-dimensional example. In dimension ten, $x^3$ and $x^9$ each give coefficient and augmented ranks 99 and 99, including after affine changes. The fifth function of the [Beierle and Leander ten-bit table](https://doi.org/10.5281/zenodo.4738942) gives 99 and 100. The script reconstructs this function from its coefficients and compares the table digest before testing the polar.

The same calculation on all 29 representatives from [Bellini’s data for Table VIII](https://arxiv.org/html/2611.18358v1#S8.SS2) gives 16 consistent and 13 inconsistent systems. The script includes the 45 binary polar values on distinct basis pairs for each map, packed in ten-bit fields. These are calculated from the data file `data/quadratic_classes.tsv` in the paper’s artifact, revision `6f8a932a9f935e5fa8ea39208046e486a3436743`. Affine summands drop out in this calculation.

Run `lake build` from the repository root. Lean checks the polar kernel bound, conjugation of scalar generators, removal of affine terms for canonical maps and the linear recognition lemmas. The Hermitian matrix description, projective stabilizer deduction and finite examples are not Lean checked yet.
