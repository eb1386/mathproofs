STATUS: PROVED

# How large can a Hermitian code with a nonscalar factor be?

Let $C$ be an additive subgroup of Hermitian matrices of order $n$ over $\mathbb F_{q^2}$ with every nonzero word of rank at least $d$, where $1\le d<n$. Ask for a single invertible nonscalar matrix $T$ such that $HT$ is Hermitian for every $H\in C$.

Write $k=n-d$. The exact maximum size is $q^{(n-1)k+1}$ except in two cases. When $n$ is odd and $k=1$, or $n$ is even and $k=2$, multiply that size by $q$. Every extremizer in those two cases comes from a rectangular code meeting the Singleton bound. Elsewhere a rank-one square-zero operator gives an extremal construction, even in characteristic two. The answer stays the same for codes linear over the fixed field.

This sharpens the condition forcing the **original** left and right factors to be proportional adjoints in [Rocco Trombetti and Ferdinando Zullo, arXiv 2001.06628, Theorem 3.5 and §7](https://arxiv.org/pdf/2001.06628#page=10). It is a strengthening of the equivalence result, with no separate conjecture number. The construction uses the skew-polynomial algebra of [Paolo Santonastaso and Yue Zhou, arXiv 2610.26048](https://arxiv.org/abs/2610.26048).

Run `python check.py` here. For $q=2$ and minimum distance four, the bordered construction in orders five and six gives 32 and 2,048 words respectively. The exceptional rectangular constructions give 64 and 4,096. All 4,095 nonzero words in the last example have rank four or six, with counts 1,323 and 2,772. The checker uses exact elimination, tests the supplied transformations on generators, solves for all simultaneous adjoints and checks the size formulas for 19,900 parameter pairs.

Run `lake build` at the repository root. Twelve Lean lemmas check the arithmetic maximum, the bordered kernel inequality and nonvanishing of the shifted product. The field arguments, interpretation of the rank bounds and use of the skew-polynomial construction are written proofs. The full theorem is not Lean checked yet.

## Proof

Let $F=\mathbb F_q$, $E=\mathbb F_{q^2}$ and $H^*=\bar H^t$ with $\bar z=z^q$. Consider an additive subgroup $C$ of Hermitian matrices of order $n$ over $E$, all nonzero members of rank at least $d$, where $1\le d<n$. Set $k=n-d$. Define

$$\mathcal A(C)=\{T\in M_n(E): HT=T^*H\text{ for all }H\in C\}.$$

The elements of $\mathcal A(C)$ need not preserve $C$ under multiplication. We distinguish specifying the factors of a transformation from finding another transformation equivalent on the code.

**Theorem.** The largest possible size of $C$ admitting a nonscalar element of $\mathcal A(C)$ is $q^L$, where

$$L=\begin{cases}
n+1& k=1,\ n\text{ odd},\\
2n& k=2,\ n\text{ even},\\
(n-1)k+1&\text{otherwise}.
\end{cases}$$

The answer is unchanged if the nonscalar must be invertible, or if $C$ must be $F$-linear. In the first two cases all extremizers are obtained by placing maximum rectangular rank-distance codes in opposite off-diagonal blocks, as detailed below.

Thus **above this threshold** every ambient map $H\mapsto AH^\sigma B+R$ taking $C$ into the Hermitian matrices, with $A,B$ invertible and $\sigma$ a field automorphism, satisfies $B=zA^*$ for some $z\in F^\times$. Indeed $R$ is Hermitian by evaluation at zero, and congruence by $A^{-1}$ after subtracting $R$ gives $H^\sigma T$ with $T=B(A^*)^{-1}$. Our bound applies to $C^\sigma$. A transpose of a Hermitian matrix is entrywise conjugation, so an optional transpose makes no difference. Conversely each nonscalar unit $T$ below gives an ambient map $H\mapsto HT$ violating this proportionality. This does not claim that the two code sets are inequivalent by congruence.

The setting is that of [Trombetti and Zullo, Theorem 3.5 and §7](https://arxiv.org/pdf/2001.06628#page=10). We optimize the size for the **given factors alone**. This finer question imposes no conditions on how often a rank occurs.

### 1. Singular operators

Fix a nonscalar $T\in\mathcal A(C)$. Balancing in the form $H(x,y)=x^*Hy$ gives $H(Tx,y)=H(x,Ty)$. Thus every member of $D=F[T]$ is self-adjoint for each $H$. Only this one-generator algebra is used.

If $D$ is not a field, choose a nonzero $S\in D$ of rank $r\le n/2$. In fact one can choose an idempotent or a square-zero matrix. If the minimal polynomial has at least two distinct irreducible factors, the Chinese remainder theorem gives two nonzero complementary idempotents and we take the smaller rank. For a power $f^a$ of one irreducible with $a\ge2$, use $S=f(T)^{a-1}$, whose image is in its kernel.

Apply the additive map $H\mapsto HS$. Its image forms kill $\ker S$ in both arguments, hence are Hermitian forms of order $r$ on the quotient. Their nonzero ranks are at least $r-k$ by the product rank inequality. Kernel forms kill $\operatorname{im}S$, and descend to order $n-r$ with nonzero ranks at least $d$. These quotient operations preserve rank.

Use [Schmidt, Hermitian rank distance codes, Theorem 1](https://arxiv.org/pdf/1702.02793#page=2), which bounds the size in order $u$ and distance $v$ by $q^{u(u-v+1)}$ for an additive code. For $r\le k$ we bound the image instead by all $q^{r^2}$ Hermitian matrices. Hence

$$\log_q|C|\le r^2+(n-r)(k+1-r)
=(n-1)k+1-(r-1)(n+k-1-2r).$$

The last product is nonnegative since $2r\le n$ and $k\ge1$. For $r>k$ the kernel is zero. Schmidt's bound on the image gives $\log_q|C|\le r(k+1)$. The difference between $(n-1)k+1$ and this last bound is $(r-1)(k-1)+(n-2r)k\ge0$.

### 2. Field operators

Suppose $D$ is a field of degree $m>1$ over $F$.

#### Odd degree

Here $E$ and $D$ are linearly disjoint over $F$. Their tensor product is the field $K=\mathbb F_{q^{2m}}$. Its action on $E^n$ is faithful because the two actions commute and the induced homomorphism from the field is unital. The dimension over $K$ is therefore $n/m$. The involution $\iota:z\mapsto z^{q^m}$ fixes $D$ and restricts to conjugation on $E$. Balancing over $D$ and ordinary sesquilinearity over $E$ give $H(ax,y)=H(x,\iota(a)y)$ for all $a\in K$.

Use the nondegenerate trace pairing to define $\widetilde H(x,y)\in K$ by

$$\operatorname{Tr}_{K/E}(a\widetilde H(x,y))=H(x,ay)\quad(a\in K).$$

The right side is $E$-linear in $a$. Uniqueness gives $K$-linearity in the second argument and $\iota$-linearity in the first. Conjugating the defining equation and using the balancing identity, together with commutation of trace and $\iota$, gives $\widetilde H(y,x)=\iota(\widetilde H(x,y))$. The radicals agree as sets by varying $a$. Thus the original rank is $m$ times the lifted rank. The lift is additive and injective.

Schmidt's bound over the fixed field of size $q^m$ gives

$$\log_q|C|\le n\left(n/m-\lceil d/m\rceil+1\right)=n(\lfloor k/m\rfloor+1).$$

For $k=1$ this is $n$. For $k\ge2$ we have $\lfloor k/m\rfloor+1\le k-1$ since $m\ge3$, and $n(k-1)<(n-1)k+1$.

#### Even degree

Use only the quadratic subfield of $D$. A generator over $F$ has two distinct conjugate eigenvalues in $E$. Its minimal polynomial over $E$ may have just one root, in which case we allow a zero-dimensional second eigenspace. Each form vanishes on each eigenspace separately by balancing, since a non-base eigenvalue differs from its conjugate. In an eigenbasis all words are

$$H_X=\begin{pmatrix}0&X\\X^*&0\end{pmatrix},\quad X\in M_{a\times b}(E),\quad a+b=n,\quad a\le b.$$

The rank is twice the rank of $X$. Writing $s=\lceil d/2\rceil$, the zero code is forced for $a<s$. Otherwise deleting $s-1$ rows leaves an injective map on the rectangular code of $X$'s, so $\log_q|C|\le 2b(a-s+1)$. Moving from $(a,b)$ to $(a+1,b-1)$ before balance increases $b(a-s+1)$ by $b-a+s-2>0$. Hence the optimal rectangular exponent is

$$J=2\lceil n/2\rceil(\lfloor n/2\rfloor+1-\lceil d/2\rceil).$$

For even $n$, $J=n(\lfloor k/2\rfloor+1)$, and for odd $n$, $J=(n+1)\lfloor(k+1)/2\rfloor$. For clarity the difference $J-((n-1)k+1)$ is as follows.

| | $k=2u$ | $k=2u+1$ |
| --- | --- | --- |
| even $n$ | $n-1-(n-2)u$ | $-(n-2)u$ |
| odd $n$ | $(3-n)u-1$ | $1+(3-n)u$ |

Since $1\le k<n$, a positive difference occurs only in the two stated exceptions, and then it equals one. This proves the upper bound.

### 3. Rectangular equality cases

In the exceptions we must have the even-degree field case with $a=\lfloor n/2\rfloor$, $b=\lceil n/2\rceil$. Equality is exactly the condition that the rectangular code $\mathcal X$ of $X$'s has size $|E|^{b(a-s+1)}$ and minimum rank distance at least $s$. Conversely any such additive code produces an extremizer with nonscalar invertible operator $\operatorname{diag}(\bar c I_a,c I_b)$ for any $c\in E\setminus F$.

Here are direct linear constructions. For $k=1$, $b=a+1$ and $s=a$. On a degree-$b$ extension of $E$, take all field multiplication maps followed by a fixed surjection onto $E^a$. Every nonzero map is onto. For $k=2$, $a=b\ge2$ and $s=a-1$. On a degree-$a$ extension take $x\mapsto u x+v x^{|E|}$ with both coefficients arbitrary in that extension. For a nonzero coefficient pair the polynomial has at most $|E|$ roots, so nullity at most one and different pairs give different maps. These are elementary instances of the [Delsarte–Gabidulin construction via linearized polynomials](https://www.the-ica.org/Volumes/89/Reprints/BICA2019-26-Reprint.pdf#page=15).

In fact the entire space $\mathcal A(C)$ in this basis is

$$\{\operatorname{diag}(\bar c I_a,c I_b): c\in E\}.$$

To see this, for any nonzero vectors $u\in E^a,v\in E^b$, $u^*Xv$ takes every value in $E$ as $X$ varies. In the odd-order case $X\mapsto u^*X$ is a bijection to the row space $E^{1\times b}$ by full row rank of nonzero differences and cardinality. In the even-order case evaluation on any two independent vectors is a bijection to $E^a\times E^a$, since the kernel of a nonzero difference has dimension at most one and the cardinalities agree.

Write a simultaneous adjoint in blocks $\left(\begin{smallmatrix}P&Q\\R&S\end{smallmatrix}\right)$. The equations say $XR$ and $X^*Q$ are Hermitian and $P^*X=XS$. If $Ru\ne0$, then $u^*XRu$ would range over $E$ while being confined to $F$. The same argument with $Qv$ gives $Q=0$, so both off-diagonal blocks vanish. Every line in $E^b$ occurs as $\ker X$ for some word. For odd order, imposing $Xv=0$ on the additive code leaves a nonzero word by size, and its nullity is one. For even order, prescribe zero at $v$ and a nonzero value at an independent vector. The equation for $S$ now implies that it preserves every line, so $S=cI_b$ by comparing independent vectors with their sum. The images of the $X$'s span $E^a$, forcing $P=\bar c I_a$. In particular a nonscalar unit of this form acts on these words exactly as congruence by $\operatorname{diag}(I_a,cI_b)$ even though its given pair of factors is not proportional.

### 4. An invertible witness for the other exponent

We construct size $q^{(n-1)k+1}$ with a common nonscalar **unipotent** adjoint. This avoids relying on two distinct nonzero scalars in $F$, which would fail for $q=2$.

Set $p_0=n-1$. Choose a nonzero column $h\in E^{p_0}$. For Hermitian matrices $A,B$ of order $p_0$ and $t\in F$ put

$$K(A,t)=\begin{pmatrix}0&t h^*\\t h&A+tB\end{pmatrix},
\qquad N=\begin{pmatrix}0&h^*\\0&0\end{pmatrix}.$$

Then $N^2=0$ and $K(A,t)N$ has only the lower block $t h h^*$, so $I+N$ is an invertible nonscalar common adjoint. For $d=1$ take $B=0$ and let $A$ run over all Hermitian matrices of order $p_0$. This already has the desired size, including at $n=2$.

Suppose $2\le d\le p_0$. We need a code of $A$'s and a special choice of $h,B$. Use a **single** matrix realization of the skew algebra of [Santonastaso and Zhou, Theorem 3.4, equation (16) and Theorem 4.1](https://arxiv.org/pdf/2610.26048#page=12), in order $p_0$ with their parameter $s=2$. A monic irreducible self-reciprocal quadratic over $F$ exists by taking the minimal polynomial of a generator of the norm-one group of $E/F$. This generator has order $q+1>2$ and its conjugate is its inverse.

For precision, the algebra uses coefficients in $\mathbb F_{q^{p_0}}$, the twisted rule $X a=a^q X$ and reduction modulo the chosen quadratic evaluated at $X^{p_0}$. Their algebra isomorphism respects products, identifies the involution with conjugate transpose, and takes the families $S_j$ in their equation (18) to $F$-linear Hermitian codes. We use two properties.

1. For $0\le j\le p_0-1$, $S_j$ has dimension $p_0(j+1)$ over $F$, distance $p_0-j$, and representatives supported on the Laurent powers from $-j$ to $j$.
2. A nonzero matrix with a representative supported on $[-u,u]$ has nullity at most $u$. Indeed, multiplication on the right by the invertible $X^u$ gives an ordinary skew polynomial of degree at most $2u$. The [rank formula in their Theorem 2.1](https://arxiv.org/pdf/2610.26048#page=7) expresses nullity as half the degree of a greatest common right divisor, at most $u$. This works for general elements of the algebra, even when they are not self-adjoint.

Take $\ell=p_0-d=k-1$ and $A\in S_\ell$. Choose $U\in S_1$ of rank $p_0-1$. Such a word exists since $S_1$ has $q^{2p_0}$ elements and distance $p_0-1$, whereas a full-distance additive Hermitian code has at most $q^{p_0}$ elements. Fix $h$ spanning $\ker U$. Choose Hermitian $B$ with $UBU=U$. For instance if $U=P^*\operatorname{diag}(D,0)P$ for invertible Hermitian $D$, take $B=P^{-1}\operatorname{diag}(D^{-1},0)(P^*)^{-1}$.

The parameterization $(A,t)\mapsto K(A,t)$ is linear and injective, so gives $q^{p_0 k+1}$ words. For $t=0$ the distance condition comes from $S_\ell$. For $t\ne0$, a kernel vector $(a,x)$ satisfies

$$h^*x=0,\qquad ta h+(A+tB)x=0.$$

The first condition gives $x\in\operatorname{im}U$ by Hermitian symmetry and dimension. Thus $UBx=x$. Multiplying the second equation by $U$ gives $(UA+tI)x=0$. The projection $(a,x)\mapsto x$ is injective on the kernel because $th\ne0$.

The matrix $UA+tI$ is nonzero, as $U$ is singular. Its Laurent support lies in $[-\ell-1,\ell+1]$ by the product rule in the same algebra. Its nullity is at most $\ell+1=k$ by property 2. Thus $K(A,t)$ has rank at least $n-k=d$. This attains the other exponent in every characteristic and finishes the theorem.

An additional constraint follows in the ordinary cases with $k\ge2$. Both field bounds are then strictly below $(n-1)k+1$, and the singular inequalities can be equalities only at $r=1$. Consequently every extremizer there admits a rank-one idempotent or a rank-one square-zero simultaneous adjoint. Its kernel code under $H\mapsto HS$ descends to a maximum additive order-$(n-1)$ code of distance $d$, since its size must be $q^{(n-1)k}$.
