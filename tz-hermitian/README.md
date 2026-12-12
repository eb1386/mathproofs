STATUS: PROVED

# Hermitian code equivalence without the design hypothesis

The first question in [Trombetti and Zullo, *On maximum additive Hermitian rank-metric codes*, arXiv 2001.06628, §7](https://arxiv.org/pdf/2001.06628#page=22) has an affirmative answer. For even distance below the matrix order, extended equivalence of maximum additive Hermitian codes implies Hermitian equivalence even without the design assumption. In fact the two matrices in the given transformation must already be proportional adjoints.

## Theorem

Let $q=p^e$ be a prime power. Let $C$ be an additive subgroup of the Hermitian $n\times n$ matrices over $\mathbb F_{q^2}$ with every nonzero matrix of rank at least $d$, where $1\le d<n$. Put $k=n-d$. Suppose

$$|C|>q^{(n+1)k}.$$

1. For each $d\le r\le n$, the number $A_r$ of codewords of rank $r$ satisfies $v_p(A_r)=e\binom{r-d+1}{2}$. In particular every such rank occurs.
2. If $HT=T^*H$ for every $H\in C$, then $T$ is a scalar over $\mathbb F_q$.
3. If an ambient map $X\mapsto AX^\sigma B+R$, possibly with transposition of $X^\sigma$, takes $C$ into the Hermitian matrices, with both factors invertible and $\sigma$ a field automorphism, then $R$ is Hermitian and $B=zA^*$ for some nonzero $z\in\mathbb F_q$.

The maximum additive size $q^{n(k+1)}$ always passes this test. For odd $n\ge3$ and $d=n-1$, equality at the lower threshold admits examples missing the full rank and having a nonscalar simultaneous adjoint. This makes the strict inequality sharp as a uniform sufficient condition.

## Context

[Trombetti and Zullo, Theorem 3.5 and Corollary 3.6](https://doi.org/10.1007/s10801-020-00973-0) treat maximum additive codes with the design condition and, consequently, all odd distances below $n$. The proof here uses [Schmidt’s additive bound and moments](https://arxiv.org/abs/1702.02793). The argument also explains a discrepancy in the [proof of Lemma 3.4](https://arxiv.org/pdf/2001.06628#page=10). Its last congruence gives $A_n\equiv-1\bmod q^{n-d}$. For $n=5,q=2,d=4$ the cube example is a 1-design and has $A_5=682$, which is even. The lemma’s conclusion that a full-rank word exists still holds. Part 1 gives $A_n\equiv0\bmod q^{n-d}$ throughout this range since $\binom{k+1}{2}\ge k$.

Existence of a congruence on a tuple can also be deduced by applying [Guralnick, Lemma 3.2 and Corollary 4.2](https://arxiv.org/abs/1805.06999) to the quiver with two vertices and one arrow per matrix. The unitary Frobenius swaps the two general-linear factors and applies inverse conjugate transpose. On tuples it acts by conjugate transpose. Connected stabilizers and descent identify the fixed points in one orbit with a single congruence orbit. That argument permits replacing the original factors. Part 3 constrains the original factors themselves. No such proportionality is asserted at $d=n$, and the separate question on alternating matrices is outside this result.

## Verification

Run `python check.py` in this folder. The verifier uses only the Python standard library. It constructs exact Hermitian matrices over the four-element field and solves the simultaneous adjoint equations by binary elimination. In order five it checks every coordinate of every form on all 1,024 input vectors. The cube has 341 words of rank four and 682 of rank five. Replacing $x^3$ by $x^3+x^{33}+x^{66}+x^{132}$ gives 533 and 490. This second code is a nondesign. Each example has just two simultaneous adjoints. The boundary example has 15 words of rank two, none of rank three and four simultaneous adjoints.

For these examples the Boolean coordinate forms are represented as Hermitian forms on $\mathbb F_4^5$. Vanishing of all forms at a nonzero vector $v$ is exactly the condition that $vv^*$ is in the trace dual. Every rank-one Hermitian matrix over this field has that form. Thus the six common projective zeros of the second example witness failure of the 1-design property, while the cube has no such zero. The script also checks three smaller subcodes above the threshold. See [Schmidt on dual distributions](https://arxiv.org/pdf/1702.02793#page=4).

Run `lake build` at the project root. Lean proves the valuation deduction from the moment divisibility and inversion formula, the size inequalities, the two-factor normalization and the projection rank argument under its explicit hypotheses. The association-scheme identities, the full matrix-algebra argument and the finite examples are not Lean checked yet. The general proof follows below.

## Proof

Write $F=\mathbb F_q$, $E=\mathbb F_{q^2}$, $q=p^e$ and $H^*=\bar H^{\,t}$, where $\bar x=x^q$. All matrix ranks are over $E$. Let $C$ be an additive subgroup of the Hermitian matrices of order $n$, all of whose nonzero members have rank at least $d$. Put $k=n-d$ with $1\le d<n$. We assume

$$|C|>q^{(n+1)k}.$$

We use two inputs from [Schmidt, *Hermitian rank distance codes*, Theorem 1 and the identity preceding (9)](https://arxiv.org/pdf/1702.02793#page=4). First, an additive Hermitian code of order $m$ and distance at least $h$ with $1\le h\le m$ has at most $q^{m(m-h+1)}$ elements. Second, we use the moment divisibility below. Neither input requires a design assumption.

### 1. The exact valuation of every allowed rank count

Let $A_i$ count the words of rank $i$. These are the inner distribution entries because the code is additive. In particular $A_0=1$. Denote the Gaussian coefficient at $-q$ by $G(a,b)$, interpreted as zero for $b<0$ or $b>a$. For $0\le b\le a$ it is an integer congruent to $1$ modulo $q$, as follows either from its polynomial recurrence or from the product formula, whose denominator is prime to $q$.

Define $M_j=\sum_{i=0}^n G(n-i,j)A_i$. Schmidt's moment identity gives

$$(-1)^{(n+1)j}q^{nj} M_j=|C|\sum_{u=0}^j G(n-u,n-j) B_u,$$

where $B_u$ are integer rank counts of the dual. In particular $|C|$ divides $q^{nj} M_j$. For $j>k$ the only contributing word in $M_j$ is zero, hence $M_j=G(n,j)$.

The inverse relation for $0\le s\le k$ is

$$A_{n-s}=\sum_{j=s}^n(-1)^{j-s}(-q)^{\binom{j-s}{2}}G(j,s)M_j.$$

To see this, substitute the definition of $M_j$. The coefficient of $A_{n-t}$ for $t\ge s$ is $G(t,s)$ times the value at $z=-1$ of $\prod_{i=0}^{t-s-1}(1+(-q)^i z)$. This follows by expanding the product using the Gaussian recurrence and using $G(t,j)G(j,s)=G(t,s)G(t-s,j-s)$. At $t=s$ the product is empty. For $t>s$ its first factor vanishes. Terms with $t<s$ never occur.

Write $|C|=p^L$, which is possible since $C$ is an additive subgroup in characteristic $p$. Set $D=e\binom{k+1-s}{2}$. The summand at $j=k+1$ has valuation exactly $D$ since both Gaussian factors are units modulo $p$. Terms with larger $j$ have strictly larger valuation since $k+1-s\ge1$. For $s\le j\le k$ we have

$$v_p(M_j)\ge L-enj>e\big(k+n(k-j)\big),$$

where zero is assigned infinite valuation. Also

$$\binom{k+1-s}{2}-\binom{j-s}{2}=\sum_{h=j}^k(h-s)\le k+n(k-j).$$

Thus every earlier term has valuation strictly above $D$. There is no cancellation at the minimum. With $r=n-s$ we get

$$v_p(A_r)=e\binom{r-d+1}{2}\qquad(d\le r\le n).$$

Every allowed rank occurs. In particular there are words of both ranks $n-1$ and $n$.

For a maximum additive code, $|C|=q^{n(k+1)}$ and the same strict comparisons hold in whole powers of $q$. Dividing out the leading power leaves the more precise congruence

$$\frac{A_r}{q^{\binom{r-d+1}{2}}}\equiv(-1)^{r-d+1+\binom{r-d+1}{2}}\pmod q.$$

This also follows directly because $q^{n(k+1-j)}$ divides $M_j$ for $j\le k$, and all in-range Gaussian factors are $1$ modulo $q$.

### 2. A simultaneous self-adjoint operator generates a field

Suppose $H T=T^* H$ for every $H\in C$. Every $S$ in the commutative algebra $D=F[T]$ obeys $H S=S^*H$, by taking powers and fixed-field linear combinations. In particular $H S$ is Hermitian.

If the finite ring $D$ is not a field, it contains two nonzero elements with zero product. Their ranks sum to at most $n$. Take the smaller one as $S$ and let its rank be $r$, so $1\le r\le n/2$. Consider the homomorphism of additive groups $H\mapsto HS$ on $C$.

* Every image matrix kills $\ker S$. In a basis adapted to this common kernel, congruence leaves only a Hermitian block of order $r$. For nonzero $HS$, its rank is at least $d-(n-r)=r-k$ by the rank inequality for a product. If $r>k$, the additive bound gives image size at most $q^{r(k+1)}$. If $r\le k$, the ambient block has only $q^{r^2}$ elements, which suffices for the same bound.
* Every kernel matrix kills $\operatorname{im}S$. The resulting Hermitian block of order $n-r$ has minimum nonzero rank at least $d$. If $d>n-r$ the kernel is trivial. Otherwise apply the additive bound. In both cases the kernel size is at most $q^{(n-r)\max(k+1-r,0)}$.

The product of these bounds is at most $q^{(n+1)k}$. Indeed if $r\le k$ the loss in the exponent from $n(k+1)$ is $r(n-r)\ge n-1\ge d$. If $r>k$ the loss is $(n-r)(k+1)\ge n$, since $k\ge1$. This contradicts the strict size assumption. Hence $D$ is a field.

### 3. Two consecutive ranks force a scalar

Choose $H_0\in C$ of rank $n-1$. Its kernel is an $E$-line preserved by $D$, since $H_0 S=S^* H_0$. Restriction gives a unital field embedding $D\hookrightarrow E$ fixing $F$. Thus $D=F I$ or $[D:F]=2$.

In the second case the minimal polynomial of $T$ over $F$ is irreducible quadratic and splits over $E$ with distinct roots $\lambda,\bar\lambda$. In an eigenbasis all forms in $C$ vanish on pairs from either one of the two eigenspaces. In fact if $T u=\lambda u$ and $T v=\lambda v$, then

$$\lambda u^*Hv=u^*HTv=(Tu)^*Hv=\bar\lambda u^*Hv.$$

The other eigenvalue works the same way. The Gram matrices in this basis have only off-diagonal blocks $X,X^*$, so their ranks are $2\operatorname{rank}X$. This remains true if one eigenspace is zero. Two consecutive ranks cannot both be even. Therefore $T=zI$ for some $z\in F$.

### 4. The given ambient transformation

Take an extended equivalence in the sense of [Trombetti and Zullo, equations (2) and (3)](https://arxiv.org/pdf/2001.06628#page=3). The translation is Hermitian because it is the image of zero. Subtract it. On a Hermitian input, transposition is entrywise conjugation, so absorb any transpose into the field automorphism. Replacing $C$ by its entrywise image preserves all assumptions.

The given invertible matrices $A,B$ now have the property that $A H B$ is Hermitian for every $H$ in this transformed code. Congruence by $A^{-1}$ makes $H T$ Hermitian for $T=B(A^*)^{-1}$. Parts 2 and 3 give $T=zI$ with $z\in F^\times$. Hence $B=zA^*$. Restoring the field automorphism and translation gives an ordinary Hermitian equivalence. The reverse implication is immediate by using the two factors of the congruence.

The difference between the maximum exponent $n(k+1)$ and the threshold $(n+1)k$ is $n-k=d>0$. The argument therefore covers the maximum additive codes in the first question of §7, including the even-distance nondesign case.

### 5. Sharpness of the strict inequality

Let $a\ge1$, $n=2a+1$ and $d=2a$. In the field of order $q^{2(a+1)}$ choose an $a$-dimensional $E$-subspace $W$. For each field element $c$ take the $(a+1)\times a$ matrix $R_c$ of multiplication by $c$ from $W$ to that field, in fixed bases. Use the Hermitian matrices

$$H_c=\begin{pmatrix}0&R_c^*\\R_c&0\end{pmatrix}.$$

This is the rectangular constant-rank construction, related to [Gow, Lavrauw, Sheekey and Vanhove](https://arxiv.org/abs/1208.1903). Each nonzero $c$ gives rank $2a$. The additive code has size $q^{2(a+1)}=q^{(n+1)k}$ with $k=1$, and no invertible member. For $\lambda\in E\setminus F$ the invertible matrix $T=\operatorname{diag}(\lambda I_a,\bar\lambda I_{a+1})$ obeys $H_cT=T^*H_c$ but is not scalar. The factors $I,T$ give a rank-preserving map into the Hermitian matrices. This proves that the threshold cannot be made non-strict uniformly for either the spectrum or supplied-factor assertion. It does not show that the two codes at equality are inequivalent by another map.
