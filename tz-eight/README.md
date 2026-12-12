STATUS: PROVED

# An exact field criterion at order eight

Let $q$ be a prime power. Consider maximum additive subgroups of $8\times8$ alternating matrices over $\mathbb F_q$ with every nonzero matrix invertible. They have $q^4$ elements. Compare equivalence by invertible left and right factors with congruence up to a nonzero scalar. Both allow field automorphisms and translations.

**The two equivalences coincide on this class if and only if $q$ is prime or even.** For each odd nonprime $q$ we construct a pair that is equivalent under right multiplication and inequivalent under semilinear scalar congruence. For codes linear over the base field the two equivalences always coincide.

This is a full-distance extension of the alternating question in [Rocco Trombetti and Ferdinando Zullo, arXiv 2001.06628, §7](https://arxiv.org/pdf/2001.06628#page=22). The preceding problem in that section assumes distance below the matrix order. The proof uses the quadratic-extension case of [Ball, Blokhuis and Lavrauw, Lemma 2.2](https://cage.ugent.be/~ml/BaBlLa2003.pdf#page=2) and a symmetric block arising from the Dickson semifield.

Run `python check.py` here. Over the field of nine elements take $E=\mathbb F_3[c]/(c^4+c^3+2)$ and the two trace families from Section 3. Each has 6,561 matrices, including 6,560 of rank eight. The families meet only in zero. Of 51,200 diagonal and 51,200 antidiagonal possibilities matching the cross blocks, none survives the lower-block test. The verifier also checks the positive argument in the two smallest odd prime fields.

Run `lake build` at the repository root. Two Lean lemmas check the diagonal square obstruction under the indicated field hypotheses and the explicit positive scaling identities. The classification, field reduction and matrix arguments are written proofs. The full theorem is not Lean checked yet.

## Proof

Let $F=\mathbb F_q$ and let $C$ be an additive subgroup of the alternating $8\times 8$ matrices over $F$ with all nonzero matrices invertible. Here maximum means $|C|=q^4$. We compare left-right equivalence with congruence up to a nonzero scalar. Both allow a field automorphism and translation. Transposition on the ambient side only changes a sign.

**Theorem.** On maximum additive codes of this kind the two equivalences coincide for every prime field and every field of even order. For every odd nonprime $q$ there is a counterexample. For codes linear over $F$ the equivalences coincide for all $q$.

This treats the order-eight endpoint of the alternating question suggested by [Trombetti and Zullo, §7](https://arxiv.org/pdf/2001.06628#page=22). The distance here equals the order.

### 1. Reduction to a quadratic field

The full-distance additive bound in even order $2h$ is $q^h$. To see the upper bound write $q=p^e$ and restrict the Pfaffian to coordinates on an additive code over $\mathbb F_p$. Each of its $e$ components has degree at most $h$. If the prime-field dimension exceeds $eh$, Chevalley–Warning gives a second common zero besides the origin. This contradicts full rank. For attainment one may trace the scalar multiples of a determinant on $\mathbb F_{q^h}^2$ down to $F$. See also [Santonastaso, Theorem 1.2](https://arxiv.org/pdf/2611.22622#page=3).

Translations can be removed because they belong to the additive target. Absorb any field automorphism into the source, then divide out the congruence from the left factor. This leaves $H\mapsto HT$, where $T$ is invertible and every $HT$ is alternating. Thus $H(Tv,w)=H(v,Tw)$. In $H(v,T^iv)$ move half the powers to the first slot. Alternation of $H$ for even $i$ and of $HT$ for odd $i$ gives zero. Consequently every $HS$ with $S\in F[T]$ is alternating.

If a nonzero such $S$ is singular of rank $r$, then $H\mapsto HS$ is injective on the code since every nonzero difference is invertible. The images vanish on $\ker S$ and their nonzero ranks are all $r$. This gives a full-distance alternating code of order $r<8$, with $r$ even, contradicting the bound. Hence $F[T]$ is a field of degree $m$ over $F$.

View the space as a vector space over this field. Each $H$ is the trace of a unique alternating form $B$ over it determined by

$$\operatorname{Tr}(s B(v,w))=H(sv,w)\quad(s\in F[T]).$$

The perfect trace pairing gives uniqueness, linearity in the first argument, and, by balancing, linearity in the second. Alternation follows from that of $Hs$ for all $s$. The lifted forms are nonsingular for nonzero words and the dimension $8/m$ must be even. This transfer is $F$-linear.

Write $t$ for the field element acting as $T$. If $m=1$ a base scalar suffices. If $m=4$, the lifted code has the same cardinality as the whole space of alternating forms in dimension two, so multiplication by $t$ preserves the set. A square $t$ is realized by congruence by a scalar square root, which covers every $t$ in even characteristic. It remains to consider odd $q$, $E=\mathbb F_{q^2}$ and a nonsquare $t\in E$.

### 2. A congruence for all base-field linear codes

Suppose first that the code is $F$-linear. Write $\mathcal C\subset\operatorname{Alt}_4(E)$ for its lift, of $F$-dimension four. We show that $\mathcal C$ is congruent over $E$ to $t\mathcal C$. This suffices after taking traces.

Let $W$ be the $E$-span of $\mathcal C$. In the six-dimensional alternating space use the split nonsingular quadratic form

$$Q(H)=h_{12}h_{34}-h_{13}h_{24}+h_{14}h_{23}.$$

A matrix is invertible exactly when $Q(H)\ne0$. Let $R=W^\perp$ for its polar form. Since $\dim_E W\le4$, we have $\dim_E R\ge2$.

#### When the restriction to $R$ has rank at least two

A nonsingular binary subspace represents every nonzero value over a finite field, by the hyperbolic product or surjectivity of the quadratic norm. Take $X,Y\in R$ with $Q(X)=1$, $Q(Y)=t$. For an alternating matrix of order four let $X^\#$ have upper entries $(-x_{34},x_{24},-x_{23},-x_{14},x_{13},-x_{12})$ in lexicographic order. Direct multiplication gives $XX^\#=X^\#X=Q(X)I$. Polarizing both identities for orthogonal matrices gives $X^\#H=-H^\#X$ and $YH^\#=-HY^\#$. Thus $P=X^\#Y$ satisfies

$$P^t H P=Y X^\# H X^\# Y=-Q(X)YH^\#Y=Q(X)Q(Y)H=tH$$

for all $H\in W$.

#### The remaining geometry

If $\dim R\ge3$ and its rank is at most one, then $\dim W\le3$ and $\dim(W\cap R)\ge2$. Projection of $\mathcal C$ to $W/(W\cap R)$ is injective, since any nonzero difference has nonzero Pfaffian. A space of $E$-dimension at most one is too small. If $\dim R=2$ and $R$ is totally isotropic, $W/R$ is a hyperbolic plane by splitting off two hyperbolic pairs in the split space. The projection would now fill this plane, including a nonzero isotropic vector, again impossible.

Thus only $\dim R=2$ and rank one remain. Choose a generator of its radical. This alternating form has rank two. In a basis starting with its kernel its matrix is the lower diagonal block $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$ with other blocks zero. Any second basis member of $R$ has top block zero by orthogonality, invertible cross block since it is nonsingular, and can have its bottom block subtracted. An independent change of basis in the top plane makes the cross block $J$. Orthogonality to these two matrices now gives precisely

$$W=\left\{H(A,f)=\begin{pmatrix}0&A\\-A^t&fJ\end{pmatrix}: A=A^t,\ f\in E\right\}.$$

In fact orthogonality to the second matrix gives equality of the off-diagonal entries of $A$. These coordinate changes preserve orthogonality since the Pfaffian scales by the determinant of a congruence.

#### The projected code

Projection to $A$ is injective on $\mathcal C$. Its image $L$ is an $F$-space of dimension four spanning $\operatorname{Sym}_2(E)$ over $E$, and all nonzero members are invertible. It contains exactly one $E$-line. For $\alpha\in E\setminus F$ the subspace of $v\in L$ with $\alpha v\in L$ has $F$-dimension at least two by intersection inside a space of dimension six. It is an $E$-subspace because $\alpha$ satisfies a quadratic equation over $F$. If it had dimension four over $F$, then $L$ could not span three dimensions over $E$. Write this line as $EA_0$.

Orthogonal projection for the determinant on symmetric matrices splits $L=EA_0\oplus Z$, with $Z$ an $F$-plane spanning $A_0^\perp$ over $E$. For an $F$-basis $z_0,z_1$ of $Z$, put

$$\Delta(s,u)=-\det(sz_0+uz_1)/\det A_0.$$

This is a nondegenerate binary quadratic over $E$. It takes only nonsquare values on nonzero pairs in $F^2$, since a square would yield a singular nonzero matrix after adding a multiple of $A_0$.

We use the quadratic-extension specialization of [Ball, Blokhuis and Lavrauw, Lemma 2.2](https://cage.ugent.be/~ml/BaBlLa2003.pdf#page=2). The monic polynomial $\Delta(X,1)/\Delta(1,0)$ has nonzero square values at every $X\in F$. Here their extension degree is two, so their bound on $q$ is just $q\ge2$. The roots are distinct and neither belongs to $F$. Their lemma gives two roots in $E$ exchanged by $q$-Frobenius.

In particular $A_0^\perp$ contains a nonzero symmetric rank-one matrix, a scalar times $vv^t$. Orthogonality says $v^t\operatorname{adj}(A_0)v=0$. Since $\operatorname{adj}(A_0)=\det(A_0)A_0^{-1}$, this makes $A_0$ hyperbolic. A simultaneous change of basis on the two planes makes $A_0$ the off-diagonal symmetric matrix with both off-diagonal entries one. Its perpendicular space is diagonal. The two diagonal entries on $Z$ are linear forms in $s,u$ whose zero lines are exchanged by Frobenius. Therefore the second form is a fixed nonzero scalar times the coefficientwise conjugate of the first. The first has no nonzero zero over $F$, hence maps $F^2$ bijectively to $E$. This yields

$$A_c(x,y)=\begin{pmatrix}x&y\\y&cx^q\end{pmatrix}\quad (x,y\in E)$$

for a nonsquare $c$, as invertibility at $x=1$ requires. This is the symmetric matrix form of the Dickson construction. We use the classification step only for the cross block.

#### Lifting through the last entry

The lower entry of the code is an $F$-linear function of $x,y$, thus a combination over $E$ of $x,x^q,y,y^q$. Congruence by the upper shear with diagonal blocks $I$ and upper block $B$ adds $B^t A_c-A_cB$ to the bottom block. Its upper right entry is $-B_{12}x+cB_{21}x^q+(B_{11}-B_{22})y$. Thus we can remove all terms except $f=\gamma y^q$.

For any nonsquare $t$ put $m=-1/t$, $b=m^{(q-1)/2}$, $D=\operatorname{diag}(1,b)$. Since $-1$ is a square in $E$, $m$ is nonsquare. We have $b^2=m^{q-1}$ and

$$t(mb)^q/b=t m^{(q^2+1)/2}=-tm=1.$$

Then congruence by $\operatorname{diag}(mtD,D)$ takes $H(A_c(x,y),\gamma y^q)$ to $tH(A_c(mx,mby),\gamma(mby)^q)$. The parameter map is bijective. This proves the positive assertion for all $F$-linear codes, hence for every additive code over a prime field.

### 3. The obstruction for odd nonprime fields

Take $q=p^e$ with $p$ odd and $e\ge2$. Keep $E=\mathbb F_{q^2}$ and choose a nonsquare $c\in E$. Use the preceding symmetric block $A_c$ and set

$$f(x,y)=x^p+y^p+y^{p^2},\qquad \mathcal H_c=\{H(A_c(x,y),f(x,y)):x,y\in E\}.$$

The two codes are the $F$-valued forms obtained by taking the trace of $\mathcal H_c$ and of $c\mathcal H_c$ on the underlying eight-dimensional space. The factor $c$ acts **before** taking traces. The cross block is the symmetric matrix model related to [Dickson's semifield product, described by Kantor in §5.3](https://doi.org/10.1016/S0021-8693(03)00411-3). The lower entry introduces prime-field powers.

Each family is additive. The determinant $cx^{q+1}-y^2$ is nonzero for $(x,y)\ne(0,0)$ since $x^{q+1}$ lies in $F$ and every nonzero element of $F$ is square in $E$. Thus each nonzero $E$-form is nonsingular. For an $E$-bilinear form its trace has the same radical as a set, by varying one argument through all its scalar multiples. Both codes therefore have size $q^4$, distance eight and are maximum. Multiplying the second argument by $c$ gives the ambient right equivalence.

#### Every congruence must respect the quadratic field

For either family, a multiplier means any $F$-linear map $T$ for which the trace forms remain alternating on replacing the second argument by $T$ times that argument. We show that all multipliers are precisely the $E$-scalars.

Write $\bar z=z^q$ and $T(v)=Lv+M\bar v$ for matrices over $E$. This decomposition is unique by the description of $F$-linear functions on $E$ as $az+bz^q$. For each underlying matrix $H$, the balancing identity and the trace pairing imply

$$HL=L^tH,\qquad HM=\bar M^t\bar H.$$

Indeed, pairing against an arbitrary first argument, the term involving its conjugate can be conjugated inside the trace. Equality of the linear and conjugate-linear coefficients gives the two equations. Here $H$ ranges over $s\mathcal H_c$ for a fixed $s=1$ or $c$.

Let $K$ consist of the lower diagonal block $J$ and zeros elsewhere. In the second equation the $x^p$ coefficient on the left gives $sKM=0$, since the right has only $x,x^q,x^{pq}$. These are distinct from $x^p$ even for $e=2$. Coefficients can be compared since the $2e$ prime Frobenius powers on $E$ are linearly independent over $E$ by the polynomial root bound. The last two rows of $M$ vanish, and $\bar M^t K=0$ as well. With $x=0$ the remaining terms on the left involve $y$ and on the right $y^q$. The coefficient of $y$ is an invertible off-diagonal block matrix times $sM$, so $M=0$.

The $E$-span of the underlying matrices is precisely the space $W$ of all symmetric cross blocks and free lower alternating block from Section 2. In fact the four coordinate functions $x,y,cx^q,f$ are independent over $E$, as the coefficient of $x^p$ shows first. Now $HL=L^tH$ for all of $W$. Testing $K$ forces the lower left block of $L$ to be zero and the lower right to be scalar, say $\ell I$. Testing all symmetric cross blocks gives the top left block $\ell I$. For the top right block $U$ it requires $AU$ alternating for every symmetric $A$. Taking the diagonal matrix units gives $U=0$. Scalar maps do work, proving the assertion.

Under a semilinear congruence the multiplier space transforms by conjugation. Indeed, in the alternating condition one can substitute the invertible change of variables in both arguments, and an automorphism of the field preserves vanishing. Hence the change of variables normalizes multiplication by $E$ and acts semilinearly over $E$, inducing some field automorphism $\rho$ extending the one on $F$. Trace commutes with $\rho$. Equality of sets of trace forms then lifts to equality of the underlying sets of $E$-forms because the trace map on $E$-bilinear forms is injective. Any allowed base scalar is square in $E$ and can be absorbed into the congruence matrix, without assuming the code is $F$-linear. Translations are removable as before. Thus a congruence would give

$$P^t\mathcal H_{c'} P=t\mathcal H_c,\qquad c'=\rho(c),\quad t=c,$$

for some $P\in\mathrm{GL}_4(E)$. The proof below works for any nonsquare $t$. The function $f$ is unchanged by coefficient conjugation because all its coefficients are one.

#### Excluding the remaining matrices

The span $W$ has a unique common totally isotropic $E$-plane, the top plane. Indeed, the form $K$ makes the lower projection of any such plane at most one-dimensional. If it has dimension one, the plane contains a nonzero top vector and a vector with nonzero bottom component $v$. This is impossible since symmetric matrices send $v$ onto all of $E^2$, as one sees by solving the two linear equations in three entries. Thus $P$ has blocks $\left(\begin{smallmatrix}R&B\\0&D\end{smallmatrix}\right)$. Symmetry of $R^tAD$ for every symmetric $A$ forces $R=\lambda D$: the matrix $R D^{-1}$ is symmetric from $A=I$ and commutes with every symmetric $A$, hence is scalar.

The unique full $E$-line in the cross-block family is given by $x=0$. For $x\ne0$, scaling by an element outside $F$ violates the relation between the two diagonal entries. Consequently $D$ preserves the off-diagonal symmetric matrix up to scalar under congruence. The two isotropic coordinate lines of that matrix are permuted in odd characteristic. Thus $D$ is diagonal or antidiagonal.

Suppose the cross-block parameters on the target side are $x',y'$. The lower block requires

$$t f(x',y')=(\det D) f(x,y)+\ell(x,y),$$

where the shear $\ell$ is in the $E$-span of $x,x^q,y$ because it is linear in cross-block entries. In the antidiagonal case $x'=u x^q$ and $y'=v y$ for nonzero $u,v$. The left side has a nonzero $x^{pq}$ term and the right side does not.

For $D=\operatorname{diag}(a,b)$, cross-block comparison gives $x'=u x$, $y'=v y$, $u=\lambda a^2/t$, $v=\lambda ab/t$. Comparing the coefficients of $x^p,y^p,y^{p^2}$ yields

$$t u^p=t v^p=t v^{p^2}=ab.$$

When $e=2$, $y^{p^2}=y^q$ still cannot be absorbed, since the shear contains $y$ alone in the second variable. Injectivity of Frobenius gives $u=v\in\mathbb F_p^\times$ and $a=b$. This gives $t=a^2/v$, a square in $E$, contrary to the choice of $t$. This excludes every semilinear congruence and completes the proof.
