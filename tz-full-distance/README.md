STATUS: DISPROVED (counterexample)

# Two full-distance codes that agree under right multiplication but not under congruence

Does the alternating equivalence statement also hold when the distance is the entire matrix order? In [Rocco Trombetti and Ferdinando Zullo, arXiv 2001.06628, §7](https://arxiv.org/pdf/2001.06628#page=22), the alternating question follows a statement with $d<n$. We disprove its **extension to full distance**. This does not contradict the result below full distance.

For every odd prime power $q$ and every multiple $n$ of four with $n\ge12$, there are two maximum additive alternating codes over $\mathbb F_q$ of distance $n$ and size $q^{n/2}$. An invertible right factor takes one onto the other. No scalar multiple of a congruence does, even with a field automorphism and translation. In contrast, at full distance the two equivalences always coincide for even $q$, for $n$ congruent to two modulo four, and for $n=4$.

We use the generalized semifield group construction of [Mark L. Lewis, Theorem 3.1 and Lemma 6.1](https://arxiv.org/abs/1710.10299). The distinction comes from a nonsquare in the quadratic subfield acting differently on three Frobenius pairs.

Run `python check.py` here. In the first example $q=3,n=12$, take $K=\mathbb F_3[X]/(X^6+X^5+2)$ and $\tau=X^{91}$. Each code has 729 matrices, with exactly 728 of rank twelve. All 729 right-multiplication identities pass. After the reduction in the proof, the coordinate test eliminates all 728 possible nonzero scalars. An independent coefficient test leaves eight after the first two pairs and none after all three.

Run `lake build` at the repository root. Six Lean lemmas check the Frobenius-period and square-class obstruction, including that the square root lies inside the quadratic subfield. The construction, reduction of arbitrary congruences and positive cases are written arguments. The full theorem is not Lean checked yet.

## Proof

Let $F=\mathbb F_q$ for any odd prime power $q$. Take any even $h\ge6$, set $n=2h$, $K=\mathbb F_{q^h}$ and $D=\mathbb F_{q^2}\subset K$. Choose a nonsquare $\tau\in D^\times$, where the square class is taken **inside $D$**. We exhibit two maximum additive alternating $n$-codes on $F^n$ related by one invertible right factor, with no semilinear congruence even after allowing a scalar and a translation. The question here is the full-distance extension of [Trombetti and Zullo, §7](https://arxiv.org/pdf/2001.06628#page=22). Their preceding question expressly uses $d<n$.

### 1. The pair

Use the field-product special case of the alternating commutator construction of [Mark L. Lewis, Theorem 3.1](https://arxiv.org/pdf/1710.10299#page=6). His shear calculation in Lemma 6.1 is also relevant. The choice of three pairs of indices below distinguishes two members of this family.

For $y,z\in K$, put

$$W_{ij}(y,z)=y^{q^i}z^{q^j}-y^{q^j}z^{q^i},\qquad
g=W_{13}+W_{15}+W_{24},\qquad
g'=\tau^{q-1}(W_{13}+W_{15})+W_{24}.$$

On $K^2$ define $\beta_f((x,y),(u,z))=xz-uy+f(y,z)$ for $f=g$ or $g'$. Take the $F$-linear code

$$C_f=\{\operatorname{Tr}_{K/F}(b\beta_f):b\in K\}.$$

These forms are alternating. If $b\ne0$, testing a radical vector $(x,y)$ against all $(u,0)$ gives $y=0$ by nondegeneracy of the trace pairing. Testing against all $(0,z)$ then gives $x=0$. Thus the parameterization is injective and both codes have size $q^h$ and distance $2h$.

Here is a direct maximum-size argument. Write $q=p^e$. An additive full-distance code of size $p^m$ has $m$ prime-field coordinates. Its Pfaffian is homogeneous of degree $h$ over $F$ in those coordinates. Expanding in a prime-field basis gives $e$ equations of degree at most $h$. If $m>eh$, the Chevalley–Warning theorem makes the common zero count divisible by $p$. Since zero is a solution there would be another one, contradicting full rank. This is the full-distance case of the [general additive bound](https://arxiv.org/pdf/2611.22622#page=3).

Let $T(u,z)=(\tau u,\tau z)$. In $f(y,\tau z)$ the two odd pairs acquire the factor $\tau^q$ and the even pair acquires $\tau$. Hence $\beta_g(v,Tw)=\tau\beta_{g'}(v,w)$, so $C_g T=C_{g'}$ as sets of matrices. The parameter $b$ goes to $\tau b$.

### 2. Why every possible congruence is constrained

Translations between additive codes can be removed since the translating word lies in the target. Transposition only negates an alternating matrix. A base-field scalar is absorbed in the trace parameter. A base-field automorphism lifts to a power of the prime Frobenius on $K$. Applying it to both coordinates semilinearly preserves the source family, with the same automorphism applied to values, because the coefficients of $g$ belong to the prime field and the trace commutes with Frobenius. Composing with this symmetry removes the automorphism from a proposed semilinear congruence. It suffices to exclude $F$-linear changes of variables.

For either code, $U=K\times0$ is the unique common totally isotropic $F$-subspace of dimension $h$. Indeed, the trace parameter ranges over all $K$, so common isotropy is vanishing of $\beta_f$. If a subspace contains $(x,0)$ with $x\ne0$, every second coordinate $z$ in that subspace satisfies $xz=0$. It must therefore equal $U$ at dimension $h$. Any other such subspace is transverse to $U$ and hence a graph $(B(y),y)$ for an $F$-linear $B$. Isotropy would require

$$f(y,z)=y B(z)-z B(y).$$

Every $F$-linear endomorphism of $K$ is a linear combination over $K$ of the $h$ Frobenius powers with indices $0,\ldots,h-1$. They are linearly independent by the univariate root bound and span by dimension. Every term on the right therefore has a zero Frobenius index. On the left all indices are positive and smaller than $h$. The ordered pairs give linearly independent functions, by applying the polynomial root bound in each variable. This precludes the graph.

Consequently a congruence would have the form $P(x,y)=(A(x)+B(y),C(y))$ with $A,C$ invertible and all three maps $F$-linear. It would give an invertible $F$-linear $L:K\to K$ satisfying

$$\beta_{g'}(Pv,Pw)=L(\beta_g(v,w)).$$

Indeed, equality of the two trace-code spaces induces an invertible linear identification of their parameters. Taking its adjoint under the perfect trace pairing gives $L$. Thus arbitrary relabelings consistent with a linear congruence have been allowed.

### 3. The obstruction

Taking $v=(x,0)$ and $w=(0,z)$ yields $A(x)C(z)=L(xz)$. Put $a=A(1)$ and $c=C(1)$. By taking one input equal to one, the maps $A/a,C/c,L/(ac)$ agree. Their common map is multiplicative, additive, bijective and fixes $F$. Write it as $\sigma\in\operatorname{Gal}(K/F)$.

Now take $v=(0,y)$ and $w=(0,z)$. In the variables $Y=\sigma(y)$ and $Z=\sigma(z)$, the terms involving $B$ have a zero Frobenius index. The original $g$ commutes with $\sigma$. Comparing the other three coefficients gives

$$ac=\tau^{q-1}c^q c^{q^3}=\tau^{q-1}c^q c^{q^5}=c^{q^2}c^{q^4}.$$

Since $\tau$ and $c$ are nonzero, the two odd pairs force $c^{q^3}=c^{q^5}$. Injectivity of the third Frobenius iterate gives $c=c^{q^2}$, so $c\in D^\times$. Comparing with the even pair now gives $(\tau c^2)^q=\tau c^2$. Every element of $F^\times$ is a square in $D$, since $q+1$ is even and $D^\times$ is cyclic. Hence $\tau$ would be a square in $D$, a contradiction. This excludes a congruence between the code sets themselves.

### 4. Some cases in which no counterexample is possible

For completeness, consider **any** maximum additive full-distance alternating code over a finite field, in even order $n$. Normalize an ambient equivalence by removing translation, automorphism and transpose and applying inverse congruence to the left factor. This leaves $H\mapsto HT$ with $T$ invertible and every $HT$ alternating. Balancing gives $H(Tx,y)=H(x,Ty)$. Moving half the powers of $T$ to the first argument shows that every $HS$ for $S\in F[T]$ is alternating, using $H$ for even powers and $HT$ for odd ones.

If $S\ne0$ has rank $r<n$, the map $H\mapsto HS$ is injective as each nonzero word is invertible. Its nonzero images all have rank $r$ and vanish on $\ker S$. Factoring this common kernel gives an alternating full-distance code in order $r$, with $r$ necessarily even. The Pfaffian bound gives $q^{n/2}\le q^{r/2}$, impossible. Hence the finite commutative algebra $F[T]$ is a field $E$ of degree $m$ over $F$.

The forms are traces of alternating $E$-forms. In detail, define $\widetilde H$ by $\operatorname{Tr}_{E/F}(s\widetilde H(x,y))=H(sx,y)$ for all $s\in E$. Trace duality, balancing and alternation of $Hs$ give $E$-bilinearity and zero diagonal. No nonzero lifted form has a radical, so $N=n/m$ is even. Write $T$ as multiplication by $t\in E^\times$.

When $q$ is even, $t$ is a square. When $m$ is odd, $t$ is a square times a base-field scalar, since $E^\times/F^\times$ has odd order for odd $q$ and odd $m$. In either case multiplication by a square root of the square part in both arguments, with the base-field scalar outside, realizes the map. If $N=2$, the lifted code contains $q^{n/2}=|E|$ forms and hence all alternating $E$-forms on $E^2$. Multiplication by $t$ preserves this set. These arguments cover even $q$, all $n$ congruent to two modulo four, and order four. The example above covers all odd $q$ and all multiples of four from twelve onward. No classification in order eight is claimed here.
