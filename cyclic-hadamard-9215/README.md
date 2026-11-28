STATUS: PROVED

# The cyclic Hadamard period 9,215

There is no cyclic $(9215,4607,2303)$ difference set. Consequently no sign sequence of period $9215$ has periodic autocorrelation $-1$ at every nonzero shift. This decides one of the exceptions in Song and Golomb's conjecture on possible periods. The full conjecture remains open. [Song and Golomb](https://coding.yonsei.ac.kr/publications/international_journal/pdf/1266song.pdf) · [Baumert and Gordon, Table 5](https://arxiv.org/pdf/math/0304502#page=7)

## A common multiplier

Write $v=9215=5\cdot19\cdot97$, $k=4607$, $\lambda=2303$ and $n=k-\lambda=2304=2^8 3^2$. Assume that a difference set $D\subseteq\mathbb Z/v$ exists. Since $n>\lambda$, $\gcd(n,v)=1$ and $3^{43}\equiv2\pmod v$, the second multiplier theorem gives $2D=D+g$ for some $g$. This uses the full order $n$ in the theorem and accounts for every prime dividing $n$. Translate $D$ to make the sum of its elements zero in $\mathbb Z/v$, using $\gcd(k,v)=1$. Then $kg=0$ and hence $g=0$. [Baumert and Gordon, Theorem 3.2](https://arxiv.org/pdf/math/0304502)

Let $f=2\mathbf1_D-1$ in CRT coordinates $(a,b,z)\in C_5\times C_{19}\times C_{97}$. Its sum is $-1$. Its signed autocorrelation equals $v$ at zero and $v-4(k-\lambda)=-1$ elsewhere. Conversely, a sign sequence satisfying the prescribed nonzero autocorrelations has total sum $\pm1$ by summing all its correlations. Negate it if needed to give sum $-1$. Its positive positions then have cardinality $k$ and the same expansion of each off-diagonal correlation gives the difference multiplicity $\lambda$.

For any quotient with fibers of size $d$, let $S$ be the sum of $f$ on each fiber. The correlation of $S$ at a quotient shift is the sum of the $d$ original correlations above that shift. Indeed each product $f(x)f(y)$ on the left is indexed by the unique original difference $y-x$ on the right. Thus the diagonal norm of $S$ is $9216-d$ and every nonzero projected correlation is $-d$.

## Two axial profiles

The order of $2$ modulo $5$ is four, so the projection to $C_5$ is constant off zero. Its values $u,v_1$ satisfy $u+4v_1=-1$ and $u^2+4v_1^2=9216-1843=7373$. Subtracting the squared total from five times the energy gives $4(u-v_1)^2=4\cdot96^2$. Of the two signs, only $u-v_1=-96$ permits integral $v_1$. Thus $u=-77, v_1=19$.

On $C_{97}$ the multiplier has order $48$ with two nonzero orbits. Denote the three values by $U,V,W$, in the order zero, orbit of 1, orbit of 5. Each sums 95 signs and hence is odd and belongs to $[-95,95]$. Then
$$U+48(V+W)=-1,\qquad U^2+48(V^2+W^2)=9216-95=9121.$$
Parity gives $U\equiv-1\pmod{96}$, so $U=-1$ or $95$. The first possibility gives $V=-W$ and $V^2=95$, impossible. The second gives $V+W=-2$ and $V^2+W^2=2$, hence $V=W=-1$. The 95 signs at $z=0$ all equal one.

## Projection to 485 coordinates

Write $T(a,z)=\sum_{b\in C_{19}} f(a,b,z)$. At $z=0$ all five entries equal 19. For each $(a,z)$ the multiplier $2^{48}$ fixes $a,z$ and has order three modulo 19. The action on $b$ has one fixed point at zero and six orbits of length three. As $f$ is invariant, $T(a,z)\equiv f(a,0,z)\in\{1,-1\}\pmod3$. Each entry is odd.

For $z\ne0$, doubling on $C_5\times C_{97}$ has ten orbits of length 48. Each meets exactly once the ten points $(a,1),(a,5)$, $0\le a<5$. This follows from the two orbits on $C_{97}^\times$ and $2^{48}=1\pmod5$. Write $x_a=T(a,1)$ and $y_a=T(a,5)$. The preceding two projections and the norm yield
$$\sum_a x_a=\sum_a y_a=-1,\qquad x_0+y_0=-2,\qquad \sum_a(x_a^2+y_a^2)=154.$$
Indeed the total in row zero is $19+48(x_0+y_0)=-77$. The full norm is $5\cdot19^2+48\sum_a(x_a^2+y_a^2)=9216-19$. Each of the ten odd integers has absolute value at most 12 and is nonzero modulo three. The complete alphabet is therefore $\{-11,-7,-5,-1,1,5,7,11\}$.

Exactly 2,880 ordered pairs of columns from this alphabet satisfy the three displayed equations. Replicate the ten entries on their doubling orbits and put 19 at the five points with $z=0$. Of those pairs, 64 have the required correlation $-19$ at shift $(0,1)$. None of the 64 also has correlation $-19$ at $(1,1)$. This contradicts the projected difference counts and finishes the proof.

The standard-library verifier computes both thresholds directly. It enumerates all five-entry columns of sum $-1$, buckets them by squared norm and first entry, and pairs the complementary buckets. It constructs all 485 orbit labels explicitly and sums the multiplicities of unordered pairs of labels at each shift. The independent verifier expands the arrays and sums the shifted products with separate indexing. Both produce the counts 2,880, 64, 0. The Lean certificate proves that the two explicitly expanded degree-two polynomials and the finite moment constraints have no compatible column pair. The multiplier theorem, the reduction from a difference set, and the identification of the two polynomials with the array correlations are supplied by the written proof and the standalone verifiers.

## Reproduction

Run `python check.py` with Python 3. The script runs two independent exact enumerations. Its integer weighted-pair counter and its direct shifted-array summation both return 2,880 initial profiles, 64 after the first shift, and zero after the second. For the original theorem the status is **exact check, not lean checked yet**. Run `lake build` at the repository root to build all certificates. For a direct check of this file under the pinned toolchain run `lake env lean Proof.lean` from this folder. The printed axiom report for `CyclicHadamard9215.no_compatible_pair` contains only `propext`, `Classical.choice`, and `Quot.sound`.

Daniel Gordon's archived April 24, 2026 dataset lists the exact cyclic row `DS(9215,4607,2303,[9215])` as open. [La Jolla Difference Set Repository](https://zenodo.org/records/19740740)
