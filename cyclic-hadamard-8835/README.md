STATUS: PROVED

# No cyclic Paley–Hadamard difference set at period 8,835

There is no set of 4,417 residues modulo 8,835 for which every nonzero residue occurs exactly 2,208 times as an ordered difference. Equivalently, every periodic word of 8,835 signs has a nonzero shift whose autocorrelation differs from −1.

Leonard D. Baumert and Daniel M. Gordon listed this parameter set as open in Table 5 of arXiv:math/0304502. It is one finite case of a conjecture of Hong-Yeop Song and Solomon W. Golomb about the possible periods of cyclic Hadamard difference sets. Their general conjecture remains open. Gordon’s cyclic database still listed this case as open in its April 2026 release. [Baumert and Gordon, Table 5](https://arxiv.org/abs/math/0304502) · [Song and Golomb](https://coding.yonsei.ac.kr/publications/international_journal/pdf/1266song.pdf) · [Gordon’s group-specific database](https://zenodo.org/records/19740740)

## Proof

Put $v=8835=15\cdot19\cdot31$. Suppose $D\subseteq\mathbb Z/v\mathbb Z$ is a $(v,4417,2208)$ difference set. Its order is $4417-2208=47^2$. By the classical multiplier theorem, multiplication by $47$ takes $D$ to a translate. This follows from Baumert and Gordon's Theorem 3.2 with the full divisor $w=v$ because $47$ is coprime to $v$ and is the only prime dividing the difference-set order. Since $\gcd(46,v)=1$, translating $D$ makes multiplication by $47$ fix it. [Baumert and Gordon, Theorem 3.2](https://arxiv.org/pdf/math/0304502#page=5)

Let $f=2\mathbf{1}_D-1$. It takes values in $\{-1,1\}$, sums to $-1$, and has periodic autocorrelation $-1$ at each nonzero shift by expanding the product. Conversely, for any length-$v$ sign sequence with these autocorrelations the square of its sum is $v-(v-1)=1$. Change its sign if necessary to obtain sum $-1$. Its positive support then has size $4417$, and expansion at every nonzero shift gives exactly $2208$ positive pairs. Thus the two nonexistence assertions are equivalent.

**Lemma 1.** Let $a_y=\sum_{t\equiv y\pmod{15}} f(t)$. Then $a_0=5$.

For every divisor $m$ of $v$, write $s_j=\sum_{t\equiv j\pmod m} f(t)$ and $h=v/m$. In the autocorrelation of $s$ at shift $d$, group the original pairs by their difference modulo $v$. Exactly $h$ shifts of $f$ occur. Thus the shift-zero autocorrelation is $v+1-h$, and the value at every other shift is $-h$. The entries of $s$ sum to $-1$ and are constant on the multiplier orbits.

At both $m=3$ and $m=5$ the multiplier generates the whole unit group. Write $u$ for the zero entry and $w$ for each nonzero entry. Subtracting a nonzero-shift correlation from the zero-shift one gives $(u-w)^2=v+1=94^2$. Also $u-w\equiv-1\pmod m$. These identities select the negative sign at $3$ and the positive sign at $5$. The zero and nonzero entries are therefore $(-63,31)$ at $3$ and $(75,-19)$ at $5$.

Modulo $15$ the five orbits of multiplication by $47\equiv2$ have respective least elements $0,1,3,5,7$ and sizes $1,4,4,2,4$. Write their common signed counts as $A,B,C,D',E$ in that order. Each is odd since $589=v/15$ is odd. Summing the zero class modulo $3$, the zero class modulo $5$, and the class $1$ modulo $5$ gives

$$
A+4C=-63,\qquad A+2D'=75,\qquad B+C+E=-19.
$$

The diagonal correlation equation reads $A^2+4(B^2+C^2+E^2)+2D'^2=8247$. Substitute the three displayed linear relations, and use $2(B^2+E^2)=(B+E)^2+(B-E)^2$. This gives

$$
x^2+15z^2=188^2,\qquad x=(15A-187)/4,\qquad z=B-E.
$$

Here $x$ is integral because $A\equiv1\pmod4$, and $z$ is even. Hence $|z|\le48$. Testing the 25 even values $|z|=0,2,\ldots,48$ for a perfect square $188^2-15z^2$ gives precisely $(|z|,|x|)=(0,188),(48,28)$. Of the four signed possibilities for $x$, only $-28$ satisfies $15\mid187+4x$. Thus $A=(187+4x)/15=5$. The [standalone verifier](check.py) also checks the original autocorrelation equations directly.

**Lemma 2.** For every $y$, the signed count $a_y$ is nonzero modulo $5$.

The multiplicative orders of $47$ modulo $15,19,31$ are $4,9,5$, respectively. They are pairwise coprime. In the coordinates $\mathbb Z/15\times\mathbb Z/19\times\mathbb Z/31$, powers of the multiplier therefore act on each factor alone by the full cyclic group it generates there. Fix the first coordinate $y$. On each row with second coordinate $j$, the sum over the last coordinate is congruent modulo $5$ to the sign at last coordinate zero, because all nonzero last coordinates occur in orbits of length $5$. This row sum is constant on each orbit of second coordinates. There are three such orbits, of lengths $1,9,9$. Consequently $a_y$ modulo $5$ is one of the residues $e_0+9e_1+9e_2$ for three signs $e_i$. This is congruent to $e_0-e_1-e_2$, which is one of $-3,-1,1,3$. None is zero modulo $5$.

Lemmas 1 and 2 contradict each other for $y=0$, proving nonexistence.

## Exact verification

From this folder run `python check.py`. The verifier prints the following line.

```text
period 8835, two signed profiles, zero fiber 5, allowed residues 1 2 3 4 modulo 5
```

Run `lake build` from the repository root. [Proof.lean](Proof.lean) proves both the difference-set and sign-sequence statements in full. It derives and applies the multiplier on the cyclic group of order 8,835, projects every shift, checks the five orbit sizes and excludes every putative signed sequence. The two final axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. Lean uses one minus twice the indicator, so its forced sum on the zero fiber is −5. The verifier uses the opposite global sign. Both imply divisibility by five.
