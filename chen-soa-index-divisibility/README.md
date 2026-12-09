STATUS: PROVED

# A factor bound for strong orthogonal arrays when the alphabet does not divide the index

On 24 runs, an experiment can fit eleven four-level factors if every ordered pair must cover a $4\times2$ grid evenly. A twelfth factor is impossible. On 40 runs the corresponding maximum is nineteen.

Guanzhou Chen conjectured that whenever $N\equiv8\pmod{16}$, a four-level strong orthogonal array of strength $2+$ has strictly fewer than $N/2$ factors. This is the unnumbered conjecture following Tables 5.1 and 5.2 in §5.3.3 of his 2023 dissertation, printed page 103. Chapter 5 reports joint work with Boxin Tang. The sources are identified by page and journal DOI. No arXiv identifier was located. [Chen’s dissertation, p. 103](https://www.sfu.ca/content/dam/sfu/stat-actsci/Graduate/2020-2024/Chen-Guanzhou_PhD_Thesis.pdf#page=114) · [Chen and Tang, *Using nonregular designs to generate space-filling designs*](https://doi.org/10.1016/j.jspi.2022.04.007)

**Full proof, Lean checked.** Let $s\ge2$ and $u\ge1$ be integers. Suppose an array has $N=s^3u$ runs and $m$ factors with $s^2$ levels each. Write the level of factor $i$ as two base-$s$ digits $(c_i,f_i)$. For every ordered pair $i\ne j$, require each of the $s^3$ possible triples $(c_i,f_i,c_j)$ to occur exactly $u$ times. If $s\nmid u$, then

$$m\le s^2u-1.$$

The choice $s=2$ gives Chen’s conjecture for every odd $u$. The theorem also covers composite alphabets such as $s=12,u=6$, where every prime divisor of $s$ divides $u$. Repeated rows are allowed. [Definition of strength two plus](https://doi.org/10.1214/17-AOS1555)

## Proof

If the bound fails, retain exactly $m=s^2u$ factors. Discarding factors preserves every remaining ordered grid. Regard a function of the runs as a vector in $\mathbb R^N$.

Take the constant vector $\mathbf1$ and, for each factor $i$, the $s-1$ vectors $s\mathbf1_{c_i=a}-1$ for $0\le a<s-1$. Summing the mixed-cell counts shows that each coarse level occurs $s^2u$ times and each cross-factor pair of coarse levels occurs $su$ times. Thus the constant vector and the contrast spaces for different factors are mutually orthogonal. Within one factor the Gram matrix is $N(sI-J)$, where $J$ is the all-ones matrix of size $s-1$. It acts by $N$ on constants and by $Ns$ on their orthogonal complement. The coarse vectors together have rank $1+(s-1)m$.

Now give each factor one further contrast

$$v_i=\mathbf1_{c_i=0}\bigl(s\mathbf1_{f_i=0}-1\bigr).$$

Its entries sum to zero on its support, both overall and after fixing any other coarse digit, by the ordered mixed-cell counts. Consequently $v_i$ is orthogonal to every vector in the coarse system. Its squared norm is $s^2(s-1)u$. For $i\ne j$, there are $su$ runs with $c_i=c_j=0$. In this set $f_i=0$ and $f_j=0$ each occur $u$ times, by applying the grid condition in the two orders. If both vanish on $h_{ij}$ runs, then

$$\langle v_i,v_j\rangle=s^2h_{ij}-su.$$

Put $g=\gcd(s,u)$, $a=s/g$ and $b=u/g$. The hypothesis $s\nmid u$ gives $a>1$. Dividing the fine Gram matrix by $sg$ produces an integer matrix $G$. Its diagonal is $a(s-1)u$ and its off-diagonal entries are $ah_{ij}-b$. Choose a prime $p\mid a$. Since $\gcd(a,b)=1$, reduction modulo $p$ gives $G=b(I-J)$ with $b$ nonzero. Here $J$ has size $m=s^2u$, so $J^2=mJ=0$ over $\mathbb F_p$. The identity $(I-J)(I+J)=I$ implies $\det G\ne0$ over the integers. The $m$ fine contrasts are therefore independent over $\mathbb R$.

Together the coarse and fine systems would supply $1+(s-1)m+m=1+sm=N+1$ independent vectors in $\mathbb R^N$. This proves the bound.

## Verification

Run `python check.py` in this folder with Python 3.10 or later. It constructs doubled Paley examples that attain the bound at 8, 24 and 40 runs and counts every cell directly. The 16-run example has even index and nine factors. Five additional arrays test the Gram entries and reduced determinants for composite alphabets. The $s=8,u=4$ test has only three factors, so its reduced determinant is zero as predicted by $\det(I-J)=1-m$. The proof uses $m=s^2u$ at the contradiction step. [Exact verifier](check.py)

```text
24 runs, 11 factors, 880 ordered cells, count per cell = 3
40 runs, 19 factors, 2736 ordered cells, count per cell = 5
16 runs, 9 factors, 576 ordered cells, count per cell = 2
s=12 u=6 rows=10368 factors=4 ordered cells=20736 gcd=6 prime=2 reduced determinant=1
```

Run `lake build` at the repository root. `ChenSOA.General.factor_bound` proves the divisibility theorem directly from the ordered counts. `ChenSOA.General.chen_four_level_conjecture` proves $m<N/2$ from $N\bmod16=8$ and the same counts. All eight printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The explicit designs above are checked by Python. [Lean proof](Proof.lean)

Jiang, Wang and Sun ask for tight general upper bounds in their conclusion. Tian and Xu study discrepancy for a class of arrays that includes these designs. Their Table 4 uses six full levels and three coarse levels. A December 9, 2026 search of the source titles, the conjectured run congruence, alphabet and index divisibility, stratum and ordered orthogonal arrays, and later citations found no earlier proof of Chen’s conjecture or the general inequality above. [Jiang, Wang and Sun](https://doi.org/10.1007/s11425-023-2300-6) · [Tian and Xu](https://doi.org/10.1093/jrsssb/qkaf055)
