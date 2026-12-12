STATUS: PROVED

# Four binary powers and a smaller symmetry threshold for Gold maps

The numbers $5=2^0+2^2$ and $320=2^6+2^8$ agree modulo 315. In twelve positions both pairs have spacing two. Recovering the spacing alone suffices to recognize a Gold map.

## The result

Let $n\ge8$ and let $F$ be a quadratic almost perfect nonlinear (APN) map on the $n$-dimensional binary space. This means each equation $F(x+a)+F(x)=b$ for $a\ne0$ has at most two solutions. Take an odd positive integer $r$ satisfying at least one of

$$r>2^{\lfloor(3n+8)/5\rfloor},\qquad r^{12}>2^{7n+40}.$$

The graph of $F$ has an affine symmetry of order $r$ **if and only if** $r$ divides $2^n-1$ and $F$ is extended affine equivalent to a Gold power $x^{1+2^a}$ with $\gcd(a,n)=1$. Extended affine equivalence allows invertible affine changes of input and output and addition of an affine function. The order refers to a single transformation of the ambient space preserving the graph.

The key arithmetic statement holds for arbitrary divisors. For two pairs of positions on a circle of length $n$, with distinct endpoints within each pair and unequal cyclic lengths, set

$$R=\gcd(2^n-1,2^i+2^j-2^s-2^t).$$

Then $R<2^{\lfloor(3n+8)/5\rfloor}$ and $R^{12}\le2^{7n+40}$. We compare cuts of a circle, then take a norm using a fifth root of two. A separate argument forces irreducibility of the two linear actions already at $r>2^{\lfloor(7n+18)/12\rfloor}$.

In dimension twelve the previous threshold of 512 falls to 256. The additional divisors are 273, 315 and 455. The two possible Gold steps up to reflection are one and five. For sixty bits the threshold drops from $2^{41}$ to $2^{37}$.

## Sources and scope

This strengthens the [earlier order test](../apn-large-order/README.md), which supplies the polar reduction, the prime-moving argument and the three-term estimate. Dempwolff treats a prescribed cyclic order in the related setting of bilinear dual hyperovals. Bellini treats symmetries of prime order in dimension ten. These sources motivate the question. The inequality here is a separate theorem, with no claim to settle the full ten-dimensional classification. [Dempwolff, Proposition 1.2 and §3](https://doi.org/10.1016/j.ejc.2022.103679) · [Bellini, arXiv:2611.18358, Lemma 5](https://arxiv.org/html/2611.18358v1) · [Kaspers and Zhou, arXiv:2002.00673, Lemma 2.2 and Theorem 4.1](https://arxiv.org/abs/2002.00673) · [Yoshiara, Lemma 5](https://doi.org/10.1007/s10801-011-0309-1)

For prior work on rotation and signed weights see [Chien, Hong and Preparata on cyclic arithmetic codes](https://doi.org/10.1016/S0019-9958%2871%2990125-2), [van Lint on arithmetic codes](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982h/art.pdf) and [Sawada and Hartman on fixed-density necklaces](https://www.socs.uoguelph.ca/~sawada/papers/largest.pdf).

Use the notation

$$H(n)=\lfloor(3n+8)/5\rfloor,\qquad L(n)=\lfloor(7n+18)/12\rfloor.$$

We first prove the two bounds on $R$ in the statement above. The two positions within each edge are distinct. Their cyclic distance is the shorter of the two lengths around the circle.

If the edges share one vertex, cancel it. The gcd is $2^{\gcd(n,u-v)}-1$ for the remaining positions $u,v$, which is smaller than $2^{\lfloor n/2\rfloor}$. For the rest assume four distinct marks, signed positively on the first edge and negatively on the other.

## Comparing two cuts of the circle

List the four positive integer gaps in cyclic order. Let $a\le b\le c\le d$ denote the same lengths in increasing order, with multiplicity. Cutting just after a gap $g$ rotates the marked positions so that the next mark is at zero, and multiplies the signed binary sum by a unit modulo $R$. The last mark is at $n-g$. After multiplying the signed sum by $1$ or $-1$, its leading digit is $+1$. Write this oriented value as $F_g$, indexing by an occurrence whenever a length is repeated. It is odd and nonzero by binary uniqueness. In particular

$$R\le |F_d|<2^{n-d+1}.$$

Let $p_g$ be the length of the gap immediately preceding the chosen occurrence of $g$. The second-highest exponent of $F_g$ is $n-g-p_g$. For two different cuts $g\ge h$, the leading terms cancel in $D=2^{g-h}F_g-F_h$. The remaining terms from either cut are distinct powers with signs and with largest exponent at most $n-h-\min(p_g,p_h)$. Their absolute sum for each separate cut is strictly below twice that largest binary power. Consequently

$$R\mid D,\qquad |D|<2^{n-h-\min(p_g,p_h)+2}. \qquad (1)$$

When $g>h$, $D$ is odd. For equal lengths we need to show it is nonzero.

* If $a\ge2$, each rotated sum is already a signed binary expansion with no adjacent nonzero digits. Such finite expansions of signed integers are unique. Parity gives the zero or nonzero status of the bottom digit, reduction modulo four selects its sign when nonzero, and one divides by two to continue. Thus equality of the two oriented sums would mean a nonidentity rotation preserves the circular signed pattern up to sign. A sign-reversing rotation sends one edge to the other and preserves distance. A sign-preserving rotation must exchange the two marks of each edge because a nontrivial circle shift fixes no position. Both edges would then be antipodal. Both conclusions contradict the hypothesis.
* If $a=1,\ b\ge3$, take only cuts of length at least $b$. Each contains the unique adjacent signed pair without cutting through it. If the signs are opposite, the pair at $j,j+1$ reduces to one digit, since $2^{j+1}-2^j=2^j$. The resulting three digits have sign counts $2,1$. If the signs agree, replace $\pm(2^j+2^{j+1})$ by $\pm(2^{j+2}-2^j)$. The resulting four digits have sign counts $3,1$. The neighboring gaps were at least three, so the recoded digits are nonadjacent. Even when the adjacent pair included the last mark, its successor position still lies within the cut, since the cutting gap is at least three. This local replacement commutes with circular rotation and with reversing all signs. Uniqueness again shows that equal oriented sums would give a nonidentity rotation of the recoded pattern up to sign. The unequal counts preclude reversing the signs, and the unique digit of the minority sign precludes preserving them.

## Choosing the two comparisons

Suppose first that $a\ge2$, or that $a=1$ and $b\ge3$. Choose the two largest gaps $c,d$ for the first comparison. Both preceding gaps have length at least $a$, so (1) gives $R<2^{n-a-c+2}$. For a second comparison discard one occurrence of the shortest gap and the gap immediately following that occurrence. Each of the two remaining gaps has both its own length and its preceding length at least $b$. This remains true if the minimum is repeated, since then $a=b$. Formula (1) gives $R<2^{n-2b+2}$. All chosen cuts have length at least $b$, as needed for the adjacent-pair argument.

Put $T=\max(d+1,a+c,2b)$. The two comparisons and the single cut at $d$ yield $R<2^{n+2-T}$. Since $d\le T-1,\ a+c\le T,\ b\le T/2$, we have $n\le5T/2-1$. The first bound follows because $n+2-T$ is an integer.

If $a=1,\ b\le2$, then $2d\ge n-3$, and the raw bound at $d$ already gives $R<2^{\lfloor(n+5)/2\rfloor}$. For $n\ge9$ its exponent is at most $\lfloor(3n+8)/5\rfloor$, and both exponents equal six at $n=8$.

## A fifth-root norm


If the edges share one mark, $R\le2^{\lfloor n/2\rfloor}-1$, so suppose all four are distinct. Within this section write $L=\log_2 R$, $H=n/5$, and $\Delta=3H-L+2$. Label the successive gaps in order of increasing length $a\le b\le c\le d$, treating tied occurrences as separate labels in any order. For $a=1,\ b\le2$ the single cut after $d$ gives $L<(n+5)/2$, which suffices. In the other cases use the preceding bounds. A single cut after $d$ gives $L<n-d+1$. Comparing any two different gap occurrences $g,h$ of length at least $b$, with preceding lengths $p_g,p_h$, gives

$$L<n-\min(g,h)-\min(p_g,p_h)+2 .$$

This comparison holds even if the two gap lengths agree. The proof uses uniqueness of nonadjacent signed digits, recoding the unique adjacent pair first when $a=1,\ b\ge3$. Comparing $c,d$ and then the two cuts avoiding the shortest gap and its successor yields $a+c,2b<2H+\Delta$. Also $d<2H+\Delta$. Adding these bounds proves $\Delta>0$. Subtracting two at a time from $a+b+c+d=5H$ gives

$$2H-\tfrac32\Delta\le d,\ a+c\le2H+\Delta,\qquad H-2\Delta\le b\le H+\tfrac12\Delta .$$

We may assume $\Delta\le H/2$, since otherwise $L<n/2+2$. Rotate the four positions cyclically as convenient. For their integer positions $p_i$ and integer grid indices $h_i$, write $v_i=p_i-h_iH$ and $W=\max_i v_i-\min_i v_i$. Replacing $h_i$ by $h_i+5j$ and $p_i$ by $p_i+nj$ does not change $v_i$ or the cyclic mark. The indices may lie outside $0,\ldots,4$.

**Adjacent $a,b$.** Starting at $a$, the orders are $a,b,c,d$, $a,b,d,c$, $a,c,d,b$, $a,d,c,b$. For the first two compare cuts $c,d$. For the last two compare $b$ with its predecessor. In all four cases the sum of the two minima in the comparison is $b+c$. Hence $b+c\le2H+\Delta$, so $c\le H+3\Delta$. Assign target lengths $H,H,H,2H$ to $a,b,c,d$, respectively, and let $h_i$ count the cumulative number of steps of length $H$ from an initial mark. The deviations of the gaps from those targets sum to zero. The positive deviations total at most $(1/2+1/2+3+1)\Delta=5\Delta$. Thus the range of their partial sums is $W\le5\Delta$.

**Opposite $a,b$.** For the order $a,c,b,d$, rotate so the first mark precedes $a$. For $a,d,b,c$, start before $d$. In either case three positions are $0,u,u+b$, with $u=a+c$ or $u=d$, respectively. Match them to $0,2H,3H$. Both nonzero deviations have absolute value at most $3\Delta/2$, since $u+b=5H-(d\ \text{or}\ a+c)$. Their difference is $b-H$, of absolute value at most $2\Delta$. Hence the three deviations lie in an interval of width at most $2\Delta$. Choose the fourth index $h_i$ so its deviation lies within $H/2$ of the midpoint of that interval. The total width is at most $\max(2\Delta,H/2+\Delta)=H/2+\Delta$. This step includes choices across the wrap at zero.

## A nonzero norm divisible by the gcd

Let $\epsilon_i$ be the original two positive and two negative signs at the rotated marks. Set $B_i=5p_i-nh_i=5v_i$ and $B_*=\min B_i$. These are integers and $\max B_i-B_*=5W$.

If $5\nmid n$, let $u$ be the inverse of five modulo $n$. In arithmetic modulo $R$, the unit $z=2^u$ satisfies $z^5=2$ and $z^n=1$. Thus $G(z)=0\bmod R$, where

$$G(T)=\sum_i\epsilon_iT^{B_i-B_*},$$

since multiplication by $z^{B_*}$ gives the original signed sum. The $B_i$ are distinct: equality would imply $5(p_i-p_j)=n(h_i-h_j)$, and hence identical cyclic marks. At the real root $\alpha=2^{1/5}$, collect the terms of $G(\alpha)$ according to their exponents modulo five. In each nonempty class the coefficient is a nonzero signed sum of distinct binary powers. Since $T^5-2$ is Eisenstein at two, $1,\alpha,\ldots,\alpha^4$ are linearly independent over the rationals. Consequently $G(\alpha)\ne0$, and $G$ is nonzero at all five conjugates of $\alpha$.

The integer resultant of $T^5-2$ and $G$ is divisible by $R$, since it is an integer polynomial combination of the inputs evaluated at the common root $z\bmod R$. As a product over the five complex roots its absolute value is at most $\left(4\cdot 2^W\right)^5$. This gives $L\le5W+10$.

If $5\mid n$, now $H$ and the $v_i$ are integers. Put $x=2^H,\ v_*=\min v_i$, and combine the at most four terms

$$J(T)=\sum_i\epsilon_i\,2^{v_i-v_*} T^{\,h_i\bmod 5}.$$

We have $J(x)=0\bmod R$ since $x^5=2^n=1\bmod R$. Within a group of equal grid indices modulo five, the powers in the coefficients are distinct: equal $v_i$ in that group would force equal positions modulo $n$. Thus $J$ is nonzero. Its degree is at most four and it has at most four nonzero coefficients, so the irreducible polynomial $\Phi_5(T)=T^4+T^3+T^2+T+1$ cannot divide it. If $J(1)\ne0$, the resultant with $T^5-1$ is nonzero and gives $L\le5W+10$ as above.

When $J(1)=0$, the positive coefficient powers and the negative coefficient powers have the same multiset of exponents. This follows by binary uniqueness. If two powers on one side coincide, their sum is a single power and the other two must coincide as well. In the opposite-gap case the fourth deviation therefore equals one of the three already in a common interval of width $2\Delta$, giving $W\le2\Delta$. In the adjacent case retain $W\le5\Delta$. Since $x^5-1=(x-1)\Phi_5(x)$, we have

$$R\le(x-1)\gcd(\Phi_5(x),J(x))  \le (x-1)|\operatorname{Res}(\Phi_5,J)| < 2^{H+4W+8}.$$

These estimates require only common roots modulo the integer divisor, so they cover composite $R$.

## Substitution

In the opposite-gap case the ordinary norm bound gives

$$L\le5(H/2+\Delta)+10=n/2+5\Delta+10, \qquad 6L\le7n/2+20 .$$

In the adjacent case it gives $26L\le15n+60$. With $J(1)=0$, the corresponding bounds are $9L\le5n+24$ in the opposite case and $21L\le61n/5+48$ in the adjacent case. Each is at most $L\le7n/12+10/3$ after division. The previously discarded easy cases also satisfy this bound.

## Irreducibility at the lower threshold

Suppose a quadratic APN graph in binary dimension $n\ge8$ admits an affine symmetry of odd order $r>2^{L(n)}$. We show that both induced linear actions are irreducible. We use the polar reduction, prime-moving estimate, signed rotation lemma and three-mark bound in the [earlier proof](../apn-large-order/README.md).


Work over the binary field. Write $B$ for the alternating bilinear polar of $F$. For every $x\ne0$ the kernel of $B(x,\cdot)$ is precisely $\lbrace 0,x\rbrace$. By the polar reduction the symmetry induces a pair $(A,C)$ satisfying $B(Ax,Ay)=CB(x,y)$ with $A$ of order $r$ and $C^r=1$. We use the prime-moving argument of the earlier article. It applies because $L(n)\ge n/2$. There is an irreducible input $U$ of dimension $k>n/2$ carrying the whole order, so $r\mid 2^k-1$. On $U$ take field coordinates with $A$ multiplication by $\omega$ of order $r$. Let $W$ be the invariant complement and put $w=n-k$. Then

$$k>L(n),\qquad k\ge7,\qquad 7w<5k.$$

### A matching output

Extend scalars to an algebraic closure to speak of eigenvectors. Both actions are semisimple since $r$ is odd. Index the eigenlines in $U$ by the conjugates $\omega^{2^i}$ for $0\le i<k$. A pair of these lines with nonzero polar image must have distinct indices, by alternation. Its image has eigenvalue $\omega^e$ with $e=2^i+2^j$ and field degree $d$ dividing $k$. Call a pair antipodal if $|i-j|=k/2$.

For a non-antipodal pair $g=\gcd(r,e)\le 2^{\lfloor k/4\rfloor}+1$. Indeed, if $g>1$, then $2^{|i-j|}\equiv-1\bmod g$. Write the order of two modulo $g$ as $2l$. The half-order power equals $-1$ because it is the unique involution in the cyclic group generated by two. Thus $|i-j|$ is an odd multiple of $l$ and $2l\mid k$. The case $2l=k$ would make the pair antipodal. It follows that $l\le k/4$ and $g\mid 2^l+1$. If $d<k/2$, then $d\le k/3$ and

$$r\le(2^{\lfloor k/3\rfloor}-1)(2^{\lfloor k/4\rfloor}+1) <2^{\lfloor k/3\rfloor+\lfloor k/4\rfloor+1}\le2^{L(n)}.$$

Consequently every non-antipodal pair with nonzero image has degree $k$ or $k/2$. Antipodal eigenvalues lie in the subfield of degree $k/2$ when $k$ is even.

Suppose none has degree $k$. There is a pair with nonzero image since $B$ restricted to $U$ has rank $k-1$ in any nonzero direction in $U$. Thus $k$ is even and all the images have eigenvalues in the subfield of degree $k/2$. Write $Q=2^{k/2}$. Each such exponent is divisible by $D=r/\gcd(r,Q-1)$, which exceeds four since $L(n)\ge k/2+2$ and $r>2^{L(n)}$. The same half-order argument modulo $D$ gives a common divisor $l>1$ of $k$ and of **every** separation with nonzero polar image. The inequality $l>1$ follows because $l=1$ would give $D\mid3$.

Take $\alpha\in\mathbb F_{2^l}$ outside the binary field. Multiplication by $\alpha$ on $U$ acts on eigenline $i$ by $\alpha^{2^i}$, since $\omega$ generates the field and $\alpha$ is a binary polynomial in $\omega$. The two scalar factors on each surviving pair coincide. Expanding $B(x,\alpha x)$ in this basis therefore gives zero, since the two cross terms cancel and the diagonal terms vanish. For nonzero binary-space $x\in U$, the vectors $x,\alpha x$ are independent over the binary field, contradicting the kernel condition.

We have proved that an output summand $U'$ of degree $k$ occurs, with eigenvalues conjugate to one of these $\omega^e$. It is unique since $2k>n$. Call its invariant complement $W'$.

### A complement would have one constituent

Suppose $w>0$. Choose any irreducible summand $Z$ of $W$ with eigenvalue order $s$ and dimension $t$. Its eigenvalues lie in $\mathbb F_{2^k}$, since $s\mid r\mid2^k-1$. In particular $t\mid k$ and $s\le2^t-1$, including the trivial character of dimension one.

For a fixed nonzero $z\in Z$, $B(\cdot,z)$ is injective on $U$. Its image cannot lie in $W'$ since $k>w$. Thus on extending scalars there is a pair of eigenvectors with nonzero image projected to $U'$. For an eigenvalue $\lambda$ on $Z$ and distinct $a,b$ modulo $k$ this gives

$$\omega^{2^i}\lambda=\omega^{2^a+2^b},\qquad  r/s\mid 2^a+2^b-2^i.$$

By the earlier three-mark bound $r/s<2^j$ for an integer $j\le(k+3)/2$. Here one may take $j=k/2+1$ for even $k$ and $j=(k-1)/2+2$ for odd $k$. A coincidence of opposite marks forces $r/s=1$, which also satisfies the bound. Thus $r<2^{j+t}$. If $5t\le k$ then $j+t\le 7(k+t)/12+3/2$, and integrality gives $j+t\le L(n)$, impossible. Since $t\mid k$ and $t<k$, this leaves only $k/2,k/3,k/4$.

If there are at least two summands, counting multiplicities, then $w\ge k/2$ and the smallest $t$ is at most $k/3$ because $w<k$. It gives $j+t\le5k/6+3/2\le 7(k+w)/12+3/2$, the same contradiction. Hence $W=Z$ and $w=t$.

### Comparing the two pure images

The eigenvalues on $W$ lie in $\mathbb F_{2^t}$, so the span of $B(W,W)$ lies in $W'$ and has dimension at least $t-1$ by fixing any nonzero direction in $W$. All eigenvalues on $W'$ therefore belong to that field. Indeed the quotient by this span has dimension at most one, and a one-dimensional invertible binary action is trivial. A mixed product of an eigenvalue of degree $k$ on $U$ with a nonzero element of $\mathbb F_{2^t}$ lies outside this subfield. Thus $B(U,W)$ has zero projection onto $W'$.

Now fix a nonzero direction in $U$. Its full polar image has dimension $n-1$, so the projection to $W'$ has dimension at least $t-1$. Hence the projected span of $B(U,U)$ has dimension at least $t-1$ as well. Here $t\ge2$ because $k\ge7$. Any pair giving a nonzero projection to $W'$ must be antipodal, because otherwise its order gives

$$r\le(2^t-1)(2^{\lfloor k/4\rfloor}+1)<2^{t+\lfloor k/4\rfloor+1}\le2^{L(k+t)}$$

using $t\le k/2$. Thus $k$ is even and the eigenvalues of the projected pure image are conjugates of the norm $\mu=\omega^{Q+1}$ for $Q=2^{k/2}$.

If $k=3t$, then $\mu$ lies in the intersection of the subfields of degrees $t$ and $k/2$, which has degree $k/6$. This gives $r\le(Q+1)(2^{k/6}-1)<2^{k/2+k/6+1}\le2^{L(k+t)}$. If $t=2$ then $k=8$ and $r\le(2^4+1)(2^2-1)=51<2^{L(10)}$. This leaves $k=2t$ or $4t$ with $t\ge3$.

### Lifting the mixed equality

Put $p=k/2$ and $q=2^t$. Since $Q-1$ and $Q+1$ are coprime and $r\mid Q^2-1$, define

$$r_-=\gcd(r,Q-1)=\operatorname{ord}(\mu),\qquad r_+=\gcd(r,Q+1),\qquad r=r_-r_+.$$

The presence of $\mu$ in the subfield of degree $t$ implies $r_-\mid q-1$. The mixed equality with $\lambda\in\mathbb F_q$ gives $r_+\mid 2^a+2^b-2^i$ since $q-1\mid Q-1$. Write $S(h)=1+2^{\lfloor h/3\rfloor}+2^{\lfloor2h/3\rfloor}$. For $h\ge3$, $S(h)<2^{\lfloor2h/3\rfloor+1}$ since the two smaller terms sum to less than the largest. The following integer inequalities use $k>L(k+t)$.

$$L(k+t)-t\ge\lfloor2p/3\rfloor+1,\qquad L(k+t)-p\ge\lfloor2t/3\rfloor+2.$$

For the first, subtract $k/3$ from $(7k-5t+18)/12$ and use $2t\le k$. For the second, subtract $2t/3$ from $(k+7t+18)/12$ and use $k-t\ge6$. In case $k=4t$ the latter is immediate, and in case $k=2t$ the inequality $k>L(k+t)$ already implies $t>6$. It follows that $r_+>2^{L(k+t)-t}>S(p)$ and $r_->2^{L(k+t)-p-1}>S(t)$.

Fold the mixed congruence at $p$, changing sign on wrap since $2^p\equiv-1\bmod Q+1$. Rotate the three positions by the earlier rotation lemma, allowing repetitions and again changing signs on wrap. The signed value is divisible by $r_+$ and bounded in absolute value by $S(p)$. It is zero. Undo the rotation modulo $Q+1$ to recover the original congruence now modulo the full $Q+1$.

Multiply by the inverse of $2^i$ modulo $Q+1$ to get $2^A+2^B\equiv1$ with distinct $A,B$ modulo $2p$. Fold each power to a signed power of magnitude at most $Q/2$. Their sum lies between $-Q$ and $Q$, so it is either $1$ or $-Q$. The latter needs both positions equal to $2p-1$. To sum to one, the smaller magnitude must be one by parity and the other must be two. Thus the two terms are $-1$ and $2$, or $\lbrace A,B\rbrace =\lbrace p,1\rbrace$. This positional information, now taken modulo $k=2p$, gives $\lambda=\mu^{2^i}$ by the original mixed equality.

The two invariant subspaces of $W'$ obtained from the pure images each have dimension at least $t-1$. They intersect nontrivially since $t\ge3$. A common eigenvalue over the algebraic closure must be both a conjugate of $\mu$ and a product of two distinct conjugates of $\lambda$, by alternation on the irreducible $W$. Since $\lambda$ is itself conjugate to $\mu$, this would give $r_-\mid 2^u+2^v-2^j$ with $u\ne v$ modulo $t$. Rotate on the circle of length $t$ without sign changes. The resulting integer is nonzero by binary uniqueness and has absolute value at most $S(t)<r_-$. This last contradiction proves $w=0$.

### From irreducibility to the Gold criterion

At $r>2^{H(n)}$ both actions are now irreducible. In field coordinates their multipliers are fixed, so every two-bit monomial present in the quadratic part has the same residue modulo $r$, as proved by comparing monomials in the earlier article. The first four-mark bound forces their cyclic lengths to agree. Thus, up to an affine summand, $F(x)=P(x^{1+2^a})$ with $P$ a binary linear map. The polar span is full, hence $P$ is invertible. The kernel condition in direction one forces $\gcd(a,n)=1$. Conversely each Gold power accepts every divisor of $2^n-1$ by scalar multiplication on the graph. EA changes conjugate these symmetries.

The fifth-root bound gives exactly the same implication whenever $r^{12}>2^{7n+40}$, since $12L(n)\le7n+18$. The power condition is literal. Rounding the exponent down after taking the twelfth root would require an additional argument.


## Verification

Run `python check.py` here. The script checks 98,504 signed configurations in dimensions 8 through 32, including 438 with a vanishing linear factor. It checks 32,465 pure and 1,370,703 mixed cases through degree 120 by integer gcds. Of 66 surviving mixed cases, none survive the norm comparison. The three twelve-bit orders have 66, 60 and 63 distinct residues, respectively, and no unequal spacings within a residue. The unbounded claims follow from the written proof.

Run `lake build` from the project root. Lean checks eleven supporting statements, including the dimension and exponent inequalities, the scaled arithmetic of the determinant bounds, the rank overlap inequality and the collision modulo 315. The complete theorem is not Lean checked yet.
