STATUS: PROVED

# No cocyclic Hadamard matrix of the second form in Conjecture 5.1(a)

For every prime $p>3$, let $W,X,Y,Z$ be any four $p\times p$ circulant matrices with all entries in $\{-1,1\}$. Then the following $4p\times4p$ matrix cannot have mutually orthogonal rows:

$$
\begin{pmatrix}
W&X&Y&Z\\
X&-W&Z&-Y\\
Y^\top&Z^\top&-W^\top&-X^\top\\
Z^\top&-Y^\top&-X^\top&W^\top
\end{pmatrix}.
$$

This proves the second nonexistence assertion in Conjecture 5.1(a) of Santiago Barrera Acevedo, Padraig Ó Catháin and Heiko Dietrich, for the actions $(\tau,\iota)$. The paper tabulated the prime block lengths through 13. The separate first assertion, for $(\tau,\tau)$, has earlier abelian nonexistence results. Part (b) asks an existence question for another array. [Journal paper, p. 639](https://users.monash.edu/~heikod/files/CHM4p.pdf#page=13) · [arXiv:1904.11460, p. 8](https://arxiv.org/pdf/1904.11460#page=8) · [Bailera, Borges and Rifà, Propositions 3.7 and 3.21](https://arxiv.org/abs/1808.08747)

**A small case shows the obstruction.** At $p=17$, orthogonality would force the sum of two first-shift autocorrelations to be divisible by 17. The row-sum bound limits the possible totals to $-30,-26,\ldots,26$. None is divisible by 17. The same divisibility gives a contradiction for every prime in the conjecture.

## Verification

Lean checks the universal assertion on the actual block matrix built from four arbitrary sign words. Its main theorem is `Cocyclic51.no_second_array`. The standalone Python checker enumerates the smaller arrays and the possible autocorrelation totals at 17. At block length 4 it finds 640 arrays among 65,536 ordered inputs. At block length 5 it finds zero among 1,048,576. [Lean theorem](Proof.lean) · [Exact verifier](check.py)

Run `python check.py` in this folder and `lake build` at the repository root.

## Proof

Let $p>3$ be prime. Identify each circulant integer matrix with a polynomial in the cyclic shift. The ring is $R=\mathbb Z[T]/(T^p-1)$. Multiplication is cyclic convolution, transpose is the involution $T\mapsto T^{-1}$, denoted by a star, and evaluation at $T=1$ gives the common row sum.

Suppose the second array in Conjecture 5.1(a) is Hadamard. Its top block row is $(W,X,Y,Z)$, and its bottom block row is $(Z^*,-Y^*,-X^*,W^*)$. The diagonal and the top-right blocks of its row Gram matrix give

$$
WW^*+XX^*+YY^*+ZZ^*=4p,\qquad WZ=XY.
$$

The second identity follows because that block is twice $WZ-XY$ over the integers. The right side of the first identity is $4p$ times the multiplicative identity of $R$.

**One factor is invertible.** Write $w,x,y,z$ for the four row sums. Each is odd, and $w^2+x^2+y^2+z^2=4p$. In particular $0<|w|<p$. Multiplying the first identity by $WW^*$ and using $WZ=XY$ gives

$$
(WW^*+XX^*)(WW^*+YY^*)=4pWW^*.
$$

At $T=1$ the right side becomes $4pw^2$, divisible by $p$ exactly once. Exactly one of the integers $w^2+x^2$ and $w^2+y^2$ is therefore nonzero modulo $p$.

Reduce the polynomial identity in $R_p=\mathbb F_p[T]/(T^p-1)$. Every element $f$ of this ring satisfies $f^p=f(1)$ by the binomial theorem in characteristic $p$ and the relation $T^p=1$. An element with nonzero row sum is consequently invertible. The product above is zero in $R_p$, so the other factor vanishes. There is a block $U\in\{X,Y\}$ for which

$$
WW^*+UU^*=0\quad\text{in } R_p.
$$

**The coefficient at one cyclic shift cannot vanish.** In a circular binary sign word, the number $d$ of adjacent changes of sign is even. Indeed, the product of the $p$ adjacent sign products is one. Its first-shift autocorrelation is $p-2d\equiv p\pmod4$. The coefficient at one cyclic shift of $WW^*+UU^*$ is thus an even integer congruent to $2\pmod4$, between $-2p$ and $2p$. Since it is divisible by the odd prime $p$, it must equal $2p$ or $-2p$. The latter would require alternating signs around an odd cycle. The former requires every adjacent pair in $W$ to agree, so $|w|=p$. Then $w^2=p^2>4p$, a contradiction.

This proves the second nonexistence assertion for every prime in the authors' stated range. The proof uses only the two block equations and the binary sign condition. Part (b) concerns a different array. [Barrera Acevedo, Ó Catháin and Dietrich, Conjecture 5.1](https://users.monash.edu/~heikod/files/CHM4p.pdf#page=13)
