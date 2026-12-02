STATUS: DISPROVED (counterexample)

# Inequivalent base sequences give equivalent Hadamard matrices

Dragomir Ž. Đoković asked whether two inequivalent base sequences in $`BS(n+1,n)`$ always give inequivalent Hadamard matrices under his construction (3.2). **The answer is no, already at $`n=4`$.** The two inputs below are inequivalent, yet signed permutations of the rows and columns match all 1,296 entries of their output matrices. The question is unnumbered and appears immediately after Table 1 is discussed in §3 of arXiv:1002.4008. [Original question, published p. 799](https://www.m-hikari.com/imf-2011/17-20-2011/djokovicIMF17-20-2011.pdf#page=5) · [Author's preprint](https://arxiv.org/abs/1002.4008)

```text
             A       B       C      D
first      -++++   +---+   +-++   +-++
second     +-+++   --+++   ++-+   ++-+
```

Here is a short way to tell the inputs apart. In each, select the long row whose four adjacent pairs have unequal numbers of matches and mismatches. In the first input that row is $`A`$. In the second it is $`B`$. Look two places apart in each selected row. The first has two matching pairs and the second has one. This distinction survives all five types of input equivalence.

The same failure occurs at every even binary Golay length $`n\ge4`$, including every power of two from four onward. For any Golay pair $`P,Q`$ at that length, either $`Q`$ or its reversal gives two inequivalent base inputs whose output arrays differ by explicit signed row and column permutations. A Golay pair consists of two sign words whose aperiodic autocorrelations sum to zero at every positive shift. The two outputs have order $`4(2n+1)`$.

## Verifying the inputs

For a sign word $`X`$ of length $`k`$, let $`N_X(t)=\sum_{i=0}^{k-t-1}X_i X_{i+t}`$ at positive shift $`t`$. A base sequence is a quadruple for which these four aperiodic correlations sum to zero at every positive shift. In the order $`t=1,2,3,4`$, the correlations of the two long rows and of either short row are as follows.

```text
first     A (2, 1, 0,-1)   B (0,-1,-2, 1)   C=D (-1,0,1,0)
second    A (0, 1, 0, 1)   B (2,-1,-2,-1)   C=D (-1,0,1,0)
```

At each of the four lags, the entries for $`A`$ and $`B`$ and two copies of the entry for the short row sum to zero. For larger shifts all four correlations vanish.

The five types of elementary operation are negating one word, reversing one word, interchanging the two words of either equal length, interchanging quad symbols 4 and 5 in the short pair, and alternating the signs of all four words simultaneously. Negation and reversal preserve each word's autocorrelations. Alternation multiplies $`N_X(t)`$ by $`(-1)^t`$. Thus

```math
I=N_A(1)^2 N_A(2)+N_B(1)^2 N_B(2)
```

is unchanged by every elementary operation. The short-pair operation acts on $`C,D`$ alone. The values are $`+4`$ and $`-4`$, so the inputs are inequivalent. The adjacent-pair test in the opening is the same calculation in terms of sign matches. [Đoković's definition, §3](https://arxiv.org/pdf/1002.1414#page=6) · [Classification erratum](https://doi.org/10.1155/2010/842636)

## Matching the outputs

Write the four length-nine words in the prescribed order as $`A\Vert C`$, $`A\Vert(-C)`$, $`B\Vert D`$, and $`B\Vert(-D)`$. Let $`Z_k`$ be the circulant whose first row is word $`k`$, numbered from zero, and let $`R`$ reverse the nine indices. The exact output array of (3.2) is

```math
H=\begin{pmatrix}
 Z_0&Z_1R&Z_2R&Z_3R\\
 -Z_1R&Z_0&-RZ_3&RZ_2\\
 -Z_2R&RZ_3&Z_0&-RZ_1\\
 -Z_3R&-RZ_2&RZ_1&Z_0
\end{pmatrix}.
```

Let $`H`$ and $`K`$ denote the first and second outputs. Write an index as $`9u+x`$ with $`0\le u<4`$ and $`0\le x<9`$. With positions numbered from zero, take the following four lists.

```text
block permutation pi       2   1   3   0
row offsets t              6   2   2   2
column offsets h           4   0   0   0
signs e                    +   -   -   +
```

Define $`p(9u+x)=9\pi(u)+(5x+t_u\bmod9)`$ and $`q(9u+x)=9\pi(u)+(5x+h_u\bmod9)`$. They are permutations since 5 is invertible modulo 9. At every row and column index the arrays satisfy

```math
H_{9u+x,9v+y}=e_u e_v K_{p(9u+x),q(9v+y)}.
```

This is an ordinary Hadamard equivalence. The verifier and the formal proof check the displayed identity for all 1,296 choices and check both matrices' row orthogonality. Thus two inequivalent members of $`BS(5,4)`$ answer the question.

For positive $`n<4`$ there is only one input equivalence class at each size. The verifier enumerates the 32, 128 and 256 valid inputs respectively and reaches them all under the five elementary operations. These counts agree with Đoković's Table 1. The paper's positive finding for $`n=7`$ concerns a different size. [Classification, Table 1](https://arxiv.org/pdf/1002.1414#page=3)

## A counterexample at every even binary Golay length of at least four

Let $`P,Q`$ be a binary Golay pair of even length $`n\ge4`$. This means $`N_P(h)+N_Q(h)=0`$ at every positive lag. Reversing $`Q`$ preserves its aperiodic autocorrelation. For at least one of the two orientations of $`Q`$, the following quadruples are inequivalent inputs with equivalent output matrices.

```math
U=\bigl(P\Vert(+),\;(-P)\Vert(+),\;Q,\;Q\bigr),\qquad
V=\bigl((+)\Vert Q,\;(-)\Vert Q,\;P,\;P\bigr).
```

Here $`(+)`$ and $`(-)`$ are the one-letter words of signs $`+1`$ and $`-1`$, and $`\Vert`$ denotes concatenation. In both quadruples the terms crossing the added singleton cancel between the two long words, so every positive-lag correlation sum is $`2N_P(h)+2N_Q(h)=0`$. The Golay-to-base-sequence embedding is classical. Đoković also studied equivalence when the components of a Golay pair are interchanged in a related normal-sequence construction. The comparison here uses his map (3.2). [Golay embedding, p. 1561](https://www.m-hikari.com/imf-2010/29-32-2010/djokovicIMF29-32-2010.pdf#page=3) · [Đoković on interchanging Golay components](https://arxiv.org/pdf/1008.0656#page=9)

**The output equivalence.** Rotate every one of the four concatenated output sequences of $`U`$ left by $`n`$ positions. The resulting words are

```math
Z_0=+\Vert Q\Vert P,\quad Z_1=+\Vert(-Q)\Vert P,\quad
Z_2=+\Vert Q\Vert(-P),\quad Z_3=+\Vert(-Q)\Vert(-P).
```

The output sequences of $`V`$, in order, are $`Z_0,Z_2,-Z_3,-Z_1`$. To realize the rotation by $`h=n`$ on a Goethals–Seidel array, add the offsets $`(-2h,0,0,0)`$ to the four internal row coordinates and $`(-h,h,h,h)`$ to the four internal column coordinates, modulo $`2n+1`$. The diagonal differences, the three negative sums on edges incident to block zero, and the three positive sums on opposite edges all increase by $`h`$. The remaining three-cycle simultaneously permutes the corresponding block rows and columns; conjugation by the block signs $`(+,+,-,-)`$ supplies the two negations. These are ordinary signed permutations. They work for either orientation of $`Q`$.

**Why one orientation distinguishes the inputs.** For a quadruple write $`D(h)=N_A(h)-N_B(h)`$. For $`1\le h\le n`$ the only contributions to this difference in $`U`$ and $`V`$ are the terms meeting the added singleton. Consequently

```math
D_U(h)=2P_{n-h},\qquad D_V(h)=2Q_{h-1}.
```

Negating or reversing an individual long word preserves its correlations. Swapping the long words changes the sign of the entire difference vector. Alternating all four words multiplies the component at lag $`h`$ by $`(-1)^h`$. Every other generator leaves the vector alone. Thus input equivalence requires that $`Q`$ agree with the reversal of $`P`$ up to a global sign and optional alternation.

If $`Q`$ is just a signed reversal of $`P`$, their lag-$`n-1`$ correlations coincide and are nonzero, contradicting complementarity. If **both** orientations of $`Q`$ gave equivalent inputs, each would therefore be a signed alternation of the reverse of $`P`$. This forces $`Q`$ and hence $`P`$ to be palindromic or antipalindromic. Since $`n-2`$ is positive and even, alternation and reversal preserve the correlation at that lag. The Golay condition then forces $`N_P(n-2)=0`$. But if $`P_{n-1-i}=sP_i`$ for a fixed sign $`s`$, then

```math
N_P(n-2)=P_0P_{n-2}+P_1P_{n-1}=2sP_0P_1\ne0.
```

This proves the claim. In particular the counterexamples occur at every power-of-two length $`n\ge4`$. Starting from two one-letter plus signs, the recursion $`(X,Y)\mapsto(X\Vert Y,X\Vert(-Y))`$ doubles the length of a Golay pair. Within the two halves the old correlation sums double, and across the joining point the two contributions cancel. Thus the construction supplies infinitely many sizes.

## Verification

Run `python check.py` in this folder and `lake build` at the repository root. The verifier uses only the standard library. It checks the input correlations, computes both order-36 Gram matrices, verifies the signed permutation on every entry, and exercises the infinite construction at concrete Golay lengths. For $`n=1,2,3`$ its exhaustive orbit search confirms the single input class reported in Đoković’s Table 1. This gives minimality among positive $`n`$. [Verifier](check.py) · [Published Table 1](https://arxiv.org/pdf/1002.1414#page=3)

**Lean checked.** For the explicit order-36 example, Lean proves input inequivalence, matrix equivalence and both Gram identities. For the infinite family, Lean proves its binary entries, both base-sequence conditions, input inequivalence under the five source operations, the signed equivalence of the literal construction (3.2), and the existence of infinitely many lengths. Orthogonality of the general outputs follows from the classical Goethals–Seidel construction applied to these base sequences. The small-size minimality count is verified in Python and by the published classification. [Complete Lean file](Proof.lean) · [Goethals–Seidel construction, §2](https://www.m-hikari.com/imf-2011/17-20-2011/djokovicIMF17-20-2011.pdf#page=3)

The checker also replays published Golay and Jauregui seed pairs in the form recorded by Jedwab and Parker, equations (9)–(11). [Jedwab and Parker](https://doi.org/10.1002/jcd.20222)
