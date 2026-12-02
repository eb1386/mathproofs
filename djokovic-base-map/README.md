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

At $`n=8`$, exactly 490 ordinary Hadamard classes occur in this construction. Four of them each have representatives from four different input classes. More generally, four input classes share a matrix at every base length equal to four times a binary Golay length greater than one. This includes all powers of two from eight onward and the base lengths 40 and 104. At twice any even binary Golay length of at least four, at least three source classes meet at one matrix.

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

## How many inputs give the same matrix?

At order 68, exactly four source classes can meet at one output. More precisely, the 27 source classes in $`BS(9,8)`$ produce exactly 490 ordinary Hadamard classes under (3.2). Of those outputs, 462 come from one source class, 12 from two, 12 from three, and 4 from four. The counts concern the image of this particular construction. [Original map, §3](https://arxiv.org/pdf/1002.4008#page=5) · [Source classification, Table 1](https://arxiv.org/pdf/1002.1414#page=3)

For a fourfold example, encode each sign word from left to right with its first sign in bit zero and a set bit for a minus. Each line gives two length-nine and two length-eight words.

```text
222  288   58   58
 12  352  172  202
 58  314  144  144
106  404  159   96
```

Write $`d_t=(N_A(t)-N_B(t))/2`$. Under any input move, the values at odd lags simultaneously keep or change their sign. Thus $`(d_1d_3,d_1d_5)`$ distinguishes these four rows of data: the values are $`(1,-1),(-1,1),(-1,-1),(1,1)`$ respectively. For the outputs, the verifier applies three explicit signed bijections to the *same* reference matrix and checks all 13,872 entry identities. The source definitions, six input separations, three matrix equivalences and the order-68 Gram identity are also checked in Lean.

**Completeness at order 68.** Match the long-pair and short-pair sums of aperiodic correlations to enumerate all 35,840 valid inputs. Normalize signs so that the first position of each word is positive, and simultaneously exchange the two long and two short words to order the long pair. The two long words cannot be equal up to sign because their lag-eight endpoint products must cancel. These operations therefore leave 1,120 representatives. Traversing the five original elementary moves gives their 27 source-class labels.

Each normalized input needs two output tests, with or without negating the first short word. Indeed, changing a short sign interchanges the two corresponding packed words. Changing a long sign also negates both of them. Negating the last two packed words is a signed block conjugation by $`(+,+,-,-)`$, and global negation gives the same conclusion for the first two. A simultaneous exchange of the long and short pairs interchanges packed labels by $`(0\,2)(1\,3)`$. Every even label permutation is an ordinary equivalence of the array, as Đoković observed in §2. It is enough to try both permutation parities. [Even block permutations, §2](https://arxiv.org/pdf/1002.4008#page=3)

For each choice of four distinct matrix rows, sum their pointwise products over the columns and take the absolute value. The numbers of four-row sets with values 4 and 12 are invariant under every signed row or column permutation. The verifier computes 490 different ordered pairs of counts for the 2,240 representatives. Within each group, it reconstructs signed permutations to the first member, checks their bijectivity and compares every matrix entry. All 1,750 required identifications succeed. Therefore each group is precisely one output class. Counting its distinct input labels gives the distribution above.

## Three inputs at other doubled Golay lengths

Let $`(E,F)`$ be a binary Golay pair of even length $`k\ge4`$, put $`n=2k`$, and write $`T`$ for alternation starting with $`+`$, $`R`$ for reversal, and $`I`$ for the interleaving $`E_0,F_0,E_1,F_1,\ldots`$. Use an orientation of $`F`$ with $`F\ne\pm TE`$. Such an orientation always exists. If $`F`$ and $`RF`$ both agreed with $`TE`$ up to signs, $`F`$ would be palindromic or antipalindromic. Alternation preserves its correlation at even lag $`k-2`$, so the Golay identity would force $`N_F(k-2)=0`$. For this symmetry it is instead $`\pm2F_0F_1`$.

Use $`U(P,Q)=(P\Vert+,(-P)\Vert+,Q,Q)`$. The following three source classes give representatives with a common ordinary output:
```math
 U(RI,TI),\qquad U(E\Vert(-RF),F\Vert RE),\qquad
 U(E\Vert RF,(-F)\Vert RE).
```
For the first pair, the even-lag correlations of $`I`$ vanish by interleaving and the odd lags cancel against $`TI`$. For the two concatenated pairs, the within-half correlations sum to twice the Golay identity, and reversal cancels the cross terms.

To distinguish the classes of embedded pairs $`U(P,Q)`$, the long difference forces $`P`$ to stay fixed up to sign and optional alternation. The same alternation applies to $`Q`$, which may also be reversed or negated. Indeed, when the two shorts are signed orientations of one word, the short-pair quad switch either fixes them or reverses both: on a nonsymmetric mirrored pair the other row has either the same signs throughout those pairs or the opposite signs throughout. The condition $`Q=\pm TP`$ or $`Q=\pm TRP`$ is consequently invariant on these embedded classes. The first pair has this property. For the other two, agreement with the alternating long word on the first half would require $`F=\pm TE`$. Agreement with its alternating reversal there would require $`F=\pm TF`$. Both fail. The latter two long words agree on the first half and have opposite tails. Neither a sign nor alternation can identify them.

**Two maps to one raw source.** Use the raw source $`(+\Vert I,(-RI)\Vert+,-TRI,TI)`$. Reversing the first long and first short words identifies its class with $`U(RI,TI)`$. Write $`L=E\Vert(-RF)`$ and $`M=F\Vert RE`$. Use the raw target $`(L\Vert+,+\Vert F\Vert(-RE),-M,RM)`$. For the second target replace $`F`$ by $`-F`$ in this formula and undo the negation on its first short word. Reversing its second long word and orienting the short words gives the stated $`U`$-classes in both cases.

The signed maps below send each target to the original raw source. A list gives the four values in the order of the target blocks. Each coordinate map is $`x\mapsto ax+b`$ modulo $`2n+1`$.

```text
target   axis     image blocks    slopes          offsets                 signs
first    rows     0,2,3,1         2,2,-2,-2      0,n,n-1,2n-1           +--+
first    columns  2,0,1,3        -2,-2,2,2       n-1,2n,1,n+2           ++++
second   rows     3,2,1,0        -2,-2,-2,-2     n,n,-2,-1              ++--
second   columns  3,2,1,0        -2,-2,-2,-2     n-1,n-1,-3,-2          ++--
```

Here is a direct way to verify the maps. Let $`X,W`$ be the first and third packed source words and let $`S(j)`$ be positive through position $`n`$ and negative thereafter. Direct substitution gives $`W(j)=(-1)^jS(j)X(j-n)`$ on representatives $`0,\ldots,2n`$. Reading the even and odd positions of $`X`$ gives the first target's four packed slots as $`W(2j+n+1),X(2j+1),(SX)(2j),(SW)(2j+n)`$ in order, including the short sign change above. Replacing $`F`$ by $`-F`$ changes $`I`$ to $`TI`$. The four new source slots become $`Z_0(-j),Z_2(j+n),Z_1(j+n+1),Z_3(-j-1)`$, where $`Z`$ denotes the original source slots. Combining these identities gives the second target. Substitution in the diagonal and two off-diagonal coordinate rules verifies the 32 block identities; the checker compares the affine coefficients exactly. As $`2`$ is a unit, all axis maps are bijections. At $`n=8,16,20`$ the checker also tests full matrices. Classical Golay concatenation, interleaving and reversal provide the input words. [Fiedler, Jedwab and Parker on Golay constructions](https://doi.org/10.1016/j.jcta.2007.10.001)

## One Hadamard matrix from four inequivalent inputs at every power-of-two base length from eight onward

For every $`n=2^r`$ with $`r\ge3`$, at least four different Đoković base-sequence classes in $`BS(n+1,n)`$ contain representatives whose images under (3.2) belong to the **same** ordinary Hadamard equivalence class. The matrix orders are $`8n+4=68,132,260,516,\ldots`$. Each output equivalence uses independent signed permutations of rows and columns. [Đoković’s map and question, §3](https://arxiv.org/pdf/1002.4008#page=5)

## Four concrete representatives from a shorter Golay pair

Let $`A,C`$ be a binary Golay pair of length $`k\ge1`$, so their nonzero aperiodic autocorrelations cancel. Put $`n=4k`$, $`m=8k+1`$, use $`R`$ for reversal, and use juxtaposition for concatenation. Define
```math
P=A\,A\,C\,(-C),\qquad Q=(-RC)(-RC)(RA)(-RA).
```
These words are a Golay pair. In polynomial notation put $`X=A+z^{2k}C`$, $`Y=A-z^{2k}C`$. Then $`P=X+z^kY`$ and $`RQ=-X+z^kY`$. Their summed norms are $`4(AA^*+CC^*)=8k`$, where $`f^*(z)=f(z^{-1})`$. Reversing $`Q`$ preserves the norm.

The source quadruple is $`(+P,+(-P),Q,Q)`$, in which $`+`$ denotes the one-letter plus word. Its four packed sign words $`W_0,W_1,W_2,W_3`$ are $`(+PQ,+P(-Q),+(-P)Q,+(-P)(-Q))`$. Its long autocorrelations cancel the two terms crossing the initial singleton at every positive lag. The total gives twice the Golay equation.

For each of the following three target matrices, define four target words $`Y`$ indexed by $`\mathbb Z/m`$. Each table entry $`(j,e,v,h)`$ specifies $`W_i(t)=eY_j(vt+h)`$. A slope $`4`$ or $`-4`$ is invertible since $`m`$ is odd.

```text
source slot     target 1         target 2         target 3
0               (2,-,-4,n)       (1,+,1,n)        (0,+,-4,0)
1               (3,-, 4,n)       (2,-,1,n)        (3,+, 4,0)
2               (0,+,-4,0)       (0,+,1,n)        (1,+, 4,0)
3               (1,+, 4,0)       (3,-,1,n)        (2,+,-4,0)
```

## Packing and the aperiodic base equations

Let $`S(t)`$ be positive on representatives $`0,\ldots,n`$ and negative on $`n+1,\ldots,2n`$. Write $`B=W_0`$ and $`L=W_0W_2`$ pointwise. Then $`W_1=SB`$, $`W_2=LB`$, $`W_3=SLB`$. Here $`L(0)=1`$ and $`L(t)=-S(t)`$ for $`t\ne0`$. For $`1\le i\le4k`$, the four successive $`k`$-blocks of $`S(4i)`$ have signs $`+,-,+,-`$. Since $`RQ=(-A)A(-C)(-C)`$, we have $`Q_{n-i}=-S(4i)P_{i-1}`$. Consequently
```math
B(-t)W_2(t)=S(4t)\qquad(t\in\mathbb Z/m).
```
For positive representatives $`t=i\le n`$ this is the preceding sign identity. Under $`t\mapsto-t`$ both sides change sign at nonzero arguments; at zero both are positive.

In every target, $`Y_0(u)Y_1(u)=Y_2(u)Y_3(u)=S(u)`$. The following details check all signs. For target 2 both products are $`L(u-n)=S(u)`$. For target 3 take $`u=4t`$; the first product is $`B(-t)W_2(t)`$ and the second is $`W_3(-t)W_1(t)`$. These agree because $`S(-t)S(t)L(-t)=L(t)`$. For target 1 the first product at $`u=4t`$ is $`W_2(-t)W_3(t)=B(-t)W_2(t)`$, using $`L(-t)S(t)=1`$. Its second product at $`u=n+4t`$ is $`B(-t)W_1(t)=S(t)L(t)S(4t)=S(n+4t)`$, including $`t=0`$. The product condition is exactly the condition to extract a long prefix and a short suffix from each sibling pair.

Here membership in $`BS(n+1,n)`$ follows for the extracted constituents. For arbitrary constituents $`a,b,c,d`$ with these lengths, in $`\mathbb Z[z,z^{-1}]/(z^{2n+1}-1)`$ the sum of periodic norms of their four packed words is
```math
2(aa^*+bb^*+cc^*+dd^*).
```
The opposite signs on the two copies of each short constituent cancel each mixed term. At $`1\le t\le n`$ the coefficient equals exactly $`2(N_a(t)+N_b(t)+N_c(t)+N_d(t))`$: an alias of absolute lag $`2n+1-t`$ lies beyond the maximum possible nonzero lag $`n`$. Each target packed word is a signed translate of a common unit decimation of a source word or of its reversal. Sign, translation and reversal preserve each autocorrelation (reversal exchanges the equal coefficients at opposite lags). Thus every target has zero total periodic autocorrelation at every nonzero lag, and the coefficient identity gives every required aperiodic base equation.

## Three signed equivalences to the same matrix

Each row below maps source blocks $`0,1,2,3`$ to target blocks in the listed order; the new coordinate is $`ax+b`$ modulo $`m`$. Fractions denote dyadic residues, valid for every odd $`m`$. In each row, the signs are listed in source-block order.

```text
target  axis      blocks    slopes         offsets                  signs
1       rows      2,3,0,1   -4,4,-4,4      -5/2,3/2,-2,1            +--+
1       columns   0,1,2,3   4,-4,4,-4      2,-3,3/2,-5/2            +-+-
2       rows      0,3,1,2   1,-1,1,-1      1,-1,0,-1                +--+
2       columns   1,2,0,3   -1,1,-1,1      n-1,n,n,n                +-+-
3       both      2,1,3,0   -4,-4,-4,-4    n-2,n-2,n-2,n-2          ++--
```

For completeness, the source coordinate in the $`(i,j)`$ block is $`y-x`$ when $`i=j`$, $`-1-x-y`$ when $`i\ne j`$ and $`0\in\{i,j\}`$, and $`1+x+y`$ otherwise. Its slot is the bitwise exclusive-or of the two block indices. The sign rows are $`++++`$, $`-+-+`$, $`-++-`$ and $`--++`$. Substitute the displayed row and column maps into these three coordinate rules. In each block the target slot, sign and coordinate agree with its source-slot formula. The exact verifier checks these 48 affine identities, coefficient by coefficient in $`x,y`$, in the dyadic rationals setting $`n=-1/2`$. This substitution maps to the true $`n`$ in every $`\mathbb Z/(2n+1)`$, since $`2n=-1`$ there. Each axis map is bijective since all listed slopes are units. The formal Goethals–Seidel Gram identity applied to any binary base input gives Hadamard orthogonality. At $`n=8`$ the literal Gram matrix was also computed in Lean. [Goethals–Seidel array as used by Đoković, §2](https://arxiv.org/pdf/1002.4008#page=3) · [Finite Lean proof](Proof.lean)

## Four different input classes

For a base input with long words $`a,b`$, write $`D_t=N_a(t)-N_b(t)`$ and $`T_t=N_a(t)+N_b(t)`$. Under the five types of input moves, $`D_t`$ changes by $`e d^t`$ and $`T_t`$ by $`d^t`$, for fixed $`e,d\in\{\pm1\}`$. Reordering the long pair changes $`e`$, and simultaneous alternation changes $`d`$; separate reversals and constant sign changes preserve the autocorrelations. Thus for even $`n`$ both entries in
```math
\left(D_nD_{n-1}T_{n-1},\ T_{n-1}T_{n-3}\right)
```
are input-class invariants. [Formal covariance under the full input equivalence](Proof.lean)

Choose Rudin–Shapiro seeds $`(A_0,C_0)=(+,+)`$ and $`(A_{j+1},C_{j+1})=(A_j C_j,A_j(-C_j))`$, so $`k=2^j`$. This classical doubling preserves the Golay norm identity. For even $`j\ge2`$ and odd $`j\ge3`$, the invariant pairs are as follows.

```text
seed exponent      source      target 1     target 2     target 3
even               (8,4)       (-8,-4)      (-8,4)       (8,-4)
odd                (-8,4)      (-8,-4)      (8,4)        (8,-4)
```

Here a finite calculation suffices for the entire table. The lag $`n-d`$ of a length-$`(n+1)`$ word for $`d\in\{0,1,3\}`$ uses only positions $`t=4Dk+c`$, where $`D=0`$, $`0\le c\le3`$, or $`D=1`$, $`-3\le c\le0`$. Inverting a slot transform with offset $`4Hk`$, $`H\in\{0,1\}`$, traces such positions back to
```math
4(D-H)k+c\quad(v=1),\qquad \pm(D-H-2c)k\quad(v=\pm4),
```
because $`4^{-1}=-2k\pmod{8k+1}`$. Thus the source position has the form $`bk+c'`$ with $`|b|\le7`$ and $`|c'|\le3`$. Writing $`b=8u+r`$, $`0\le r<8`$, it reduces to $`rk+c'-u`$ with $`|c'-u|\le4`$, modulo $`8k+1`$. For $`k\ge8`$ this lies at a fixed relative location to one of the eight $`k`$-block endpoints. More explicitly the source word comprises a marker at zero and the eight closed integer intervals $`[lk+1,(l+1)k]`$ for $`0\le l<8`$. At $`rk+c''`$, positive $`c''`$ gives offset $`c''-1`$ in block $`r`$; negative or zero $`c''`$ gives distance $`-c''`$ from the end of block $`r-1`$. If $`r=0`$, residue zero is the marker and negative $`c''`$ wraps to distance $`-c''-1`$ from the last endpoint. Every such lookup uses at most the first or last five letters of $`A,C`$ and the block identity is independent of $`k`$. Signs added by source slot and block depend only on their labels.

Two doublings replace $`A,C`$ by $`A C A(-C)`$ and $`A C(-A)C`$. For $`j\ge4`$, $`A_j,C_j`$ have the same first six signs and opposite last six signs, since their two halves at the previous doubling have length at least eight. These prefixes and suffixes are therefore unchanged by two doublings of the pair. The table follows for the whole tail from the four finite evaluations $`j=2,3,4,5`$. In each row all four values are distinct.

For $`n=8`$ use $`A=--`$, $`C=+-`$ at $`k=2`$. The four constructions give the concrete representatives $`(222,288,58,58)`$, $`(12,352,172,202)`$, $`(58,314,144,144)`$ and $`(106,404,159,96)`$, interpreting each set bit as a minus sign from the left. The full eight-lag covariance test separates these four representatives. [Lean-verified concrete separation and equivalences](Proof.lean)


## Four preimages at four times every binary Golay length greater than one

Let $`(A,C)`$ be any binary Golay pair of length $`k>1`$. There is a choice of signs, reversals, pair order and simultaneous alternation such that the four base inputs constructed from this orientation at $`n=4k`$ belong to **four distinct** equivalence classes of $`BS(n+1,n)`$. Their images under Đoković’s map (3.2) all lie in the same ordinary Hadamard equivalence class of order $`32k+4`$. This is a lower bound on the multiplicity at these lengths. At $`k=2`$ the separate exact classification gives maximum four in the image of (3.2). The common-output construction and its three signed equivalences work for arbitrary seed letters satisfying the Golay condition. [Đoković’s question in Section 3](https://arxiv.org/pdf/1002.4008#page=5)

## Terminal correlations

For a word $`X`$ of length $`L\ge4`$, put
```math
b(X)=(X_0,X_1,X_2,X_3,X_{L-4},X_{L-3},X_{L-2},X_{L-1}).
```
Let $`F_j(b)=\sum_{i=0}^j b_i b_{7-j+i}`$ for $`0\le j\le3`$. This is precisely $`N_X(L-1-j)`$, even when positions in the two end blocks overlap. For the long rows $`U,V`$ of a target, retain the four ordered pairs
```math
(D_j,T_j)=(F_j(b(U))-F_j(b(V)),F_j(b(U))+F_j(b(V))).
```
Changing signs of individual rows or reversing them preserves their autocorrelations. Interchanging the long rows multiplies every difference by $`-1`$. Alternation multiplies every autocorrelation at lag $`n-j`$ by $`(-1)^j`$ since $`n=4k`$ is even. The quad-switch move acts on the short rows only. Thus an equivalence requires the four-pair vectors to agree up to $`(D_j,T_j)\mapsto(e d^jD_j,d^jT_j)`$, for fixed $`e,d\in\{1,-1\}`$ independent of $`j`$. Use the lexicographic minimum of these four transforms. Different minima certify different input classes. [Full five-generator covariance](Proof.lean)

## All 64 signed letters

Use zero-based subscripts, with negative subscripts counted from the end. Write $`x=A_0`$, $`y=A_1`$, $`z=A_2`$, $`u=A_{-1}`$, $`b=C_0`$ and $`(p,q,r,s)=(C_{-4},C_{-3},C_{-2},C_{-1})`$. For $`k\ge4`$ the two long-row data in order are as follows, each displayed tuple containing its first four signs followed by its last four signs.

- Source: $`(1,x,y,z,-p,-q,-r,-s)`$ and $`(1,-x,-y,-z,p,q,r,s)`$.
- Target 1: $`(1,-u,s,-b,-x,b,-s,-u)`$ and $`(-u,-s,b,-x,-b,s,-u,-1)`$.
- Target 2: $`(-s,-r,-q,-p,-z,-y,-x,1)`$ and $`(-s,-r,-q,-p,-z,-y,-x,-1)`$.
- Target 3: $`(1,u,-s,-b,x,-b,-s,-u)`$ and $`(1,-u,s,b,-x,b,s,u)`$.

These identities can be checked directly as follows. The source has four slots with marker at position zero, a signed copy of $`P=A A C(-C)`$ on positions $`1,\ldots,4k`$, and a signed copy of $`Q=(-RC)(-RC)(RA)(-RA)`$ on the remaining positions, where $`R`$ denotes reversal. For a source-slot rule $`W_i(t)=eY_j(vt+h)`$ and target position $`l`$, set $`b'=l-h`$. For $`v=1`$ take the least nonnegative residue of $`b'`$ modulo $`8k+1`$. For $`v=\pm4`$, put $`y'=\operatorname{sgn}(v)b'`$ and let $`d\in\{0,1,2,3\}`$ be the residue of $`-y'`$ modulo four. Then take the least nonnegative residue of $`(y'+d(8k+1))/4`$ modulo $`8k+1`$. This is an integer because $`8k+1\equiv1\bmod4`$. Read its source letter and multiply by $`e`$. Using $`l=0,1,2,3,4k-3,4k-2,4k-1,4k`$ for each of slots $`j=0,2`$ gives the tuples above.

For example, the first long row of target 1 reads source slot 2 at $`2kl`$ modulo $`8k+1`$. Its first four addresses are $`0,2k,4k,6k`$. Its last four addresses are $`k+1,3k+1,5k+1,7k+1`$, since $`2k(4k)\equiv-k\bmod(8k+1)`$. Slot 2 has prefix $`+(-P)`$ and suffix $`Q`$, giving exactly the first target-1 tuple. The other seven tuples follow by the same substitution. The checker derives all 64 signed letters from these source addresses. [Exact verifier](check.py)

## Finite enumeration and the quantifier over lengths

For even $`k\ge8`$, the first four positions and final four positions of each seed are disjoint. The four Golay equations at lags $`k-1,\ldots,k-4`$ require $`F_j(b(A))+F_j(b(C))=0`$ for $`j=0,1,2,3`$. Enumerate the $`2^{16}=65,536`$ possible end-sign assignments and keep those satisfying these four equations. This yields 1,408 assignments. Every actual seed supplies one. Some assignments may fail other Golay equations; including them preserves the implication.

For each retained assignment, compute the four target minima above. Exactly 1,312 assignments immediately give four distinct minima. On the full retained set, independently change the signs and reverse each eight-entry word, optionally exchange the two words, and optionally alternate the pair simultaneously. Reversal reverses the complete eight-entry boundary tuple. Alternation changes exactly its odd-indexed entries because $`k-4`$ is even. All of these operations are realized on the seed words, preserve the Golay property and take the retained set to itself. The 1,408 assignments form 28 orbits. **Each orbit contains at least one of the 1,312 successful assignments.** Hence every actual seed can be oriented as required, even when its initial orientation is among the other 96 assignments. The checker verifies the required intersection separately for each orbit, and verifies that their union is the full retained set. [Exact boundary enumeration](check.py)

At length four the boundary blocks repeat. Enumerating both complete binary words gives 32 ordered Golay pairs in one orbit with a qualifying orientation. At length two the eight ordered pairs form one orbit. Use $`(--,+-)`$ and distinguish its four outputs on the input side with all eight lags as in the order-68 certificate. Length six admits no pair, by the direct check of all $`2^{12}`$ ordered binary candidates. Odd lengths above one are excluded by Golay’s parity theorem. These cases complete the quantifier over all binary Golay pairs of length greater than one, including the non-dyadic lengths ten and twenty-six. [Order-68 Lean certificate](Proof.lean) · [Binary Golay parity theorem, Lemma 6](https://www.ii.uib.no/~matthew/GolayBarker.pdf#page=5)

## Verification

Run `python check.py` in this folder and `lake build` at the repository root. The Python verifier uses the standard library. It checks the minimal counterexample, the 32 and 48 symbolic block identities for the three- and four-input constructions, the universal boundary-sign certificate, and the entire order-68 classification. Each comparison within an output class verifies the signed permutations against every matrix entry. [Exact verifier](check.py)

**Lean checked.** Lean proves the literal order-36 counterexample, the original two-input theorem at every even binary Golay length of at least four, and the four explicit inequivalent inputs at order 68 with three signed isometries to the same matrix. It also proves the sign condition and both directions of the periodization identity for packed base words, and proves the general row Gram identity for (3.2) from the base equations. The general orthogonality assertion now has a formal proof for every natural base length. [Lean proof](Proof.lean)

The exhaustive distribution over the 490 output classes and the general three- and four-input multiplicity theorems have written proofs and exact computational checks. Those strengthenings are **not lean checked yet**. Minimality of the order-36 example follows from the published classification and is independently enumerated by the verifier. The length-ten and length-26 controls use Golay and Jauregui seed pairs in the form published by Jedwab and Parker. [Đoković’s Table 1](https://arxiv.org/pdf/1002.1414#page=3) · [Jedwab and Parker, equations (9)–(11)](https://doi.org/10.1002/jcd.20222)
