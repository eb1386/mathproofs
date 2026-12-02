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

At $`n=8`$, exactly 490 ordinary Hadamard classes occur in this construction. Four of them each have representatives from four different input classes. More generally, four input classes share a matrix at every base length equal to four times a binary Golay length greater than one. At each seed length of at least four this holds for every ordered seed in its given orientation. At seed length two, four of the eight ordered seeds give four classes and the other four give exactly two. The resulting base lengths include every power of two from eight onward, as well as 40 and 104. At twice any even binary Golay length of at least four, at least three source classes meet at one matrix.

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

For completeness, the source coordinate in the $`(i,j)`$ block is $`y-x`$ when $`i=j`$, $`-1-x-y`$ when $`i\ne j`$ and $`0\in\{i,j\}`$, and $`1+x+y`$ otherwise. Its slot is the bitwise exclusive-or of the two block indices. The sign rows are $`++++`$, $`-+-+`$, $`-++-`$ and $`--++`$. Substitute the displayed row and column maps into these three coordinate rules. In each block the target slot, sign and coordinate agree with its source-slot formula. The exact verifier checks these 48 affine identities, coefficient by coefficient in $`x,y`$, in the dyadic rationals setting $`n=-1/2`$. This substitution maps to the true $`n`$ in every $`\mathbb Z/(2n+1)`$, since $`2n=-1`$ there. Each axis map is bijective since all listed slopes are units. The formal Goethals–Seidel Gram identity applied to any binary base input gives Hadamard orthogonality. At $`n=8`$ the literal Gram matrix was also computed in Lean. [Goethals–Seidel array as used by Đoković, §2](https://arxiv.org/pdf/1002.4008#page=3) · [Lean proof](Proof.lean)

## Four classes for every ordered seed of length at least four

Let $`(A,C)`$ be a binary Golay pair of length $`k\ge4`$. At base index $`n=4k`$, the four inputs above are pairwise inequivalent under all five of Đoković’s moves. Their order-$`32k+4`$ matrices occupy a single ordinary Hadamard equivalence class. The construction uses the words in the order and orientation supplied. [Full Lean theorem](Proof.lean)

### Recover one word from each long pair

Write $`R`$ for reversal. For a length-$`n`$ binary word $`L`$, the difference of the aperiodic correlations of $`(+L,+(-L))`$ at lag $`1\le t\le n`$ is $`2L_{t-1}`$. The within-word terms cancel, leaving just the product crossing the marker. The same identity holds for $`(+L,(RL)-)`$ after reversing its second word, since reversing a word preserves all its aperiodic correlations. Let $`I_4(X_0,X_1,X_2,X_3)`$ interleave four equal-length words in the displayed order, starting with coordinate zero of each.

For the four constructed inputs the full long-correlation differences recover, after division by two, the respective words
```math
L_0=A\,A\,C\,(-C),\qquad L_2=(-A)\,A\,(-C)\,(-C),
```
```math
L_1=I_4(-RA,RC,-C,-A),\qquad L_3=I_4(RA,-RC,-C,-A).
```
Here $`L_0=P`$ and $`L_2=RQ`$ in the original construction. In target 2 the long rows are $`Q+`$ and $`Q-`$, both of which can be reversed when calculating their correlations. Target 3 has long rows $`+L_3`$ and $`+(-L_3)`$. Target 1 has long rows $`+L_1`$ and $`(RL_1)-`$.

To check these descriptions at every position, use the source slots $`W_0=(+P)Q`$, $`W_1=(+P)(-Q)`$, $`W_2=(+(-P))Q`$, $`W_3=(+(-P))(-Q)`$ and read in the cyclic group of order $`8k+1`$. The nonmarker position $`t=4j+h`$, $`0\le j<k`$, $`1\le h\le4`$, of the first long row of target 1 reads $`W_2(2kh-j)`$; target 3 reads $`W_0(2kh-j)`$. These addresses are respectively in blocks ending at $`2k,4k,6k,8k`$, viewed from the right. The four lanes are exactly those of $`L_1,L_3`$ above. The second long row of target 3 reads $`W_3`$ at the same addresses, so it changes every nonmarker sign. The second row of target 1 at $`t=4j+h`$, $`0\le h\le3`$, $`0\le j<k`$, reads $`-W_0((2h+1)k-j)`$; its last coordinate reads the negated marker. The lanes are $`-RA,-RC,C,-A`$, which form $`RL_1`$. The residue identities here use $`8k=-1`$ and $`2k(4k)=-k`$. Target 2 uses $`W_2(t-4k),-W_1(t-4k)`$, giving the two asserted rows directly.

A source equivalence would therefore give $`L_i(r)=e d^r L_j(r)`$ for all $`0\le r<4k`$ and fixed $`e,d\in\{\pm1\}`$, absorbing the lag-index offset into $`e`$. The underlying covariance comes from all five source moves. The ratios $`L_2/L_0`$ on their four consecutive blocks are $`-,+,-,+`$. The ratios $`L_3/L_1`$ on their four interleaving lanes are $`-,-,+,+`$. In both cases there are equal consecutive ratios and also unequal consecutive ratios. This rules out equivalence within each of these two pairs. [Full input covariance](Proof.lean)

### Reflection rules out all cross comparisons

Define $`\rho_W(i)=W_iW_{4k-1-i}`$. Multiplication by $`e d^i`$ changes $`\rho`$ by a single global sign. Reversal pairs lanes 0 with 3 and 1 with 2 and reverses the order within each lane. Consequently $`\rho_{L_1}(i)=\epsilon_i`$ and $`\rho_{L_3}(i)=-\epsilon_i`$, with $`\epsilon=(+,-,-,+)`$ repeated with period four.

For $`L_0`$ or $`L_2`$ and $`0\le i<k`$, the reflection product is a fixed sign times $`A_i C_{k-1-i}`$. At $`i+k`$ it is its negative. Thus a cross comparison requires $`\epsilon_{i+k}=-\epsilon_i`$ for every $`i`$ in the first block. As $`k\ge4`$, this tests an entire period. Only $`k\equiv2\bmod4`$ works. For this residue class it also requires $`RC=\pm\epsilon A`$ pointwise. Since reversing a component and negating it both preserve Golay complementarity, $`(A,\epsilon A)`$ would have to be a Golay pair.

### Removing zeros would give an odd Golay length

Write $`k=4s+2`$ and $`A(z)=A_0(v)+zA_1(v)+z^2A_2(v)+z^3A_3(v)`$ with $`v=z^4`$; the four polynomials take the respective residue classes. $`A_0,A_1`$ have $`s+1`$ entries, and $`A_2,A_3`$ have $`s`$. Put $`f^*(z)=f(z^{-1})`$. The half-sum and half-difference of $`A,\epsilon A`$ are
```math
U(z)=A_0(v)+z^3 A_3(v),\qquad V(z)=zA_1(v)+z^2 A_2(v).
```
Complementarity gives $`UU^*+VV^*=k`$. Equating terms at exponents divisible by four yields $`\sum_{i=0}^3 A_iA_i^*=k`$. Equating terms at exponents congruent to one modulo four yields $`v^{-1}A_0 A_3^*+A_2 A_1^*=0`$.

Now delete the zeros in each of $`U,V`$, preserving the order of the remaining signs. In a new variable $`w`$ the two resulting words are
```math
U'(w)=A_0(w^2)+w A_3(w^2),\qquad
V'(w)=A_1(w^2)+w A_2(w^2).
```
They are binary words of common length $`2s+1`$. Their total norm has the constant diagonal part $`k`$. The off-diagonal terms are $`w^{-1}A_0A_3^*+w A_2A_1^*`$ and its involution, both zero by the residue-one identity evaluated at $`v=w^2`$. Thus the two words would be a binary Golay pair of odd length $`2s+1>1`$. Golay’s parity theorem excludes this. Borwein and Ferguson use zero deletion in their treatment of H-regular pairs; here the agreement mask has one-letter end blocks, and the residue calculation justifies the deletion for this particular offset. [Golay parity, Lemma 6](https://www.ii.uib.no/~matthew/GolayBarker.pdf#page=5) · [Borwein and Ferguson, Section 5](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf#page=14) · [Formal parity proof](Proof.lean)

### Exactly which length-two seeds give four classes

At $`k=2`$, the only positive-lag equation is $`A_0A_1=-C_0C_1`$. Thus one word is constant and the other alternates. There are eight ordered binary seeds. The four with $`A_1\ne C_0`$ give four inequivalent inputs. In the other four, the equivalence classes of inputs are precisely $`\{0,1\}`$ and $`\{2,3\}`$.

To check the separation, compute the four displayed words $`L_i`$ at length eight and identify two such words if they differ by a global sign and optional alternation. For each of the eight seeds, the different word classes distinguish exactly the input classes just listed. For each required identification, the following paths carry the first input to the second. Read each path from left to right. Here $`R_X`$ reverses word $`X`$, $`N_X`$ negates it, $`S`$ swaps the long words, and $`T`$ is the original short-pair quad switch.

```math
\begin{array}{c|cc}
 & 0\to1 & 2\to3 \\
A_0=A_1 & R_A N_A N_C R_D S & R_A R_B N_B N_C S T \\
A_0\ne A_1 & R_B N_B R_D N_D & R_A R_B N_B N_D T
\end{array}
```

The verifier checks the sign criterion and each path on the actual long and short words. Lean proves the biconditional for every pair of targets. Together with the impossibility of a binary Golay seed of length three, this covers every length greater than one. [Length-two classification](Proof.lean) · [Exact verifier](check.py)

## Verification

Run `python check.py` in this folder and `lake build` at the repository root. The standard-library verifier checks the order-36 example and all smaller positive indices, the signed block maps, the terminal signs for the four-input construction, and all 490 output classes at order 68. As an independent control, it enumerates the 1,408 choices of first and last four signs in the two seed words that satisfy the four terminal correlation equations. It also checks the signed-letter formulas through seed length 64 and every ordered Golay seed of lengths 2, 4, 8 and 10. For all 1,750 identifications in the order-68 census it checks every matrix entry against the two signed permutations. [Exact verifier](check.py)

**Lean checked.** `DjokovicLiteralFamily.every_literal_seed` proves the fixed-orientation four-input theorem at every binary Golay length of at least four. `DjokovicLiteralTwo.exact_partition` and `fourfold_iff` classify every pair of targets at length two. The proofs include the original equivalence moves, the positive-lag base equations, the signed matrix equivalences, and the sign and Gram identities for every output. Lean also proves the order-36 and order-68 examples, the original two-input theorem and infinitely many fourfold orders. [Lean proof](Proof.lean)

The exhaustive distribution over the 490 matrix classes and the separate three-input theorem at twice every even binary Golay length of at least four have written proofs and exact checks. These two statements are **not lean checked yet**. Minimality of the order-36 example follows from the published classification and the independent enumeration in the verifier. The length-ten and length-26 controls use Golay and Jauregui seed pairs in the form published by Jedwab and Parker. [Đoković’s Table 1](https://arxiv.org/pdf/1002.1414#page=3) · [Jedwab and Parker, equations (9)–(11)](https://doi.org/10.1002/jcd.20222)
