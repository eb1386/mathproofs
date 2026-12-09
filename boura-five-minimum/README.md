STATUS: DISPROVED (counterexample)

# Two permutations with the same table of differences

One shuffle of 32 labels returns to the start after three repetitions. Another takes four. Their complete tables of XOR differences agree, even though each of the 32 rows in that table is different.

Christina Boura, Anne Canteaut, Jérémy Jean and Valentin Suder conjectured that a permutation of binary words with pairwise distinct rows in its difference distribution table is determined by that labeled table up to an input and an output translation. The counterexample has five bits, the least possible dimension. The authors state this as Conjecture 1 in §4.3 of *Two notions of differential equivalence on Sboxes*, IACR ePrint 2018/617. [Original statement](https://opencryptology.org/2018/617.pdf#page=16) · [Journal version](https://doi.org/10.1007/s10623-018-0496-z)

## The two shuffles

Both fix labels 8 through 31. Here are their outputs on inputs 0 through 7, in order.

    S   0 1 3 4 2 6 7 5
    T   1 0 2 5 3 7 6 4

For example, under S the label 2 follows the cycle 2, 3, 4, 2. Under T it stays at 2, while 3 follows the cycle 3, 5, 7, 4, 3.

Write addition for XOR. The entry D(a,b) counts inputs x for which the outputs at x and x+a differ by b. For a in the first eight labels, the outputs of the two shuffles either both acquire the same extra bit or both stay unchanged, so the output differences agree. For any other a, the counts are determined by the eight numbers of inputs in the small block with displacement 0 through 7. These counts are 2, 2, 1, 1, 0, 0, 1, 1. Flipping the low bit interchanges equal counts. This proves equality of all entries.

The diagonal count is at least 24 inside the small block and exactly 20 outside it. Every row therefore has a strict majority in its own column, so all rows differ. Each shuffle has 26 fixed points. If T(x) = S(x+c)+d, some x is fixed by T while x+c is fixed by S, because two sets of size 26 in a set of size 32 overlap. Thus c=d. This would make the shuffles conjugate and give them the same order. Their orders are three and four.

Lu and coauthors checked the conjecture for all three- and four-bit permutations. In dimensions zero through two every permutation is affine. Its table determines the linear part, leaving only the output translation free. Together these results give the minimum dimension of five. [Lu et al., §5, IACR ePrint 2023/1023](https://opencryptology.org/2023/1023/versions/20240114T061341Z.pdf#page=21)

## The family

The same construction works in every dimension of at least five. Write N for the number of labels and extend the displayed lists by the identity. Exactly 2N² permutations then have this particular table, in two classes of size N² under input and output translations.

To see why the count is exhaustive, let p(v) count the inputs at which a permutation adds v. The diagonal sum of its table is the sum of the squares of the p(v), since both count ordered pairs of inputs with equal displacement. Here it is (N−6)²+8. Some p(v) must equal N−6. A larger value already has too large a square. If the maximum were at most N−7, concentrating the mass would give a sum of squares at most (N−7)²+49, too small for N ≥ 32. Shift all outputs by the unique dominant displacement. The resulting permutation moves exactly six labels.

For a outside the eight-label subspace H, the diagonal table entry is N−12. If B is the set of the six moved labels, inputs for which both endpoints are fixed already contribute N−12+|B ∩ (B+a)|. Thus differences of moved labels all lie in H, putting B in a single coset of H. Move that coset to H by conjugating with a translation. The permutation fixes the complement, so a permutation on eight labels specifies it entirely. The rows inside H specify its local difference table. The rows outside H specify its eight displacement counts. The verifier tests all 40,320 local permutations and finds 16 with these data, eight conjugates of each displayed shuffle under translations of H. Restoring the N/8 coset choices and N output translations gives 2N². Each of the two eight-element local classes yields N² distinct permutations.

## Reproduce

Run **python check.py** in this folder. It compares the two tables directly, tries every input and output translation, and checks the two local classes.

    1024 equal table entries, 32 distinct rows
    permutation orders = 3 and 4
    0 matching translations out of 1024
    smallest diagonal entry = 20 out of 32
    40320 local permutations examined, 16 matches
    five-bit table class = 2048 permutations in 2 translation classes

Run **lake build** from the public repository root. The Lean theorem constructs both five-bit permutations, checks equality of their entire labeled tables and distinctness of all rows, and excludes every translation. All five axiom reports use only propext, Classical.choice and Quot.sound. The minimum-dimension statement also uses Lu et al.'s published lower-dimensional computation. The class size and all-dimensions extension use the counting argument above and the separate exact enumeration. [Lean proof](Proof.lean) · [Exact verifier](check.py)
