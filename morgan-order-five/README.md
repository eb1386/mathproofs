STATUS: PROVED

# Four is the maximum on two Latin-square blocks of order five

Fill two $5\times5$ grids with the symbols 0 through 4 so that every row and every column uses each symbol once. Call the pair of grids one treatment. When two treatments are compared cell by cell on both grids, each ordered symbol pair must occur exactly twice across the 50 cells. How many treatments can satisfy this rule simultaneously? The maximum is **four**. J. P. Morgan constructed four and found four optimal within a cyclic construction. This answers his unrestricted question. [Morgan, *Orthogonal Collections of Latin Squares* (1998), §1.4, p. 331](https://www.stat.cmu.edu/technometrics/90-00/vol-40-04/v4004327.pdf#page=5)

## Four treatments exist

Number rows and columns from 0 through 4. In row $r$, column $c$, enter $ar+c$ modulo five on both grids, using one treatment for each $a=1,2,3,4$. For two different coefficients $a,b$ and two prescribed symbols $u,v$, the difference $(a-b)r=u-v$ determines $r$, then $c=u-ar$. The pair occurs once on each grid. This is Morgan’s lower bound. [Original paper](https://doi.org/10.1080/00401706.1998.10485561)

## Why five treatments are impossible

Fix one treatment as the anchor. Common row and column permutations within each grid preserve the counts. Each treatment may also rename its five symbols, using the same renaming on both grids. To enumerate a Latin square with first row 0 through 4, place the five copies of each symbol in distinct rows and columns. Choose one permutation of the columns per symbol, fixing its first-row position and requiring the five placements to be disjoint. This gives 1,344 squares.

For each square, try every choice of first row, put that row in symbol order by permuting the columns, and sort the remaining rows. Taking the least encoding identifies squares related by row and column permutations with fixed symbol names. There are 16 classes. Further allowing all 120 symbol permutations gives two classes. Use these two choices for the anchor’s first grid, applying its renaming to the second grid as well. The second grid can then use any of the 16 fixed-name classes. These 32 anchor cases cover all possible collections.

For an additional treatment, normalize its own first row on its first grid. Keep every labeling of its second grid. Count each ordered pair of a treatment symbol and an anchor symbol separately on each grid. Join the two squares whenever their 25 counts add entry by entry to two. Make the resulting treatments vertices, joining two when their own 25 pair counts are all two. Any collection extending the anchor forms a clique. A repeated vertex cannot represent two compatible treatments because some pair count would be ten.

The verifier assigns one of three colors to each vertex in each of the 32 graphs and checks that adjacent vertices always have different colors. Thus at most three further treatments can share an anchor. The largest graph has 2,780 vertices and 261,000 edges.

## Verification

Run `python check.py` in this folder with Python 3.10 or later. It regenerates every graph, checks all 32 colorings, and checks the four-treatment construction directly. Its final two lines are

```text
proper three-colorings verified = 32
four-treatment construction verified = 4, two-block order-five maximum = 4
```

Run `lake build` from the repository root for the Lean lemmas. Lean proves the general clique bound from a proper coloring and a separate parity obstruction when a grid contains a complete set of mutually orthogonal Latin squares. Python verifies the exhaustive enumeration and the colorings for order five. The full maximum has the verification label **exact check, not lean checked yet**. [Verifier](check.py) · [Lean statements](Proof.lean)
