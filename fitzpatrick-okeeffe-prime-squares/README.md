STATUS: PROVED

# Williamson-type words of prime-square length have a common center

For every prime p≥5, take four binary circulant components of length p² satisfying all six Williamson-type amicability relations and the summed Hadamard norm identity. There is exactly one common cyclic shift modulo p² after which all four are symmetric. The first case is length 25. The conclusion fails at length 9.

Patrick Fitzpatrick and Henry O’Keeffe proved the analogous result for primes and for products of two distinct odd primes that each generate the multiplicative group modulo the other. After Theorem 1.1 they ask about further lengths. Their length-nine example supplies the sharp exception among odd prime squares. This prime-square theorem answers that question for a further infinite family. Existence of a quadruple at a particular length is a separate question. [Original paper and Example 2.4, DOI 10.1016/j.disc.2023.113615](https://doi.org/10.1016/j.disc.2023.113615) · [Later quaternionic classification, pp. 30–32](https://arxiv.org/pdf/2601.22337#page=32)

At p=5 the four compressed words have a total sum of squares of 100. If one asymmetric pair of fibers survived, the proof forces every fiber in that word to be constant. Its five fibers would contribute 125 on their own. The same inequality reads p³>4p² for every prime in the theorem.

**Verification.** The general result has a written proof, not lean checked yet. Lean checks the field identity that identifies the exceptional character, the budget inequality for all p≥5, and the norm, amicability and absence of a common center for the original length-nine example. The exact Python verifier independently checks that example, a shifted length-25 quadruple from Curtis Bright’s published enumeration, and all normalized candidate exceptional compression profiles at p=3,5,7,11. Only p=3 admits surviving profiles. [Exact verifier](check.py) · [Lean proof of the stated steps](Proof.lean) · [Bright’s length-25 input](https://cs.uwaterloo.ca/~cbright/williamson/williamson-25.inequiv)

Run `python check.py` in this folder. From the repository root run `lake build`. To check the three Lean declarations with warnings treated as errors, run `lake env lean -DwarningAsError=true fitzpatrick-okeeffe-prime-squares/Proof.lean`.

## Proof

### Spectral phase at primitive order

Use the integral cyclic group ring R=ℤ[T]/(Tⁿ−1). A word f has coefficients ±1 and f* means f(T⁻¹). The hypotheses are pairwise amicability, fᵢfⱼ*=fⱼfᵢ*, and the norm identity ∑ fᵢfᵢ*=4n. These are the matrix hypotheses using the first-row representation. [Fitzpatrick and O’Keeffe, §§1–2](https://doi.org/10.1016/j.disc.2023.113615)

Define h by 4h=∑(fᵢ*)². It is integral. Indeed every reversed sign word is E−2a with E the sum of all group elements. Its square is E² modulo 4; summing four squares gives zero modulo 4. Amicability gives fᵢh=n fᵢ* for every i. Taking norms in those four equations and adding gives 4n hh*=4n³, hence hh*=n² by coefficientwise cancellation.

Take a primitive n-th root ζ. The algebraic integer α=h(ζ) satisfies αᾱ=p⁴. In ℚ(ζ) the prime p is totally ramified, so the only prime ideal above p is fixed by complex conjugation. The integral ideal (α) has no prime factors outside p. At the prime above p its valuation is half that of p⁴. Consequently α/p² is an algebraic integer unit. Every conjugate has absolute value one, since the norm identity also holds at every conjugate of ζ. Kronecker's theorem gives a root of unity. The roots of unity in the odd conductor cyclotomic field ℚ(ζ) are exactly ±ζᵏ. The cyclotomic facts used here concern only this primitive component. One must still recover symmetry of the original rows. [Integer ring and ramification at prime-power conductor](https://math.stanford.edu/~conrad/154Page/handouts/cycint.pdf) · [Roots of unity in a cyclotomic field, Theorem 3.5](https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf#page=6)

Write h(ζ)/p²=σζᵏ for σ=±1. A common shift Tˢ replaces the quotient between the reversed and original words by σζ^{k−2s}. Since n is odd, choose 2s=k modulo n. Every shifted word now satisfies f*(ζ)=σ f(ζ), including any word whose evaluation vanishes.

### How much asymmetry can survive compression?

For every shifted word, f*−σf vanishes at ζ. Its representative of degree below p² is divisible by Φ_{p²}(T)=1+Tᵖ+⋯+T^{(p−1)p}. The quotient has degree below p. Thus f(−t)−σ f(t), interpreted coefficientwise, is constant on each residue class t modulo p. Write rᵢⱼ for the sum of the p signs on fiber j of word i. All rᵢⱼ are odd integers from −p to p. Projecting the norm identity to ℤ[Cₚ] and taking its constant coefficient gives

    ∑ᵢ ∑ⱼ rᵢⱼ² = 4p².

If σ=−1 then f(−t)+f(t) on the zero fiber equals 2f(0). Hence that fiber is constant in every word. The four zero fibers already contribute 4p². All other fibers have odd nonzero sums, a contradiction.

Now σ=1. Any lack of symmetry occurs on two opposite nonzero fibers ±s. The constant discrepancy on such a fiber is 2 or −2. Every sign on one fiber is therefore positive and every sign on its partner is negative, or vice versa. The two fibers contribute 2p². Two exceptional pairs anywhere in the quadruple would exhaust the budget and leave further positive terms. Thus there can be at most one exceptional pair across all four words.

### Excluding the last pair

Suppose a single exceptional pair occurs in word A. The other three words are symmetric. Put ξ=ζᵖ and a=∑ⱼ rⱼ ξʲ for the compression of A. All other opposite fibers of A have equal sums. Therefore

    a−ā = ±2p(ξˢ−ξ⁻ˢ) ≠ 0.

The value b of any of the other words at ξ is real. Amicability gives b(a−ā)=0. Hence all three such b vanish. Evaluating the norm identity at ξ gives aā=4p². In the field ℚ(ξ) we have

    (a+ā)² = (a−ā)² + 4aā = (2p)²(ξˢ+ξ⁻ˢ)².

Taking the two possible signs in this square identity and combining with the displayed difference gives a=±2pξᵘ with u=s or u=−s. The polynomial ∑ⱼ rⱼTʲ ∓2pTᵘ vanishes at ξ and has degree at most p−1. It is an integer constant multiple of Φₚ. The compressed coefficients thus agree except for a jump of 2p at one position. Their range [−p,p] forces every coefficient to have absolute value p. This one word contributes p³ to the compressed norm. Since p≥5, p³>4p². No exceptional pair exists, proving that all four shifted words are symmetric.

If s and t both symmetrize, each fᵢ is annihilated by T^{2s}−T^{2t}. Multiply by fᵢ* and sum to obtain 4n(T^{2s}−T^{2t})=0 in R. The distinct cyclic group elements are an integral basis, so 2s=2t modulo n and s=t. This proof makes no assertion about existence of a quadruple at an arbitrary length.
