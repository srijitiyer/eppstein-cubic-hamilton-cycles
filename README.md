# Every edge of a cubic graph lies in at most 2<sup>⌊n/3⌋</sup> Hamilton cycles

**Srijit Iyer** · preprint dated 1 December 2026 · paper: [`paper/main.pdf`](paper/main.pdf)

This repository contains a proof of **Eppstein's conjecture** on Hamilton cycles in cubic graphs. Eppstein posed it in *The traveling salesman problem for cubic graphs* (WADS 2003; J. Graph Algorithms Appl. 11 (2007) 61–81, [arXiv:cs/0302030](https://arxiv.org/abs/cs/0302030)). The proof is formally verified in Lean 4 with Mathlib.

## Results

- **Eppstein's conjecture.** In every cubic graph on *n* vertices, each edge lies in at most 2<sup>⌊n/3⌋</sup> Hamilton cycles.
- **Total number of Hamilton cycles.**
  - Every cubic graph on *n* vertices has at most 2<sup>n/3</sup> Hamilton cycles, except when *n* ∈ {4, 6, 10}. There the maxima are 3, 6 and 12.
  - The bound is attained for every *n* ≡ 0 (mod 6) with *n* ≥ 12.
  - For *n* ≥ 16 the maximum is exactly 2<sup>⌊n/3⌋</sup>; this sharpening is computer-assisted.
  - This settles the 2<sup>n/3</sup> conjecture listed in Wikipedia's *Cubic graph* article, which Eppstein raised again in April 2026. It improves Gebauer's bound O(1.276<sup>n</sup>) (Electron. J. Combin. 18 (2011) P132).
- **Listing.** All Hamilton cycles can be listed in time 2<sup>n/3</sup>·n<sup>O(1)</sup>, which is optimal. This answers Eppstein's question of whether his O(2<sup>3n/8</sup>) bound was tight.
- **Base case: a sharp bound on perfect matchings.** Let *H* be a connected subcubic graph of girth at least five with a vertex of degree at most two, other than K<sub>2</sub>, C<sub>6</sub> and θ(3,3,3). Then pm(*H*) ≤ 2<sup>(e−v/2−1)/3</sup>.

## Verification

- `verification/lean/` is a standalone Lake package (Lean 4.19.0, Mathlib v4.19.0) that formally verifies the bounds on Hamilton cycles and on perfect matchings, including all of their finite checks. See `verification/README.md` and `verification/lean/SUMMARY.md`.
- The other folders hold independent Python and C programs for every computer-assisted step.

## Status

This is a preprint and has not been peer reviewed. An arXiv version will follow. Comments and corrections are welcome as GitHub issues.

## AI assistance

This work was carried out with substantial assistance from an AI system (Claude, by Anthropic), which developed the arguments and wrote the verification programs. The author takes responsibility for the content.

## How to cite

Srijit Iyer, *Every edge of a cubic graph lies in at most 2^⌊n/3⌋ Hamilton cycles*, preprint (2026), https://github.com/srijitiyer/eppstein-cubic-hamilton-cycles
