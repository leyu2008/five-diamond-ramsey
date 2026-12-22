# Multicolor Induced Poset Ramsey Numbers for the Five-Diamond

Let $D_5$ be the seven-element poset with a minimum, a maximum, and five pairwise incomparable elements between them. Its multicolor induced Ramsey number $R_k(D_5)$ is the least dimension $n$ such that every coloring of the Boolean lattice $B_n=(2^{[n]},\subseteq)$ with at most $k$ colors contains a monochromatic induced $D_5$.

## Main results

| Result | Documentation |
| --- | --- |
| $4k\le R_k(D_5)\le\min\{\lfloor 4.3k\rfloor,\lceil 4.196735k\rceil\}$ for every positive integer $k$ | [English proof manuscript](manuscripts/general-bound.md) |
| If a $k$-coloring of $B_n$ avoids monochromatic induced $D_5$, then $n+1\le4k+3b/10$, where $b$ counts colors with six consecutive vertices on some maximal chain | [English proof manuscript](manuscripts/general-bound.md) |
| $R_k(D_5)=4k$ for $1\le k\le7$, and $32\le R_8(D_5)\le33$, as established in the project manuscripts | [Results and proof status](RESULTS.md) |
| A critical counterexample requires a matching between at least three colors that occupy no entire rank and distinct six-rank mixed windows | [Results and proof status](RESULTS.md) |

The lower bound uses four consecutive ranks per color in $B_{4k-1}$. The general conjecture $R_k(D_5)=4k$ remains open. The [main proof](manuscripts/general-bound.md) uses random maximal chains, disjoint interval selection, and two rearrangements. The [Lean development](lean/README.md) checks the finite averaging and transfer mechanism and several local estimates. The project manuscripts and their English presentation remain subject to independent mathematical review.

This is an AI-assisted research project. AI was used to explore proof strategies, develop arguments, check finite estimates, and prepare documentation. The public edition includes the English main manuscript, summaries of the other results, Lean source and the finite-graph check.

## Related work

- Bohman, Cong, Dubroff, Huang, Li, and Ngo proved $R_k(D_j)=jk$ for $j=2,3,4$ and stated the bounds $4k\le R_k(D_5)\le5k$. [arXiv:2610.20545](https://arxiv.org/abs/2610.20545)
- Axenovich and Winter studied the two-color diagonal problem and gave $8\le R_2(D_5)\le9$. [Diagonal poset Ramsey numbers](https://doi.org/10.1016/j.disc.2025.114858)
- An independent public project reports $R_2(D_5)=8$ and $R_k(D_5)\le\lfloor53k/12\rfloor$, with Lean source. [Charging the missing middle of a five-diamond](https://github.com/octopus-sios/math-killer/blob/422bd534e8cad9874af8c0a74cadbfc32be5556f/results/poset-ramsey-five-diamond/PROOF.md)
