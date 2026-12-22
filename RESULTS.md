# Research results and proof status

## Unrestricted colorings

The [main manuscript](manuscripts/general-bound.md) gives a uniform upper bound, the six-vertex chain obstruction, and a stronger inequality involving the expected number of dense intervals on a random maximal chain. A dense interval has same-color endpoints, dimension $5$, $6$, or $7$, and at least $13$, $17$, or $21$ strictly interior sets of the endpoint color, respectively.

The small-color manuscript gives the following values by combinatorial arguments.

| Colors $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $R_k(D_5)$ | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 or 33 |

These proofs use mixed Ramsey numbers allowing either a $D_5$ or a five-fork in specified colors, together with color elimination and local counting. The archived eight-vertex graph check is a local supplement. The small-color proof collection also gives a combinatorial argument for the eight-color upper bound. The exact value at eight colors remains open within this project. [Computational supplement](supplements/eight-color/README.md)

## Structural and auxiliary results

| Topic | Result in the project manuscripts |
| --- | --- |
| Mixed ranks and matchings | For a $D_5$-avoiding coloring, let $\nu$ be the matching number of the bipartite graph between colors filling no rank and six consecutive mixed ranks. A color is joined to a window if the window is contained in a dense interval of that color having only mixed ranks. Then $n+1-4k\le27/56+\nu/4$ for $n\ge12$. At $n=4k$ this gives $\nu\ge3$, and a refined estimate gives $\nu\ge4$ for $k\ge206$. Windows in the matching have distinct starts and may overlap. |
| Isolated mixed ranks | If no two mixed ranks are adjacent, a $D_5$-avoiding coloring satisfies $n+1\le4k$. Equality forces the consecutive four-rank block coloring, up to renaming colors. |
| One set with homogeneous layers | If a set in $B_{4k}$ has each layer of strict subsets monochromatic and each layer of strict supersets monochromatic, the entire coloring contains a monochromatic induced $D_5$. A quantitative version allows deviations from homogeneity. |
| Matroid rank colorings | For a fixed matroid $M$, the exact threshold is $4k$ for colorings whose color at $S$ depends only on $(\lvert S\rvert,\operatorname{rk}_M(S))$. Related notes treat more than one rank profile under additional hypotheses. |
| Exchangeable coordinate blocks | If the coordinates are partitioned into at least five equal-size blocks and the coloring is invariant under exchange of blocks and permutations within each block, avoidance of monochromatic $D_5$ implies a maximal chain with at most four occurrences of each color. |
| Codimension-four blockers | For sufficiently large $n$, the smallest possible maximum rank of a family containing the empty set, avoiding induced $D_5$, and meeting every induced $B_{n-4}$ is six. This describes a limitation of eliminating the bottom color alone. |
| Five-forks | For the poset $F_5$ of five incomparable elements under a common maximum, $k+3\le R_k(F_5)\le k+10$. For each fixed fork size $j\ge2$, $R_k(F_j)=k+O_j(1)$. |
| Extremal families and fractional covers | A construction using binary vector ranks gives $\liminf_{n\to\infty}\operatorname{La}(n,D_5)/\binom{n}{\lfloor n/2\rfloor}\ge4.05158$, with $\operatorname{La}$ denoting the induced-poset extremal function. The construction also yields a fractional covering bound. |

The supporting Chinese manuscripts and their source files are retained separately. This public edition supplies English summaries of the auxiliary and small-color results. The [English proof of the general upper bound](manuscripts/general-bound.md) and the [Lean sources](lean/README.md) are included in full.

## Earlier coefficient $53/12$

An internal project draft dated October 30, 2026 gives $R_k(D_5)\le\lceil53k/12\rceil-1$. That date records the manuscript's internal chronology. An independent public project posted the related bound $\lfloor53k/12\rfloor$ on December 12, 2026. [Public commit](https://github.com/octopus-sios/math-killer/commit/422bd534e8cad9874af8c0a74cadbfc32be5556f)
