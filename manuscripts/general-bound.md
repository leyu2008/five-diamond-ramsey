# Six-vertex chain obstructions and an upper bound for the five-diamond

## Theorems

Write $B_n=(2^{[n]},\subseteq)$ and let $D_5$ consist of a minimum and a maximum with five incomparable vertices strictly between them. Suppose a coloring of $B_n$ with at most $k$ colors avoids monochromatic induced $D_5$. Let $b$ count colors that occur at six consecutive positions on some maximal chain. Let $X$ be a uniform random maximal chain and let $N(X)$ count colors with first and last occurrences on $X$ separated by $D\in\{5,6,7\}$ ranks, whose open interval contains at least $4(D-2)+1$ sets of that color. Then

$$
n+1-4k\le \tfrac3{10}\mathbb E N(X)\le\tfrac3{10}b.
$$

Moreover, with $\gamma=39347/200000$ and $n>0$,

$$
n+1\le (4+\gamma)k+(2+9\gamma)k/n.
$$

Consequently $R_k(D_5)\le\min\{\lfloor4.3k\rfloor,\lceil4.196735k\rceil\}$. For the lower bound $R_k(D_5)\ge4k$, partition the ranks of $B_{4k-1}$ into consecutive blocks of four ranks and color each block with a distinct color. Same-color comparable endpoints bound a cube of dimension at most three, whose width is at most three.

## 1. Scoring the chain

Take $X=(X_0,\ldots,X_n)$ by adding coordinates in a uniform random order. If the five points in $[i,i+4]$ on the chain have color $e$, call this position interval a long segment of $e$. Among the six relative rank-two sets in $[X_i,X_{i+4}]$, at least two have color other than $e$. Independently for each long segment, select one such set uniformly and offer the segment to its color. This selected set is the representative. Overlapping long segments are included.

For a fixed color $c$, let $V_c$ count its chain points, $J_c$ count a maximum disjoint collection of its own long segments, and $M_c$ count a maximum disjoint collection of segments offered to it. Disjointness excludes shared endpoints. Put $Z_c=V_c+M_c-J_c$. The collections simultaneously selected for the $J_c$ are disjoint across donor colors, since the original chain positions of a long segment have a single color. Grouping these segments by recipients gives $\sum_c M_c\ge\sum_c J_c$, so $\sum_c Z_c\ge n+1$.

The candidate segments of color $c$ are its singleton chain points and the segments offered to it. A singleton of $c$ cannot intersect an incoming long segment. Let $L$ end earliest and $R$ start latest among the candidates. If no two disjoint candidates exist, $Z_c\le1$. Otherwise put $A=\max L$, $B=\min R$, and $D=B-A>0$. Some maximum disjoint collection contains both $L$ and $R$, by replacing its first and last segments. The representatives $P,Q$ satisfy $P\subseteq X_A\subsetneq X_B\subseteq Q$. A singleton represents itself.

Condition on the chain prefix through $X_A$ and the suffix from $X_B$, including all donation choices in those two exterior pieces. This information determines the first ending and last starting candidates because an earlier ending candidate, or a later starting candidate, would lie entirely in the corresponding revealed piece. The middle permutation remains uniform. Let $u_h$ count the $c$-colored sets of relative rank $h$ strictly between $X_A$ and $X_B$. These sets have width at most four because they lie strictly between $P$ and $Q$. Define $U=\sum_{h=1}^{D-1}u_h/\binom Dh$.

For any four-step segment, fix its two chain endpoints and the exterior of the segment. For a specified recipient set, the conditional probability of a donation to that set is at most $(4/6)(1/2)=1/3$ if it has the recipient color. The factor $4/6$ bounds the probability that the original chain midpoint has the donor color. The factor $1/2$ bounds the probability of selecting the specified recipient set. Thus the probability is at most twice the probability of visiting the specified set as the uniform chain midpoint. This comparison remains valid when multiplied by any nonnegative quantity constant under the four-step permutation.

In particular the conditional excess $F=\mathbb E Z_c-4$ satisfies

$$
F\le U-2+2\sum_{h=3}^{D-3}\frac{u_h}{\binom Dh}-\mathbb E J_c. \tag{1}
$$

The internal long candidates can only have centers in the displayed range. For $D\le3$, this gives $F\le0$. If $D=4$ and both ends are singletons, hitting all three internal positions contributes at least one to $J_c$, again giving $F\le0$.

## 2. Rearranging a long endpoint

Fix a source gap $j$. Consider groups with $D=j$ and a long left candidate, and a nonnegative charge $g(X_A,X_B)$ depending only on the coloring inside $[X_A,X_B]$. Fix the suffix at the last starting candidate $B$ and drop the requirement that the long segment ending at $A=B-j$ be the earliest candidate. By the four-step comparison its donation indicator can be replaced in expectation by twice the indicator that $X_p$ has color $c$, where $p=A-2$. If the original long segment ran outside the chain, its original contribution is zero.

Now fix the prefix through $X_p$ and the suffix from $X_B$. The suffix still decides the latest starting candidate. Conditional on these pieces, $X_{p+2}$ is uniform among the $\binom{j+2}{2}$ possible two-coordinate extensions $T$ of $X_p$ inside $X_B$. The total charge is therefore bounded by the expectation of

$$
\mathbf1_{\{R\text{ exists},\ p=B-j-2\ge0,\ \chi(X_p)=c\}}
\frac{2}{\binom{j+2}{2}}\sum_T g(T,X_B). \tag{2}
$$

When this indicator is nonzero the new earliest ending position is at most $p$, since $X_p$ is a singleton candidate. The new gap is at least $j+2$. Equality requires the left candidate to be a singleton, because a long offer to $c$ ends at a chain point of a different color. For fixed $j$ and direction, the opposite endpoint determines $p$ uniquely. The right-end proof follows by reversing inclusion. A group with two long ends is sent in one direction only, while both directions are allowed in receiving bounds.

### First application

For $j=4,5$ with a long end, use $g_j=[U-2]_+$ in (2), where $[x]_+=\max(x,0)$. Count ranks relative to $X_p$. There are at most four $c$-colored three-sets. Let $a_T$ count those containing $T$. Two different two-sets belong together to at most one three-set. Hence at most one $T$ can have $a_T\ge3$.

For $j=4$, let $x,y,z$ be the counts at relative ranks three, four, and five. Then

$$
\sum_Tg_4(T,X_B)\le G(x,y,z):=[x/4+y/6+z/4-2]_+
\le y(x-1)_+/18\le y/6. \tag{3}
$$

To see the first inequality, a positive term requires $a_T\ge2$. If $a_T=2$, positivity forces all four five-sets and four four-sets to contain $T$. The intersection of the four five-sets is exactly $T$, so at most one such term exists and it is at most $1/6$. If a second positive term exists, its two-set $T'$ belongs to exactly three of the four three-sets. Indeed, if all four contained $T'$, any other pair would occur at most once. Also $T'$ is contained in at most three five-sets, and its term is at most $1/6$. In this case $x=y=z=4$ and the sum is at most $1/3$. With just one positive term the displayed $G$ bounds it directly. The other inequalities follow from $x,y,z\in\{0,1,2,3,4\}$. If no pair is in all four three-sets, the same proof gives the sharper bound $5/12$.

For $j=5$, a positive term requires $a_T\ge3$, since the other three layers contribute at most $8/5$. There is at most one such term, and it is at most $y/10\le2/5$, where $y$ counts the relative rank-five sets. The remaining three layers contribute at most two. The maximum incoming charges per direction are consequently $C_4=4/45$ and $C_5=4/105$. If the target gap $D$ strictly exceeds $j+2$, one can multiply a uniform incoming bound by $u_{D-j-2}/\binom D{j+2}$ because the new original chain must hit color $c$ at $p$.

## 3. Estimates at gaps five through seven

Write $F^*$ for the conditional excess after adding the first incoming charges.

**Gap five with singleton ends.** Here $U\le12/5$, and $U\le2$ if there are at most twelve internal sets of color $c$. If some layer has fewer than four $c$-sets, $F^*\le3/10$. Otherwise Hall's theorem matches the four two-sets to the four three-sets by containment. If a matching fails, a Hall-deficient subset and the non-neighbors on the other side form an antichain of size at least five. Each matched edge occurs on four of the $120$ possible permutations. At least three of those four hit color $c$ at relative rank one or four, since each of the two directions has at most one failing choice. At least twelve permutations thus contain a $c$-colored long segment, giving $F^*\le3/10$. Also $u_1\le3$ gives $F^*\le1/5$, and $u_1\le2$ gives $F^*\le0$.

**Gap six.** Write the five layer counts as $(a,b,x,d,e)$. An internal offer requires both relative ranks one and five to be non-$c$. Their joint probability is at most $(6-a)(6-e)/30$. Conditional on those two sets, the middle set must have the donor color, which has probability at most $2/3$. Therefore

$$
F^*\le K_6-\mathbb E J_c,\qquad
K_6=\frac{a+e}6+\frac{b+d}{15}+\frac{x}{20}
+\frac{(6-a)(6-e)}{45}-2
+\frac2{15}\bigl(G(x,d,e)+G(x,b,a)\bigr). \tag{4}
$$

A long left end removes the first $G$ term, and a long right end removes the second. If the total count is at most sixteen, put $s=a+e$ and use (3) to bound $180(K_6+2)$ by

$$
30s+\left(12+\tfrac43(x-1)_+\right)\min(8,16-s-x)+9x+(12-s)^2.
$$

For fixed $x$, this is convex on each of $[0,8-x]$ and $[8-x,8]$. Testing their endpoints gives respective maxima $352,349,354,1069/3,356$ as $x$ runs from zero to four. All are below $360$.

For fixed $a$, (4) is nondecreasing in each other variable. Setting them to four gives the bounds $-11/45,-11/90,1/45,8/45,1/3$, respectively. For singleton ends the last bound improves to $1/4$. If some layer has fewer than four sets, its distance to the nearer end is one, two, or three, and by monotonicity the corresponding upper bounds are $8/45,11/45,13/60$. Otherwise the sum over the two directions of the actual two-set sums in (3) is at most $5/6$. If neither the three-set family nor its complement has four sets through a pair, apply $5/12$ in each direction. If all four three-sets contain a pair, their complements contain any specified pair at most twice. Then apply $2/3$ on the former side and $1/6$ on the latter. Consecutive internal layers also have containment matchings, by the same Hall argument as above. These give four disjoint five-vertex chains. For each, either its first four or last four internal vertices together with the appropriate endpoint give a long segment on three distinct permutations. The different chains give disjoint permutations since their relative rank-three sets differ. This gives $\mathbb E J_c\ge12/720$, hence $F^*\le1/15+4/45+(2/15)(5/6)-1/60=1/4$.

**Gap seven.** Write the counts as $(a,b,x,y,e,f)$. A possible internal offer with center three requires ranks one and five to be non-$c$. Every $c$-colored three-set contains at least one $c$-colored singleton if $a=4$, and is contained in at least one $c$-colored five-set if $e=4$. Failure in either instance yields a five-element antichain. Given the three-set, the orders below and above it are independent. The expected offer is therefore at most

$$
(2x/35)(1-\mathbf1_{a=4}/3)(1-\mathbf1_{e=4}/6).
$$

The center-four estimate is dual. On the left, incoming charges from gaps four and five cost at most $(a/7)(2/15)(e/6)$ and $(2/21)(e/10)$. With

$$
W(a,x,e)=45a+22e+\bigl[9+18(1-\mathbf1_{a=4}/3)(1-\mathbf1_{e=4}/6)\bigr]x,
$$

we obtain $F^*\le K_7=[W(a,x,e)+W(f,y,b)]/315-2$. The coefficient $22$ includes the two incoming charges. Testing $a=4$ or $a\le3$, and $e=4$ or $e\le3$, gives $W\le344$, with bounds $319$ for $a\le3$ and $274$ for $a\le2$. Also $W-22(a+x+e)\le92$, since the remaining coefficient of $x$ is nonpositive when $a=4$ and at most five otherwise. Hence at most twenty internal sets give $F^*<0$. In general $F^*\le58/315$, improved to $33/315$ if $a\le3$ and to a nonpositive bound if $a\le2$.

## 4. Second rearrangement and the structure inequality

At gaps six and seven with a long end, apply (2) again in one long-end direction. Use $[K_6]_+$ after deleting the appropriate incoming term in (4), or $[K_7]_+$. These functions depend only on the interval. For a left offer at gap six the new charge is at most $11/45$ and vanishes if $a\le2$. Indeed the part of (4) before the $G$ terms is at most $1/15$, or $-4/45$ when $a\le2$ by monotonicity. The remaining $G$ term contributes at most $4/45$. Gap seven also requires $a\ge3$ for positivity. The uniqueness of a two-set lying in at least three of the four three-sets gives one positive term at most in (2). Thus the new per-direction bounds are $C_6=(2/28)(11/45)$ and $C_7=(2/36)(58/315)$. The second transfer is applied to a conditional upper bound already containing the first transfer.

At gap eight the entire internal contribution, including incoming charges, is at most

$$
1+8/28+24/56+12/70+2\bigl((4/28)C_4+(4/8)C_5+C_6\bigr)=125/63<2.
$$

For $D\ge9$, use

$$
8/D+8/\binom D2+12(D-5)/\binom D3+2(C_4+C_5+C_6+C_7).
$$

The first three terms decrease from nine onward. The bound is $5647/2835<2$ at nine and less than $1.79$ at ten. Thus at $D\ge10$ we may retain an excess bound of at most $-\gamma$.

After both transfers, the only groups with a positive upper bound have singleton ends, gaps five through seven, and respectively at least $13,17,21$ internal $c$-sets. Their excess is at most $3/10$. These end sets are the first and last chain occurrences of $c$. Summing the probability-weighted bounds proves $n+1-4k\le(3/10)\mathbb E N(X)$. If the internal longest chain had at most $D-2$ vertices, layering by longest-chain length would cover the internal sets by $D-2$ antichains of size at most four. Thus a counted interval contains a $c$-chain through every rank, implying $N(X)\le b$.

## 5. Six-coordinate averaging

At a singleton first end $X_A$, let $T_i$ count how many of the next $i$ coordinates individually extend $X_A$ to a $c$-set. If at least six coordinates remain, define $q_L$ by these disjoint cases.

| Case | $q_L$ |
| --- | --- |
| $T_5=4$ | $3/10$ |
| $T_5=3$ and $T_6=4$ | $9/40$ |
| $T_6=3$ | $1/5$ |
| $T_6=2$ | $1/45$ |
| Otherwise | $0$ |

For each surviving positive group its bound is at most the conditional expectation of $q_L$. At gap five use $T_5=u_1$. At gap six use $T_6=u_1$ and the bounds after (4). When $u_1=4$, one has $T_5=4$ with probability $1/3$, giving expectation $1/4$. At gap seven, if $u_1=4$, then $T_6$ is three or four and $q_L\ge1/5$. If $u_1=3$, the event $T_6=3$ has probability $4/7$ and contributes $(4/7)(1/5)>33/315$. The other cases have nonpositive bounds. Define $q_R$ by duality. Use $3/10$ for a singleton side with fewer than six remaining coordinates.

Condition now only on the first singleton candidate and its prefix. Among the remaining $m$ coordinates, the first six are a uniform sample without replacement. Conditional on $i$ successes, the mean of $q_L$ is

$$
(v_0,\ldots,v_6)=(0,0,1/45,1/5,1/4,1/4,0).
$$

For sampling with replacement at success probability $p$, the mean is the degree-six Bernstein polynomial with coefficients $v_i$. To bound it, take $j$ of six independent Bernoulli probabilities equal to $7/10$ and the remaining probabilities all zero or all one. The resulting means are

| $j$ | Remaining probabilities zero | Remaining probabilities one |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 0 | $3/40$ |
| 2 | $49/4500$ | $51/400$ |
| 3 | $49/625$ | $1629/10000$ |
| 4 | $5929/40000$ | $3687/20000$ |
| 5 | $39347/200000$ | $77721/400000$ |
| 6 | $780129/4000000$ | $780129/4000000$ |

For $p\le7/10$, independently mix zero and $7/10$ for each trial. For $p\ge7/10$, mix $7/10$ and one. Thus the with-replacement mean is a convex combination of entries of the corresponding column, at most $\gamma$.

## 6. The finite error

Write $L_m$ for the maximum of $\mathbb E v_I$ over zero-one populations of size $m$, with $I$ the number of successes in six draws without replacement. Duplicate a uniformly chosen population position and draw from the enlarged population. Both copies are drawn with probability $30/[m(m+1)]$. Otherwise the six original positions are uniform and distinct. In the double-copy case, one can equivalently draw six distinct original positions and pick an ordered pair uniformly, replacing the second value by the first. Given $I=i$, the success count changes by one in each direction with probability $i(6-i)/30$. The original mean minus the mean after duplication is

$$
\frac{\mathbb E h_I}{m(m+1)},\qquad h_i=i(6-i)(2v_i-v_{i-1}-v_{i+1}),
$$

with $h_0=h_6=0$ and interior values $-1/9,-56/45,23/20,2/5,5/4$. If $m\ge8$, draw eight positions first and then subsample six. Given $r$ successes among the eight, the hypergeometric mean of $h_I$ is, in order for $r=0,\ldots,8$,

$$
0,-1/12,-5/7,-15/56,10/21,85/112,3/4,15/16,0.
$$

It is at most one. Hence $L_m\le L_{m+1}+1/[m(m+1)]$. With replacement the repeated-position probability is at most $15/m$, so $\limsup_{m\to\infty}L_m\le\gamma$. Telescoping proves $L_m\le\gamma+1/m$, with $m=6,7$ following from $v_i\le1/4$.

Use weights $w_L=(n-A)/n$ and $w_R=B/n$ on the corresponding singleton sides. Give any missing or long side weight zero. These choices also make sense if at most one disjoint candidate exists. Let $F_{\rm end}$ be the final conditional upper bound after the two transfers. For each group,

$$
F_{\rm end}\le\gamma(1+9/n)+\mathbb E[w_L(q_L-\gamma)+w_R(q_R-\gamma)\mid\text{group}].
$$

If the weight sum is at most $1+9/n$, the right side is nonnegative. A positive group has two singleton ends with gap five through seven, so the weight sum is at least one and either directional expectation bounds its excess. If the weight sum exceeds $1+9/n$, both ends are singleton and $D\ge10$. The left side is at most $-\gamma$, and the right side is at least $-\gamma$ since the weight sum is at most two.

Finally condition each weighted term on its own singleton side and exterior only. The bound for $L_m$ shows its expectation is at most $1/n$. For fewer than six remaining coordinates use $m(3/10-\gamma)\le1$. Summing across colors proves the finite inequality of the theorem. At $n=R_k(D_5)-1\ge4k$, the additive term $(2+9\gamma)k/n$ is less than one, giving the ceiling bound. The case $n<4k$ is immediate. The floor bound follows directly from the structure inequality.

## Verification status

This is the English presentation of the project's combinatorial manuscript. See the [Lean documentation](../lean/README.md) for the formally verified subarguments and the remaining interfaces.
