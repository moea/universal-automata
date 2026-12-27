# The common clock in Section 6.2

These are the coordinates for Lemma 3 and the gate count behind the comparison in Section 6.3. Distances count squares of 13 by 13 primitive tiles. One tick takes 21 steps of U. The side is $M=6400n$, where $n$ bounds both gates and wires per square. The displacement of a wire is the receiving square’s offset $(d_x,d_y)$.

## Routing

Number gates and wires separately from zero, using indices below $n$. Put $P=64n$ and gate $j$ at $(50P+64j,50P-64j)$. Both coordinates are multiples of four, so its colour is zero and its main input comes from the west. For wire $e$ let $A,B$ be its endpoints, including the translation $M(d_x,d_y)$ of the receiving square. Write
$$
 R_e(d)=64e(1,1,1,1)+P\begin{cases}
 (65,-10,10,-65)&d=-1,\\
 (80,30,70,20)&d=0,\\
 (95,70,130,105)&d=1.
 \end{cases}
$$
Start at $A$, going four steps south first if sending south. Alternate horizontal and vertical runs using the two lists in order, $X_1,Y_1,\ldots,X_4,Y_4$, where
$$
 X=R_e(d_x)+(8,13,20,25),\qquad
 Y=R_e(d_y)+(13,8,25,20).
$$
Then go east to $B_x$ (to $B_x-4$ if entering from the west), south to $B_y$, and east the remaining four steps if any.

In either axis the five long runs go $+,-,+,-,+$, as required by the street parities. Keeping only the multiples of $P$ in the layout gives lengths from $15P$ to $75P$. The gate and wire indices and the residues move each endpoint by at most $P$. For example, leaving gate $j$ eastwards with $d_x=-1$ gives a first run of length $15P+64(e-j)+8$. The two backwards runs total $(1-d/2)M$ before offsets. The offsets subtract 10 horizontally and add 10 vertically. Since the gate coordinates sum to $M$ in each square's frame, the length is
$$
 M(d_x+d_y)+2M(2-d_x/2-d_y/2)=4M.
$$

To check intersections, reduce the coordinate of a street modulo 64. The four internal residues identify the run on that axis. Reduction modulo $P$ then identifies the wire. The remaining residues $0,\pm4$ identify gate lines and their offsets, and reduction modulo $P$ identifies the gate. Only a gate line can be shared, and there one run is a four-step stub. The other has length at most $77P$, so they meet only at the gate, even modulo $M$. Thus no bend or gate is crossed, and all other meetings use **cross**.

Turn $b$ into $a$ by a join with $a$ quiet. Turn $a$ into $b$ by a fork, discarding the straight copy. Also discard the second output of **and**. The next tile kills a main bit by **and** and the other bit by **fork**. Its companion input is quiet because the possible street residues $-4,0,4,8,13,20,25$ are never consecutive. This works simultaneously for every translate.

## Sizes

For a neighbourhood list of length $m$ with offsets $u_i$, put $q=|S|\ge1$, $r=q^m$, $K=\max_i\|u_i\|_\infty$ and $\ell(k)=\lceil\log_2 k\rceil$. The five stages and the return give
$$
 H=2\ell(m)+K+\ell(q^{m-1})+\ell(r)+1,\qquad n\le qmK+5mr+q\ell(r).
$$
Indeed, pairing consecutive bits reduces $k$ inputs to $\lceil k/2^j\rceil$ after $j$ layers. Summing over $j=1,\ldots,d$ costs at most $k-1+d$ gates for $k>0$, hence at most $2(k-1)$ at minimum depth. Reverse the trees for forks. Both forking stages together cost at most $2(mr-q)$ gates, the hops $qmK$, the tests $2r(m-1)$ and the final joins at most $r+q\ell(r)$. Add $q$ registers and count one wire per gate plus a second for each of the $mr-q$ forks.

## Binary targets

For two states and the von Neumann neighbourhood, $H=17$. The first four stages use $12,10,150,192$ gates and the two output trees together at most $\sum_{j=1}^5(32/2^j+1)=36$. Including the registers and extra wires gives $n=560$ as a uniform bound.
