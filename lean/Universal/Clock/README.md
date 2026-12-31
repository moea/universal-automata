# A common clock on the streets

This supplement to [Optimal Costs of Exact Square-Block Simulation and Thirteen Universal Classes of Two-State Isotropic Cellular Automata](../../../papers/intrinsic/intrinsic.pdf) gives an alternative proof of Theorem 4. The paper synchronises two waves by direction. Here every wire, even one that goes to a neighbouring square, has the same delay.

Use **cross**, **fork**, **and** and **join** in the port order of Lemma 3. One operation occupies a square of 13 by 13 primitive tiles. One tick takes 21 steps of $U$. The [formal bound](Bound.lean) assumes a periodic circuit, an injective code, a valid start and a schedule for every configuration. The construction of the schedule from a local rule below is a written argument. To check the routing, costs and [auxiliary facts](Logic.lean), run `lake build Universal.Clock` in `lean/`.

## How a detour sets the time

Even rows run east, odd rows west, even columns south and odd columns north. Colour the operation at $(x,y)$ by $x+y+2xy$ modulo four. A horizontal step adds $(-1)^y(1+2y)\equiv1$ and a vertical step adds $(-1)^x(1+2x)\equiv1$. Wires between gates of colour zero therefore take a multiple of four ticks.

Consider a wire from the east output at $(0,0)$ to the north input at $(8,4)$. Travel through $(6,0),(6,3),(3,3),(3,-2),(8,-2)$ in order. The delay is $6+3+3+5+5+6=28$ ticks. Moving the westbound run from row 3 to row 5 adds two ticks on the way down and two on the way up. The delay becomes 32. The two streets cross at $(3,0)$, where a **cross** passes both signals. The turn at $(6,0)$ uses both streets, so we must reserve that intersection.

## Routing

Repeat a circuit with at most $n$ gates and $n$ wires per square, $n\ge1$. Each wire connects an east or south output to a west or north input in the same square or one of its eight neighbours. Each port is used at most once. Take side $M=6400n$ operations. Write $(d_x,d_y)$ for the receiving square’s displacement from the sending square.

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

## A scheduled round

Arrange $H$ layers cyclically, each feeding the next. The first consists of joins whose east outputs serve as registers. Leave unused inputs quiet and discard spare outputs. Initially only registers show bits. Each tick advances every bit along its wire, independently at crossings. After $4M$ ticks only the next layer can show results, apart from spare outputs which die on the next tick. Induct on the layers. At the return to the registers no spare is produced, so the picture is restored with the new bits.

Each cell of $U$ contains two by two primitive tiles. Thus the side is $13M/2=41\,600n$ cells and the time is $21\cdot4MH=537\,600nH$ steps. In `CA.Clock.Compiled.bound` the parameter $h$ counts layers before the return, so $H=h+1$.

## From a local rule to a schedule

For each state $s\in S$ use one register $X_s(p)=[c(p)=s]$ at target cell $p$. This gives an injective code. With neighbourhood list $(u_i)_{i=1}^m$ and local rule $f$, compute

$$
 X'_s(p)=\bigvee_{w\in S^m:\ f(w)=s}\ \bigwedge_{i=1}^m X_{w_i}(p+u_i).
$$

Exactly the actual neighbourhood word passes. An empty disjunction is quiet. For an empty neighbourhood add a dummy central argument. An empty alphabet has no configurations to simulate.

Fork each bit into $m$ copies. Move copy $i$ by $-u_i$ in $K=\max_j\|u_j\|_\infty$ hops, allowing diagonal and stationary hops. Each hop ends at a join with one quiet input. Fork again for the $|S|^{m-1}$ words needing that copy, test each word and join the results by output state. Use binary trees throughout, padding shorter branches with joins with one quiet input. Return the results to the registers. Every register is now the required indicator of the next state, and the same schedule works for every starting configuration.

## Sizes

Put $q=|S|\ge1$, $r=q^m$ and $\ell(k)=\lceil\log_2 k\rceil$. The five stages and the return give
$$
 H=2\ell(m)+K+\ell(q^{m-1})+\ell(r)+1,\qquad n\le qmK+5mr+q\ell(r).
$$
Indeed, pairing consecutive bits reduces $k$ inputs to $\lceil k/2^j\rceil$ after $j$ layers. Summing over $j=1,\ldots,d$ costs at most $k-1+d$ gates for $k>0$, hence at most $2(k-1)$ at minimum depth. Reverse the trees for forks. Both forking stages together cost at most $2(mr-q)$ gates, the hops $qmK$, the tests $2r(m-1)$ and the final joins at most $r+q\ell(r)$. Add $q$ registers and count one wire per gate plus a second for each of the $mr-q$ forks.

## Binary targets

For two states on the cross, $H=3+1+4+3+5+1=17$. Making five copies of each register uses $2(3+2+1)=12$ gates. The hops take 10. Each copy feeds 16 words, using $10\cdot15=150$ gates. The 32 tests take $32(3+2+1)=192$ gates and the two output trees together at most $\sum_{j=1}^5(32/2^j+1)=36$. Including the two registers gives at most 402 gates. Add a second wire for each of the $2(5-1)+10(16-1)=158$ forks, giving $n=560$ as a uniform bound.

| Construction | Side in cells of $U$ | Steps per generation |
|---|---:|---:|
| [Common clock](../Clock.lean) | 23,296,000 | 5,117,952,000 |
| [Original cubic layout](../Crossing.lean) | 650 | 4,200 |
| [Compact cubic layout](../Compact.lean) | 572 | 3,696 |
