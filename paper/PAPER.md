# Thirty-Two Universal Cellular Automata with Two States and Four Neighbours

Moe Aboulkheir

*Draft. © 2026 Moe Aboulkheir. This paper is licensed under [CC BY 4.0](LICENSE); the proofs and data that come with it are in the public domain ([CC0 1.0](../LICENSE)).*

<!-- Interactive hooks: comments of the form "demo: name" mark places where a live figure can replace a static one. -->

## Abstract

In 1970 Banks showed that a two-dimensional cellular automaton can compute anything although its cells have only two states, look only at their four nearest neighbours, and treat all directions alike.
There are 4,096 rules of this kind, or 2,080 if we do not distinguish a rule from its negative. We show that at least 32 of these 2,080 can compute anything, in one of two senses.

*Seven rules are intrinsically universal*: they can simulate every cellular automaton of the plane, cell by cell and step by step. One is Banks' rule; to our knowledge the other six are new. Three of these work with the same patterns as Banks' rule, and three need a different signal. They belong to a family of eight closely related rules; for the eighth the question is open. The proof goes through a small automaton U made of tiles and one-way streets: each of the seven rules simulates U, and U simulates everything.

*Twenty-five further rules are computationally universal* in the weaker, classical sense: each can run Rule 110, by one shared circuit whose wires are used only once. For two of them universality was known.

That the seven rules are intrinsically universal, and that the twenty-five run Rule 110 for ever, is proved completely in the proof assistant Lean 4. That the twenty-five are therefore universal rests on Cook's theorem about Rule 110, which we quote, and on a short written argument.

**Contents.** [1 Introduction](#1-introduction) · [2 Definitions](#2-definitions) · [3 Results](#3-results) ·
*Intrinsic universality:* [4 Signals](#4-the-two-signals) · [5 The street automaton U](#5-the-street-automaton-u) · [6 U is universal](#6-u-is-intrinsically-universal) · [7 Seven rules simulate U](#7-seven-rules-simulate-u) · [8 Rules whose wires cannot bend](#8-the-eight-rules-whose-wires-cannot-bend) ·
*Computational universality:* [9 Rule 110 in twenty-five rules](#9-rule-110-in-twenty-five-further-rules) ·
[10 Verification](#10-what-has-been-verified-and-how) · [11 Related work and novelty](#11-related-work-and-novelty) · [12 Open questions](#12-open-questions) · [References](#references)

## 1. Introduction

How simple can a universe be and still contain computers? For cellular automata, von Neumann answered with 29 states per cell and four neighbours [1], Codd with 8 states [2], and Banks with only 2 [3, 4].
In Banks' two-state rule only two things ever change: a live cell at a corner dies, and a dead cell with three or four live neighbours is born.

Banks' thesis ends with suggestions for further study. The first is this [4, p. 47]:

> Are there other two-state, five-neighbor infinitely configured universal cellular automata? If we restrict ourselves to isotropic cells [...] then there are only twelve transition rules that can be written, one of these being specified (the quiescent non-transition requirement). Thus there are only 2¹¹ automata in this class in all.
> One other has been found.

By "transition rules" Banks means the twelve entries of a rule table (Section 2.2). The thesis fixes one of them: a dead cell with four dead neighbours stays dead. That leaves 2,048 rules. We let this entry be chosen freely too, which gives 4,096, but all 32 rules we exhibit meet that condition. He did not say which other one he meant. This paper takes up his question. The family is small enough to list completely (Section 2), and the meaning of "universal" can now be made precise (Section 2.5).

**Two strengths of universality.** A rule can be universal because it can carry out any calculation somewhere in the plane, or because it can reproduce the behaviour of any other cellular automaton everywhere at once. The second is stronger. In our constructions the difference shows in the wires.
If a wire can carry signal after signal for ever, blocks of circuitry can act as the cells of another automaton. If a wire is spoilt by its first signal, a calculation can still run, but it has to move on into fresh circuitry at every step.
We prove the stronger property for seven rules (Sections 4 to 7) and the weaker one for twenty-five others (Section 9).

**Approach to the stronger result.** Banks' own argument, and the usual ones after it, build circuits of wires and gates and then explain how circuits can be laid out so that all signals arrive in time. That last step is long and hard to check.
We avoid it with an automaton in between, called **U**, in which there is nothing to lay out. Its cells are tiles on a grid of one-way streets, and in every step each tile takes two bits in and sends two bits on.

The proof has two halves:

1. *Each of the seven rules simulates U* (Section 7). U has only four kinds of tile, so for each rule we need only four small patterns of live and dead cells, in four orientations.
2. *U simulates every cellular automaton* (Section 6). This has to be done only once, for all seven rules together.

Simulations can be composed, so the two halves give the theorem. Lean checks both, and also the weaker result (Section 10).

The second half can be used again. It turns U into a test for universality: whoever finds the four small patterns in another two-state rule has only to check 256 finite cases to know that this rule is intrinsically universal.

**Why not Conway's Game of Life?** Durand and Róka describe how Life simulates other automata [12], but parts of their construction are only sketched. Myreen and Carneiro have verified by machine a circuit in Life that runs Life itself [25]. Intrinsic universality needs more: a construction for every automaton, with a proof for all of them at once. That is what Section 6 does for U. Life is also harder to build in our rules. The only block for it that we have, for four of the seven rules, has 384 x 384 cells and takes 5,472 steps (Section 12), while a tile of U in the same rules has 69 x 69 cells and takes 87.

## 2. Definitions

### 2.1 Cellular automata

A *two-dimensional cellular automaton* consists of a finite set S of states, a finite *neighbourhood*, which is a list of offsets in Z², and a *local rule* giving the next state of a cell from the current states of the cells
at those offsets from it. A *configuration* assigns a state to every cell of the infinite grid Z². All cells are updated at once. This defines the *global map* F, which takes a configuration to the next.

Here S = {0, 1}. We call 1 *live* and 0 *dead*. A pattern is *still* if F leaves it unchanged.

### 2.2 The neighbourhood and its twelve cases

The *von Neumann neighbourhood* of a cell is the cell itself and the four cells that share an edge with it: up, right, down and left. Diagonal cells are not included. (Banks counts the cell itself and says "five-neighbor".)

The four neighbours can be live or dead in 2⁴ = 16 ways. A rule is *isotropic* if rotating or reflecting the four neighbours never changes the outcome. Under these symmetries the sixteen arrangements fall into six classes, named after the number of live neighbours: **0**, **1**, **2a**, **2o**, **3** and **4**. They contain 1, 4, 4, 2, 4 and 1 arrangements.

Two is the only number of live neighbours that gives two classes. The two can be *adjacent*, at right angles, for example up and right (2a), or *opposite*, in line, for example up and down (2o), and no rotation or reflection turns one into the other.

We say that a cell is *in class 2a* if exactly two of its neighbours are live and these are adjacent, and similarly for the other classes. The class describes the neighbours only; the cell itself may be live or dead. The class and the cell's own state together give twelve cases, and a rule is a free choice of outcome in each:

![The twelve cases](figures/fig-neighbourhoods.png)

**Figure 1.** The twelve cases, with one arrangement drawn for each class. Top row: the centre cell is dead, does it become live? Bottom row: the centre is live, does it stay live? The bit numbers are used in Section 2.3.

<!-- demo: rule-picker (twelve switches, shows number and name) -->

**Proposition 1.** There are 2¹² = 4,096 two-state isotropic rules with the von Neumann neighbourhood.

*Proof.* An isotropic rule is constant on each of the twelve cases above, and any assignment of outcomes to them is isotropic. ∎

If the outcome depends only on the *number* of live neighbours and the cell's own state, the rule is called *outer-totalistic*. These are the 2¹⁰ = 1,024 rules that treat 2a and 2o alike.
None of the rules in Theorem A below is of this kind: in each, a live cell with two live neighbours survives if they are opposite and dies if they are adjacent.

### 2.3 Names and numbers of rules

**Names.** We write **B** followed by the classes in which a dead cell is *born*, then **S** followed by those in which a live cell *survives*. Banks' rule is **B34/S012o34**: a dead cell is born with three or four live neighbours,
and a live cell survives except with exactly two live neighbours at right angles.

We also use the letters for single entries: *B3 is on* means that a dead cell with three live neighbours is born, *S2a is off* means that a live cell in class 2a dies, that is, one with exactly two live neighbours that are adjacent.

**Numbers.** Number the classes 0, 1, 2a, 2o, 3, 4 as k = 0, 1, 2, 3, 4, 5. The *number* of a rule is

> **(sum of 2ᵏ over the classes in B) + (sum of 2⁶⁺ᵏ over the classes in S).**

| class | 0 | 1 | 2a | 2o | 3 | 4 |
|---|---|---|---|---|---|---|
| birth adds | 1 | 2 | 4 | 8 | 16 | 32 |
| survival adds | 64 | 128 | 256 | 512 | 1024 | 2048 |

*Example.* B34/S012o34 has number 16 + 32 + 64 + 128 + 512 + 1024 + 2048 = **3824**.

This is the rule table itself, read as a binary number, as in Wolfram's numbering of one-dimensional rules [5]. So every number from 0 to 4095 is exactly one rule. Wuensche and Gómez Soto [6] index isotropic automata in the same spirit, with one output per symmetry class, but in a different order, so their numbers need not agree with ours.
The common notations for outer-totalistic rules, used by the program Golly [7] and by Packard and Wolfram [8], cannot separate 2a from 2o. The number is only a label; whenever the behaviour matters we give the name too.

### 2.4 Exchanging live and dead

Renaming live as dead and dead as live turns a rule F into another rule F*, which does the same thing in negative. An entry of F* is found by exchanging the cell's state, exchanging class 0 with 4 and 1 with 3 (2a and 2o stay), and
negating the outcome. For example 3824* = 3844. A rule and its exchange have the same computing power, so we count them as one. The exchange groups the twelve entries into six pairs, and in a rule that is its own exchange one entry of each pair fixes the other. So 2⁶ = 64 rules are their own exchange, which leaves (4096 + 64)/2 = 2,080 essentially different rules.

### 2.5 Universality

Several properties are called universality. We need to keep them apart.

**Definition 1 (intrinsic universality).** A two-dimensional cellular automaton F is *intrinsically universal* if for every two-dimensional cellular automaton f, with any finite state set S and any finite neighbourhood, there are positive integers
W and G and an injective map from S to W x W patterns of F such that, writing E(c) for the configuration obtained from c by replacing every cell by its pattern,

> F applied G times to E(c) equals E(f(c)), for every configuration c of f.

In words: each cell of f becomes a square block, G steps of F do one step of f everywhere at once, and the result is again a valid encoding, so the simulation runs for ever. For a single f we say that F *simulates* f. This is the standard notion, for the
special case of square blocks without a shift: E shows that f is a subautomaton of a rescaling of F, which is Definition 1 of Ollinger [9] (see also [10, 11]). The idea goes back to Banks [3, 4].

**Definition 2 (computational universality).** F is *computationally universal*, or *Turing universal*, if some universal Turing machine can be simulated in F. Here we ask for two things: a program can work out the starting configuration of F from the input of the machine, and one can tell that the machine has halted by looking at finitely many cells at a time, at times and places known in advance. This is a convention, not a notion that we have formalized; others are possible [12]. One distinguishes *strong* universality, where the machine and its input are a finite pattern on a uniform background, from *weak* universality, where the starting configuration may be infinite, provided it is put together from finitely many periodic pieces.

**How they are related.** Intrinsic universality implies computational universality, because some cellular automata simulate Turing machines [9]. The converse is false [9]. The difference is what gets simulated.
A Turing universal rule can *compute the result* of any other automaton, perhaps by a long calculation in one corner of the plane. An intrinsically universal rule *reproduces its behaviour*: every cell in its own place, all in parallel, at constant speed.

**Remark (infinite patterns are necessary).** In all rules of Theorem A, a dead cell with at most one live neighbour stays dead. So a finite pattern never grows beyond its bounding box, can take only finitely many shapes, and cannot compute without
bound. So none of them is strongly universal, and the infinite starting pattern cannot be avoided. Banks says this of his own rule: two states and five neighbours are enough "but require an infinite initial configuration" [3]. The same holds for the rules of Theorem D, which all have B0 and B1 off. A uniform background of live cells does not help: in the eight rules with S4 off, those with numbers below 2048, it dies in one step, which leaves a finite pattern on a dead background; in the other 24, where S3 and S4 are on, it confines finite patterns in the same way.

### 2.6 Wires, signals and "Banks' signal"

A **wire** is a straight band of live cells, three cells wide, with dead cells on both sides. In the rules of Theorem A a wire is still. Where a wire ends, changes direction or meets others there is a *part*, a small still pattern: a *turn* leads a signal round a corner, a *splitter* makes two signals out of one, a *gate* lets a signal pass or not, depending on a second one.

A **signal** is a small group of dead cells in a wire that travels along it. A signal has a *centre*, in the middle row, and a *side*: the edge of the wire that it cuts, called *left* or *right* as seen when facing the direction of travel.

**Definition 3 (Banks' signal).** *Banks' signal* is the group of two dead cells consisting of a centre and the cell on the side edge one step ahead of it. A rule *carries* it if the group moves one cell per step with unchanged shape and leaves the wire intact behind it.

![Banks' signal at three moments](figures/fig-def3.png)

**Figure 2.** Banks' signal at three moments, moving right. The marked cells are dead; the marks only show their roles. Its side is left, seen in the direction of travel.

<!-- demo: signal rule=3824 -->

Banks draws exactly this wire and writes: "The gap in the wire is the signal" [4, p. 13].

**Definition 4 (two-phase signal).** The *two-phase signal* alternates between two shapes: the *plain* shape, which is that of Banks' signal, and the *trailing* shape, which has one more dead cell directly behind the centre. The centre moves one cell per step. A rule *carries* it if the two shapes follow each other in this way and the wire is intact again behind the signal.

![The two-phase signal at three moments](figures/fig-def4.png)

**Figure 3.** The two-phase signal at three moments, moving right, with its side on the left.

<!-- demo: signal rule=3792 -->

These two signals are the ones used for the stronger result. The wires and signals of Section 9 are different.

## 3. Results

### 3.1 Intrinsically universal rules

Call the rule with number 3728, **B3/S12o34**, the *core rule*. The rules studied here form a family of eight: the core rule together with any choice of three further entries,

> **3728 + 8p + 32q + 64r,** where p, q, r are 0 or 1:
> p = birth between two opposite live cells (**B2o**), q = birth inside four live cells (**B4**), r = survival of an isolated live cell (**S0**).

**Theorem A (proved in Lean).** The following seven rules, and their exchanges, are intrinsically universal.

| rule | name | B2o | B4 | S0 | signal | exchange |
|---|---|---|---|---|---|---|
| **3824** (Banks) | B34/S012o34 | | yes | yes | Banks' | 3844 |
| **3832** | B2o34/S012o34 | yes | yes | yes | Banks' | 3332 |
| **3760** | B34/S12o34 | | yes | | Banks' | 3876 |
| **3768** | B2o34/S12o34 | yes | yes | | Banks' | 3364 |
| **3792** | B3/S012o34 | | | yes | two-phase | 3908 |
| **3800** | B2o3/S012o34 | yes | | yes | two-phase | 3396 |
| **3736** | B2o3/S12o34 | yes | | | two-phase | 3428 |

The proof goes through the automaton U of Section 5, which is itself intrinsically universal (Theorem C). The rules 3832, 3760 and 3768 are new in a weaker sense than the last three: these rules differ from Banks' rule only in the entries B2o and S0, and the patterns we use for Banks' rule work unchanged in all four, whether these entries are on or off. The rules 3792, 3800 and 3736 do not carry Banks' signal and need patterns of their own.

The eighth rule of the family is not part of the theorem. This is the core rule itself, 3728, which has none of the three further entries. It carries the two-phase signal, but whether it is intrinsically universal is **open** (Section 12).

<!-- demo: cube of eight rules -->

**Theorem B (proved in Lean).**

1. Of the 4,096 rules, exactly eight carry Banks' signal.
2. Exactly eight others carry the two-phase signal.

In each of these two groups, four rules have B2a on, that is, a dead cell in class 2a is born. Together these are eight rules. For each of them, take any still pattern, and let X consist of its live cells and its *holes*, the dead cells with four live neighbours.

3. Every connected piece of X that contains a 2 x 2 square contains in full every row it meets, or in full every column it meets.
4. Separate pieces do not influence one another: if two starting configurations have all their live cells in X and agree on a piece, they agree on it for ever.

The other four of each group make up the family above: the seven rules of Theorem A and the core rule 3728.

A wire three cells wide contains 2 x 2 squares. So in those eight rules a wire in a still pattern never bends, branches or ends: with its holes filled, it belongs to an endless straight band, a half-plane or the whole plane.

This is a statement about the shape of wires, not about everything that can happen to a signal in them. For example, in four of the eight rules a wire with one missing cell can absorb a signal (Section 8). Nor does it make the eight rules non-universal: they might compute with other signals, or with parts that never rest. About the thousands of rules that carry neither signal, Theorem B says nothing.

### 3.2 Computationally universal rules

*Rule 110* is the one-dimensional two-state automaton in which a cell becomes 1 exactly when it or its right neighbour is 1 and the three cells left, centre and right are not all 1. Cook proved that it is computationally universal [17].

**Theorem D (proved in Lean).** The following twenty-five rules, and their exchanges, can run Rule 110 for ever, from every starting row.

> 452, 1476, 1736, 1808, 1816, 1872, 1880, 1988, 3200, 3208, 3216, 3232, 3240, 3248, 3264, 3272, 3280, 3296, 3304, 3712, 3720, 3744, 3776, 3784, 3808

**Corollary.** These rules are computationally universal, in the weak sense of Definition 2. This follows from Theorem D and Cook's theorem (Section 9).

Names, sizes and exact meaning are in Section 9. Four of the rules, 3200, 3264, 3712 and 3776, have no births at all and are certainly *not* intrinsically universal. For the other twenty-one we do not know.

### 3.3 Together

| | rules | with exchanges | evidence |
|---|---|---|---|
| intrinsically universal (Theorem A) | 7 | 14 | proof checked by Lean |
| computationally universal; whether intrinsically is open (Theorem D) | 21 | 42 | proof checked by Lean that they run Rule 110; Cook's theorem [17] quoted; the corollary is a written proof |
| computationally universal, but not intrinsically (Theorem D, Proposition 2) | 4 | 8 | the same; that they are not intrinsically universal is also proved in Lean |
| **computationally universal, total** | **32** | **64** | |

The rules of Theorem A are also computationally universal, since the stronger property implies the weaker. No two of the 32 rules are exchanges of each other. So at least 32 of the 2,080 essentially different rules are computationally universal. This is a lower bound, and the truth may be much higher (Section 12).

## 4. The two signals

Which rules carry which signal can be read off a picture. Draw the wire with its signal and write into every cell the one entry of the rule table that decides what happens to it. Compare this with the picture one step later, in which the signal should have moved on by one cell.
Where a cell has to become or stay live, its entry must be on; where it has to die or stay dead, its entry must be off.

Each label names the entry that applies to its cell, not the outcome. For example, in Figure 4 the cell with an orange border in the top row is live now. Its right and lower neighbours are live, and its upper and left neighbours are dead, so it is in class 2a. Since it is also live, its label is S2a. In the picture one step later it is dead, so S2a must be *off*.

**Lemma 1 (Banks' signal).** A rule carries Banks' signal if and only if it has B0, B1, S2a *off* and B3, B4, S1, S2o, S3, S4 *on*. These are the eight rules 3760, 3764, 3768, 3772, 3824, 3828, 3832, 3836.

![One step of Banks' signal](figures/fig-signal-1.png)

**Figure 4.** One step of Banks' signal, moving right. Left: each cell is labelled with the entry that decides its next state. Right: the wanted result.

*Proof.* In the picture, the two cells with a green border must become live, so B3 and B4 are on. The two with an orange border must die, so S2a is off. All other cells must stay as they are, so S1, S2o, S3 and S4 are on, and B0 and B1 are off. These are nine entries. The other three, B2a, B2o and S0, appear nowhere in the picture, so they are free, which leaves 2³ = 8 rules. ∎

**Lemma 2 (two-phase signal).** A rule carries the two-phase signal if and only if it has B0, B1, B4, S2a *off* and B3, S1, S2o, S3, S4 *on*. These are the eight rules 3728, 3732, 3736, 3740, 3792, 3796, 3800, 3804.

![Two steps of the two-phase signal](figures/fig-signal-2.png)

**Figure 5.** The two steps of the two-phase signal, moving right: from the plain to the trailing shape, and from the trailing to the plain shape.

*Proof.* The first step differs from Lemma 1 in one cell only: the centre must now stay dead, so B4 is off. So it becomes the trailing cell. In the second step three cells must become live, all by B3, and again two must die by S2a. No entry is asked to be both on and off. The two steps together fix the same nine entries as before, and B2a, B2o and S0 are again free. ∎

## 5. The street automaton U

Take the plane divided into square **tiles**, in columns x and rows y, with y counted downwards. Every row and every column is a one-way street: even rows run east and odd rows west, even columns run south and odd columns north.

![The streets and the four kinds of tile](figures/fig-streets.png)

**Figure 6.** Left: the streets. Right: the four kinds of tile, drawn where a comes from the west and b from the north.

<!-- demo: street automaton (click tiles, send pulses) -->

Every tile has a **kind**, which never changes, and shows two bits: one to the next tile along its row, one to the next tile along its column. In one step every tile reads the bit shown by the tile before it in its row and the bit shown by the tile before it in its column, and computes its own two bits from them.

Of the two inputs, one has the other on its left, as seen when travelling along. This is the *main* input, called a; the other is called b. The main input comes along the row if x + y is even and along the column if x + y is odd, so the four orientations of a tile are quarter turns of one another.

**Definition 5 (the automaton U).** There are four kinds of tile:

| kind | goes on in the direction of a | goes on in the direction of b | in words |
|---|---|---|---|
| **bounce** | b | a | both signals turn, side by side |
| **main on** | a | 0 | a goes straight on, b is absorbed |
| **other on** | 0 | b | b goes straight on, a is absorbed |
| **gate** | a AND NOT b | a AND NOT b | a passes unless b is there, and leaves both ways |

The directions of the streets repeat every two tiles. So, as a cellular automaton in the sense of Section 2.1, a cell of U is a square of 2 x 2 tiles. (Below we count in tiles.) A tile has 4 kinds and 2 bits, that is 16 possibilities, so U has 16⁴ = 65,536 states, and its neighbourhood is that of von Neumann.

We chose these four kinds because **in none of them does one signal cross another**, which makes them easier to build in a two-state rule. The next section shows how to make crossings from them.

**Theorem C (proved in Lean).** U is intrinsically universal.

## 6. U is intrinsically universal

The proof is a chain of three simulations. Simulations compose: if F simulates g and g simulates h, then F simulates h. The block sizes multiply, and so do the numbers of steps.

### 6.1 Crossings

Let U⁺ be the street automaton with the following eleven kinds of tile instead of four; again a cell is 2 x 2 tiles. In all of them the inputs are a and b as before, and the pair gives what goes on in the direction of a and in the direction of b.

| kind | output | kind | output |
|---|---|---|---|
| **cross** | (a, b) | | |
| **fork A** | (a, a) | **fork B** | (b, b) |
| **and A** | (a AND b, b) | **and B** | (a, a AND b) |
| **join A** | (a OR b, 0) | **join B** | (0, a OR b) |
| **only A** | (a, 0) | **only B** | (0, b) |
| **turn A** | (b, 0) | **turn B** | (0, a) |

**Lemma 3.** U simulates U⁺. Every tile becomes a square of 9 x 9 tiles, and every step 17 steps.

![A crossing made of 9 x 9 tiles](figures/fig-crossing.png)

**Figure 7.** A crossing built from the four kinds of U. The large arrows are the inputs and outputs of the whole square. Inside a tile, blue is its own main input a, red its other input b, purple a gate. Yellow dots: bits that are 1 at rest.

<!-- demo: crossing (send a, b or both) -->

*Proof.* For each of the eleven kinds, and for each of its four orientations, there is a square of 9 x 9 tiles of U with some bits set to 1 at rest. (The four squares of a kind are separate patterns, not always quarter turns of one another.) Figure 7 shows the one for *cross*, at rest. The two inputs enter along the middle row and the middle column. The middle street of the square in column x is street 9x + 4, which is even exactly if x is even, so it runs in the same direction as street x of U⁺. The same holds for rows.
The square works if, for each of the four combinations of inputs, nothing leaves it before step 17, and at step 17 it is again as it was at the start, except that the two output bits stand at the exits. Then all squares of the plane can be run separately: they exchange nothing except these bits.
The output bits of the previous round need no cases of their own. At the start of a round they stand at the exits, the neighbouring squares read them in the first step, and they have no other effect. The encoding is injective: the kinds of the tiles in a square show which of the eleven kinds it stands for, and its two exits show the two bits.
Lean runs the eleven squares in the four orientations with four combinations of inputs, 176 runs in all. ∎

### 6.2 A cell made of tiles

**Lemma 4.** Let f be an automaton with n ≥ 1 states and the von Neumann neighbourhood, and let N = n⁵ be the number of entries in its table. Then U⁺ simulates f. Every cell becomes a square of L x L tiles and every step G steps, where

> **L = 124 + 48n + 4N,  G = 200 + 96n + 8N.**

*Proof.* Almost all tiles of the square are of kind *cross*, so a bit 1, called a *pulse*, runs straight along its street, one tile per step. A few other tiles fork, join or combine pulses. L is even, so the square consists of whole cells of U⁺, and the streets run in the same directions in every square.

The state of a cell is stored as a **moment**: the time at which a pulse passes. A table needs a **place**: one column for each state. So in every round the square turns moments into places, looks up the new state, and turns its place back into a moment.

**A state is a moment.** Each square has one pulse for its state. It runs east on a certain row H, and for state z, where z = 0, 1, ..., n − 1, it starts in column 12 + 12n + 4z. (For n = 2 this is row 86, counted from 0, and columns 36 and 40.) So the pulse for state z + 1 is always 4 tiles ahead of the pulse for state z: it passes every later point 4 steps earlier.
The pulse is forked, and four copies go to the neighbouring squares. The square also receives a pulse from each of its four neighbours. Every copy makes a detour of fixed length, the same for all states, so its moment still tells the state.

![State pulses and the strobe](figures/fig-moment.png)

**Figure 8.** Left: the same row with the pulses for three states. Right: a pulse running east (blue, violet or red, depending on the state) and the strobe running west (green). Downwards is later. They meet in the column that belongs to the state.

**From moments to places.** A second pulse, the *strobe*, runs round a loop that is exactly G tiles long, so it comes by at the same time in every round. It runs towards the pulse that is to be read. If that pulse is 4 steps earlier, the two meet 2 tiles further along. So the meeting place tells the state.
We therefore put one column for each state along this stretch, two tiles apart. An *and* tile at the top of each column lets a pulse in only if both arrive together. This happens in column z if the state is z, and in no other column. The strobe passes the columns of all five cells in turn, so five columns carry a pulse, one for each cell.
(In the square the two pulses run on parallel streets, and the first sends a copy down every column to the street of the strobe. This delays all copies equally.)

![A small table with one row getting through](figures/fig-table.png)

**Figure 9.** The table, drawn for two cells with two states instead of five cells. Here the left neighbour is in state 1 and the cell itself in state 0. Green: the strobe, and the columns it has opened. Squares: *and* tiles, filled if their column carries a pulse. Blue: the pulses along the rows; only one gets through. Violet: *join* tiles.

**The table.** It has N rows, one for each combination of five states. At the top right corner of the table the strobe forks, and the second copy runs down the right edge and sends a pulse into every row. A row has five *and* tiles, one in the column of each state it stands for. Its pulse gets through if all five columns carry a pulse, that is, if the row stands for exactly the states that are present. There is one such row.
The pulses that meet at an *and* tile do arrive together. Both come from the strobe at the top right corner, one along the top and then down, the other down and then along the row. From the corner they only run left and down, and all such ways to the same tile are equally long.

**From the place back to a moment.** The pulse that got through runs on to the column of the new state, left of the table, turns down, and reaches row H, where it turns east and becomes the new state pulse. These columns are two tiles apart as well. In the column for state z + 1 the pulse is 2 tiles further east and gets there 2 steps earlier. Together this puts it 4 tiles ahead of the pulse for state z, as in the first step. Which row got through does not matter, again because the pulse only ran left and down.
The delays are chosen so that after G steps the pulse for the new state z stands in column 12 + 12n + 4z. By then the strobe is back at its starting point, and all other pulses have been absorbed. So the square is ready for the next round.

![Part of the square for n = 2](figures/fig-macrocell.png)

**Figure 10.** The real square for n = 2, in part: 260 of its 348 columns and 98 of its 348 rows. Only streets that carry a pulse are drawn, for the case that all cells are in the same state. Green: the strobe; blue: the state pulse in row H. Red and small green squares: *and* tiles; purple squares: *join* tiles.

<!-- demo: macrocell n=2 -->

**The check.** All places and times are linear expressions in n, N and the states. The Lean proof states, for every street, where a pulse is at which time, for all n together, and shows that these statements agree with every tile, at every step, inside the squares and across their edges. These checks are linear arithmetic, which Lean can do automatically. ∎

### 6.3 Any neighbourhood

**Lemma 5.** Let k ≥ 1, and let f be an automaton with state set S whose neighbourhood lies within distance k + 1, where distance is measured in steps between cells that share an edge. Then some automaton whose neighbourhood lies within distance k simulates f, cell for cell, with two steps for one.

*Proof.* A cell of the new automaton has one of two sorts of state: either a single state from S, or a list of five states from S. In the first step, every cell holds a single state. It reads the states of its four neighbours and stores the list of all five, its own and theirs. In the second step it works out its new state under f from the lists it can see, and holds a single state again. Every cell at distance k + 1 is a neighbour of a cell at distance k, so its state is stored there, and cells at distance at most k have stored their own. If a cell sees a mixture of the two sorts of state, the rule may do anything; this never happens in the simulation. ∎

*Proof of Theorem C.* Let f be any automaton of the plane. If it has no states, there is nothing to simulate. Its neighbourhood is finite, so it lies within some distance. Apply Lemma 5 until the distance is 1, which is the von Neumann neighbourhood, and then Lemmas 4 and 3. ∎

## 7. Seven rules simulate U

**Lemma 6.** Each rule in the table simulates U. A tile becomes a square of W x W cells, and a step becomes G steps. So a cell of U, in the sense of Definition 1, becomes a square of side 2W.

| rules | signal | W | G |
|---|---|---|---|
| 3824, 3832, 3760, 3768 | Banks' | 69 | 87 |
| 3792, 3800 | two-phase | 64 | 80 |
| 3736 | two-phase | 89 | 130 |

![The four tiles for Banks' signal](figures/fig-tiles.png)

**Figure 11.** The four kinds of tile for rules 3824, 3832, 3760 and 3768, with both bits 0. Blue: input a. Red: input b. The exits are not opposite the entrances, because the next tile is turned by a quarter turn.

![The gates for the two-phase signal](figures/fig-gates.png)

**Figure 12.** The gate for rules 3792, 3800 and 3736. The first two differ in a few cells only. The other three kinds are in the data files.

<!-- demo: tiles rule=3824 (send a, b or both) -->

**The pictures.** For each rule there are sixteen still patterns, one for each kind of tile in each of the four orientations. Thick lines are wires, three cells wide; the small patterns between them turn, split or stop the signals. An absorbed input runs into a dead end, and an output that is always 0 starts from one.
A tile that shows the bit 1 has a signal in the wire just before the exit, where two or three cells are changed. The first four rules share one set of patterns. The rules 3792 and 3800 have two sets that differ in a few cells.

![The gate for Banks' signal at work](figures/fig-gate-run.png)

**Figure 13.** The gate for Banks' signal at work, cut out of the gate tile of Figure 11, in three runs. Orange: every cell that differs from the pattern at rest.

**How the gate works.** Figure 13 shows it for Banks' signal. The wire of a comes from the left and the wire of b from above, and they meet at a corner with a gap below it. A signal on a alone jumps the gap and goes on to the right; what it leaves behind at the corner is gone by step 42. A signal on b alone runs into the corner and vanishes. If both come, they meet at the corner in the same step and both vanish. So a signal leaves to the right exactly if a is there and b is not. After that a splitter makes the two copies that U asks for.

**What the extra entries are for.** The first four rules differ only in B2o and S0, and the same patterns work in all of them. So these patterns need neither entry. The other three rules lack B4, and the patterns for each of them use at least one of the two. In the patterns for 3792 and 3800, isolated live cells help to hold the turns, splitters and gates still, and they survive only because S0 is on. The patterns for 3736 have no isolated live cells at rest; there B2o is used instead, in a few births while a signal passes. They are also larger and slower. The core rule 3728 has none of the entries B4, B2o and S0, and none of these four sets of patterns works in it.

*Proof.* Consider a square of W x W cells during G steps. What happens in it depends only on its kind, its orientation, the two bits it shows at the start, and the two bits it reads. These are 4 x 4 x 4 x 4 = 256 cases. For each rule and each case Lean runs the square alone, with a frame one cell wide that shows what the neighbours are expected to show, and checks:

- *at the seams*: at every step, the two lines of cells on either side of each edge of the square are exactly as expected. What is expected at an edge depends only on its orientation and on the one bit that passes through it;
- *at the end*: the square shows the same tile again, with the two new bits that U prescribes.

Two neighbouring squares therefore expect the same thing at their common edge, and each delivers what the other expects. So all squares together obey the rule everywhere, and form the true evolution of the plane. After G steps this shows the next configuration of U. For each orientation, the 4 kinds with their 4 possible pairs of bits have sixteen different pictures, so the encoding is injective. ∎

**Proof of Theorem A.** By Lemma 6 each of the seven rules simulates U, and by Theorem C, U simulates every automaton. Simulations compose. For the exchanged rules, exchange live and dead throughout. ∎

**Sizes.** The proof gives explicit numbers. For an automaton with n states and the von Neumann neighbourhood, one cell becomes a square of side 9W(124 + 48n + 4n⁵), and one step takes 17G(200 + 96n + 8n⁵) steps, with W and G from the table. For two states and rule 3824, one cell becomes a square of side 69 x 9 x 348 = 216,108, and one step takes 87 x 17 x 648 = 958,392 steps. (In cells instead of tiles, the three simulations have the factors L/2 for U⁺, whose cells are two tiles wide, 9 for U, and 2W for the rule. The product is again 9WL.) We made no attempt to keep them small; U was designed for a short proof.

## 8. The eight rules whose wires cannot bend

**Proof of Theorem B.** Lemmas 1 and 2 give the two groups of eight. In each group the free entries are B2a, B2o and S0. Those with B2a off are the eight rules of Section 3.1. It remains to treat the eight with B2a on: 3764, 3772, 3828, 3836, 3732, 3740, 3796 and 3804.

In these rules, a dead cell with two live neighbours at right angles is born if it has exactly two or three live neighbours (B2a, B3). With four, it may stay dead; this happens in the last four rules, where B4 is off. A live cell with exactly two live neighbours at right angles dies (S2a off).

Take a still pattern. Call a dead cell with four live neighbours a *hole*, and let X be the set of all live cells and holes.

*Corners fill in.* A cell x outside X never has two neighbours in X at right angles. Indeed x is dead, so no neighbour of x is a hole, and both neighbours are live. Then x has two, three or four live neighbours, including two at right angles. With two or three it would be born; with four it would be a hole. Both are impossible.
So if two diagonally touching cells are in X, both cells beside them are in X. Call cells *connected* if they are linked by steps across edges. In a row, call an unbroken stretch of cells of X that cannot be made longer an *interval*; it may be infinite. Take an interval in one row and an interval in the next row that share a column. Then they have the same ends: otherwise a cell just beyond the end of one would have a neighbour in that interval and one in the other, at right angles, and would be in X. So every connected piece of X is a full rectangle, possibly infinite.

*Corners wear away.* Suppose a rectangle at least two cells wide in both directions has a corner. A cell on the border of the rectangle has a neighbour outside X, so it is not a hole, and it is live. So the corner cell and its two neighbours in X are live, and the corner has exactly two live neighbours, at right angles. It dies, which is a contradiction.
So the rectangle has no corner: it is an endless straight band, a half-plane, or the whole plane.

A three-wide wire contains 2 x 2 squares, so its piece of X is one of these. It cannot bend, branch or end. ∎

*Separate wires do not influence one another either.* A cell outside X has at most two neighbours in X, and if two, then opposite ones; both are live, so this occurs only if B2o is off. Now remove some live cells, for example to start signals. A cell outside X still has no live neighbour, one, or two opposite ones, so it is not born, now or later. All activity stays inside the separate pieces of X.

*What this does not say.* The set X fills the holes, and a hole can matter to a signal. In the rules 3732, 3740, 3796 and 3804, where B4 is off, take an endless wire and remove one cell from its middle row. The result is still. Send a signal towards the hole so that it is in its plain shape three cells before it. Two steps later the signal is gone and the wire is as before. The wire is still straight and endless, but the signal has ended.

All results of this section are proved in Lean, and so are Lemmas 1 and 2.

## 9. Rule 110 in twenty-five further rules

**What "runs Rule 110" means.** For each of the rules there is a pattern, the *block*, and an *end cap* in two forms, one for each state of a cell of Rule 110. Lay out blocks in a row, side by side, one for each cell of Rule 110, and stack such rows upwards without end. Below the lowest block of each column put the end cap for the starting state of the cell that this column stands for. Below that, the plane is uniform. Number the rows of blocks 0, 1, 2, ... from below. Rule 110 runs here with left and right exchanged. In 15 of the rules it also drifts sideways by one block per generation, and in 22 a *dead* cell stands for 1. The following formula takes care of all this.

Let a block be W cells wide and H cells high. Let x count columns to the right and y rows downwards, with (0, 0) at the top left corner of the block in column 0 and row 0. Give cell i of Rule 110 the column of blocks number −i. Then there are fixed numbers G, d, s, p and v such that for every starting row, every k ≥ 0 and every i:

> cell i of Rule 110 after k generations = v XOR the cell of the plane at **x = W(sk − i) + p, y = H − 1 − Hk**, after **Gk + d** steps.

The numbers are in the table below. For the exchanged rules, exchange live and dead at the start and replace v by 1 − v.

*Example.* For rule 3744, W = 180, H = 792, G = 1302, d = 199, s = −1, p = 8 and v = 1. To read cell 0 at the start, look at the cell (8, 791) after 199 steps; to read it after one generation, look at (−172, −1) after 1,501 steps. In both cases a dead cell means 1.

So the calculation climbs through the plane, and every generation has its own row of blocks. The configuration needed is regular: one block repeated in both directions, and a starting row. Rule 110 itself computes from a starting row that is periodic far out on both sides [17].

**Proof of the corollary.** Cook gives a procedure that turns a Turing machine and its tape into a starting row for Rule 110. The row is periodic far out on both sides, and the word 01101001101000 appears in some later generation exactly if the machine halts [21, Section 1]. With the layout above, this row becomes a starting configuration put together from finitely many periodic pieces, and a program can work it out. By Theorem D and the formula, each cell of each generation can be read from one cell of the plane at a known time. So one can search the generations for Cook's word, looking at finitely many cells at a time, and will find it exactly if the machine halts. ∎

**Wires.** The wires here are still bands one to three cells wide, some with a repeating texture. A signal is any disturbance that travels along such a wire at constant speed. In the end cap the wires end, and the starting signals come from there.

**The circuit.** The circuit computes the mirror image of Rule 110. Its only operations are *split*, *veto* (a AND NOT b, where b must come first, so that it can change the part before a arrives) and *merge* (a OR b, where a and b are never both 1). Number the columns of blocks j = ..., −1, 0, 1, ... from left to right, and let c(j) be the value that enters the block in column j from below. (In the formula above, i was the number of a cell of Rule 110; at the start, cell i is in column j = −i.) The block in column j computes

```
P(j)   = c(j) and not c(j+1)
Q(j+1) = P(j) merge c(j+1)          = c(j) or c(j+1)
R(j)   = c(j) and not P(j)          = c(j) and c(j+1)
X(j+1) = Q(j+1) and not R(j)        = exactly one of c(j), c(j+1)
T(j+1) = Q(j+1) and not X(j+1)      = c(j) and c(j+1)
Y(j+1) = T(j+1) and not R(j+1)      = c(j) and c(j+1) and not c(j+2)
new(j+1) = Y(j+1) merge X(j+1)
```

It gets c(j+1) and R(j+1) from the block on its right, and gives c(j) and R(j) to the block on its left. This takes 7 splits, 5 vetoes and 2 merges in each block. Figure 14 shows how the block can be drawn in the plane without crossings: every wire carries the name of its value.

All twenty-five rules use this circuit. They differ in where the new value leaves. In fifteen rules, 3744 among them, it leaves at the top of the block that has computed it. So the value of cell j+1 is now in column j, and the whole row has moved by one column; this is the drift, s = −1. In the other ten rules a last piece of wire leads new(j+1) back across the edge into column j+1, and there is no drift, s = 0.

*It is right.* The value new(j+1) is 1 if exactly one of c(j), c(j+1) is 1, or if both are 1 and c(j+2) is 0. That is: c(j) or c(j+1) is 1, and not all three are 1, which is Rule 110 with left and right exchanged. At both merges the two inputs exclude each other: P(j) needs c(j+1) = 0; and Y(j+1) needs c(j) = c(j+1) = 1, while X(j+1) needs them different. ∎

![The circuit of one block with all wires named, above the same block in rule 3744](figures/fig-rule110.png)

**Figure 14.** Above: the circuit of one block, with P, Q, R, X, T and Y as defined above. Below: the same block in rule 3744, at the same scale. Both are turned by a quarter turn: here the calculation runs from left to right, in the text upwards. The wires that end at the top and bottom edges lead to the neighbouring blocks. The zigzags are detours, which delay a signal so that it arrives at the right time.

<!-- demo: rule110 (play one block; play a ring) -->

**The rules.** Sizes are width by height of a block, W x H; G is the number of steps per generation; s, p and v are the numbers of the formula above. The remaining number d is 199, except for rule 3272, where it is 14.

| rule | name | exchange | block | G | s | p | v |
|---|---|---|---|---|---|---|---|
| 452 | B2a/S012a | 3787 | 190 x 874 | 1474 | −1 | 9 | 0 |
| 1476 | B2a/S012a3 | 3785 | 200 x 1180 | 1902 | −1 | 11 | 0 |
| 1736 | B2o/S012o3 | 3525 | 200 x 980 | 1580 | −1 | 9 | 1 |
| 1808 | B3/S2a2o3 | 3953 | 170 x 748 | 1250 | −1 | 8 | 1 |
| 1816 | B2o3/S2a2o3 | 3441 | 170 x 748 | 1262 | −1 | 8 | 1 |
| 1872 | B3/S02a2o3 | 3921 | 170 x 748 | 1258 | −1 | 8 | 1 |
| 1880 | B2o3/S02a2o3 | 3409 | 170 x 714 | 1224 | −1 | 8 | 1 |
| 1988 | B2a/S012a2o3 | 3777 | 170 x 918 | 1504 | −1 | 9 | 0 |
| 3200 | B/S134 | 4076 | 180 x 990 | 1668 | 0 | 9 | 1 |
| 3208 | B2o/S134 | 3564 | 200 x 1240 | 2010 | −1 | 15 | 1 |
| 3216 | B3/S134 | 3948 | 180 x 900 | 1462 | −1 | 9 | 1 |
| 3232 | B4/S134 | 4012 | 180 x 918 | 1512 | 0 | 9 | 1 |
| 3240 | B2o4/S134 | 3500 | 200 x 1280 | 2030 | 0 | 10 | 1 |
| 3248 | B34/S134 | 3884 | 220 x 1078 | 1712 | −1 | 11 | 1 |
| 3264 | B/S0134 | 4044 | 180 x 882 | 1446 | −1 | 8 | 1 |
| 3272 | B2o/S0134 | 3532 | 200 x 1120 | 1823 | 0 | 10 | 1 |
| 3280 | B3/S0134 | 3916 | 200 x 1200 | 1902 | 0 | 10 | 1 |
| 3296 | B4/S0134 | 3980 | 180 x 846 | 1408 | 0 | 8 | 1 |
| 3304 | B2o4/S0134 | 3468 | 200 x 1120 | 1825 | 0 | 10 | 1 |
| 3712 | B/S12o34 | 4068 | 180 x 828 | 1392 | 0 | 8 | 1 |
| 3720 | B2o/S12o34 | 3556 | 180 x 864 | 1450 | −1 | 8 | 1 |
| 3744 | B4/S12o34 | 4004 | 180 x 792 | 1302 | −1 | 8 | 1 |
| 3776 | B/S012o34 | 4036 | 180 x 864 | 1434 | 0 | 8 | 1 |
| 3784 | B2o/S012o34 | 3524 | 200 x 1180 | 1952 | 0 | 9 | 1 |
| 3808 | B4/S012o34 | 3972 | 180 x 792 | 1322 | −1 | 8 | 1 |

**Why each wire is used once.** In these circuits a signal changes the wire, or some part that it passes, for good. A second signal would meet a different circuit. So each block serves for one generation only, and the calculation has to climb. Theorem D therefore neither shows nor excludes intrinsic universality.

For four rules we can say more. **Proposition 2.** *The rules 3200, 3264, 3712 and 3776 are not intrinsically universal.* *Proof.* They have no births, so each cell changes at most once. Suppose such a rule F simulated, as in Definition 1, the automaton whose cells switch between two states s and t at every step. The block of a cell would then be the pattern of s,
of t, and of s again, at times 0, G and 2G. The two patterns differ in some cell, which would change twice. (This proof is also checked in Lean.) ∎

**The proof.** Theorem D is proved in Lean for all twenty-five rules and their exchanges, from every starting row and for every number of generations. The argument has a general part and a finite part.

1. *General part.* As in the proof of Lemma 6, blocks that obey the rule inside and agree with their neighbours along the seams together form the true evolution of the plane.
2. *Few cases.* In these layouts the seams depend on very little: on the signals that enter three or four neighbouring blocks. After the first row a signal can enter in at most two forms, which differ in timing or in the trace they leave in the wire. So each rule has only finitely many cases: between 8 and 97 for the blocks, and 8 or 16 more for the end caps. Rule 3272 has the most: the signals in four places matter, with 2 forms in the first row and 3 later, which gives 2⁴ + 3⁴ = 97 cases, and 2⁴ = 16 for the caps.
3. *Finite part.* For each case Lean runs the block, about 1,200 to 2,000 steps, and checks four things: that all seams are as announced at every step; that a block stays at rest until its signals arrive; that afterwards it settles for good, or alternates between two pictures; and that the signals it sends up are the next row of Rule 110.

A block that rests until its generation comes, then works, then settles, can be stacked without end. So the finite check covers all generations.

The alternation does occur. In rule 3272, if the starting row is all ones, one cell in each of the lowest blocks keeps blinking after everything around it has settled.

## 10. What has been verified, and how

Theorems A to D are proved in Lean 4. No claim in them rests on any other program. The proofs use only Lean's three standard axioms, and all computations are done by Lean's trusted core.

| claim | Lean file | command, in the directory `lean/` |
|---|---|---|
| **Theorem A**, for the seven rules and their exchanges | `TheoremA.lean` | `lake build TheoremA` (1 to 2 minutes; needs about 12 GB of memory, so allow 16) |
| simulations as in Definition 1 compose; a rule and its exchange simulate the same automata | `Universal/Basic.lean`, `Universal/Rules.lean` | part of Theorem A |
| the automata U and U⁺ | `Universal/Street.lean`, `Universal/Macro.lean` | |
| Lemma 3 (crossings) and **Theorem C** | `Universal/Crossing.lean` | |
| Lemma 4 (a cell made of tiles) | `Universal/Macro.lean`, `Universal/Plane.lean` | |
| Lemma 5 (any neighbourhood) | `Universal/Radius.lean` | |
| Lemma 6 (tiles) | `Universal/Tiles.lean` and `Universal/Tiles/` | |
| **Theorem B**, parts 1 and 2 (Lemmas 1 and 2) | `Universal/Signals.lean`: `banks_signal_rules`, `two_phase_rules` | `lake build` |
| **Theorem B**, part 3 | `Universal/Signals.lean`: `theorem_B` | `lake build` |
| **Theorem B**, part 4 | `Universal/Bend.lean`: `pieces_independent`, `eight_rules` | `lake build` |
| Proposition 2 | `Universal/Freezing.lean` | `lake build` |
| the signal that ends at a missing cell (Section 8) | `Universal/Absorber.lean` | `lake build` |
| **Theorem D**, for all 25 rules and their exchanges | `TheoremD.lean` | `lake build TheoremD` (about 12 minutes, 6 GB) |
| what "runs Rule 110" means, with the formula of Section 9 | `Universal/Rule110.lean` | part of Theorem D |
| the general part of its proof | `Universal/Climb.lean` | part of Theorem D |
| the finite part, one file for each rule | `Universal/D/` | part of Theorem D |

**What has to be trusted.** Lean itself, and that the Lean statements say what this paper says. For Theorem A this is little to read: the definitions of an automaton, of a simulation and of intrinsic universality in `Basic.lean`, the definition of the 4,096 rules in `Rules.lean`, and the statement in `TheoremA.lean`, together less than a hundred lines. For Theorem D, read the definition `RunsRule110` in `Rule110.lean` instead of the first of these.
As a test of the checks themselves, we gave Lean the tiles with a wrong rule, and with two kinds exchanged. It rejected them.

**What is not checked by machine.** The results quoted from the literature, above all Cook's theorem; the short arguments given in full in the text (Proposition 1, the corollary to Theorem D, the count of 2,080, and the remark on infinite patterns in Section 2.5); the explanations in Section 7 of how the gate works and what the extra entries are for, which describe what we saw when we ran the patterns; and the numbers in Section 12. The sizes in Sections 6, 7 and 9 are the ones the proofs use, but the theorems themselves only say that such numbers exist.

**Data.** Next to the paper, the directory `data/` holds the patterns as text. The tiles are in `data/tiles/`, one file for each row of the table in Section 7. The blocks for Theorem D are in `data/rule110.json`: one repeating block and end cap per rule, with the start signal and the number of steps per generation. The turns, flip, rhythm changer and splitter of rule 3728 mentioned in Section 12 are in `data/parts3728.json`, and the two blocks of question 6 there are in `data/not-proved/`. The proofs do not read these files: the Lean files contain the patterns themselves.

**How this paper was made.** The proofs, the Lean files and the text were written with the help of an AI system (Claude). The tiles of Section 7, the squares of Lemma 3 and the parts of Section 9 were found by computer search, mostly with a SAT solver [13, 14]. The search programs are not included, because the proofs do not depend on how a pattern was found.

## 11. Related work and novelty

**Banks.** The signal, the wire, the method of wiring up arbitrary cells and the universality of 3824 are due to Banks [3, 4, 15]. His conference paper gives the rule and argues universality in outline: with wires, logic and a crossover, any n-state cell can be wired up. Ollinger [9, Theorem 4] states the result as intrinsic universality. For 3824 our contribution is a complete proof, checked by machine.

**The unnamed second rule.** Banks' remark "One other has been found" [4, p. 47] is not explained further. A caption in the same thesis says that the propagation of a signal in a wire of width two "was the basic type propagation for another version of two-state automaton" [4, p. 61]. This does not tell us which rule he meant; one of our six new rules may be his.
We found no published claim of universality for the six. Not every source could be consulted, so we claim novelty only to the best of our knowledge.

**Small universal automata.** For surveys of universality in cellular automata see Ollinger [9, 16]. Durand and Róka [12] discuss the notions of universality and describe how Conway's Game of Life simulates other automata. In one dimension, Rule 110 is computationally universal [17]; whether it is intrinsically universal was posed as an open problem in [9].

**The same family.** Goles, Maldonado, Montealegre and Ollinger [18] study two-state *freezing* totalistic rules on this neighbourhood, where live cells never die, and classify two of them as Turing universal: they build wires, gates and a crossing in them, and prove that predicting whether a cell ever changes is P-complete for these two (Theorem 4.12 there). In a freezing rule each cell changes at most once, so wires can be used only once, and such a rule cannot be intrinsically universal in the sense of Definition 1 (compare Proposition 2).
The two rules are, up to exchange, 3200 and 3264 of Theorem D, so for these two the claim of computational universality is theirs. What we add is a single infinite layout that runs Rule 110 from every starting row, for ever, with a proof checked by Lean. For the other twenty-three we found no earlier claim, with the same reservation as above.
Becker, Maldonado, Ollinger and Theyssier [26] ask a different question: can a freezing automaton simulate all other *freezing* automata? In two dimensions this is possible in general, but not with the von Neumann neighbourhood if each cell may change only once.
Gajardo and Goles [19] show that sandpiles with the von Neumann neighbourhood cannot carry one signal across another. In our rules a physical crossing is not needed, because crossings are computed.

**Earlier Rule 110 machines.** Peter Naszvadi has built Rule 110 in three of the 4,096 rules and posted the patterns on the forum ConwayLife.com. The first, on 1 November 2017, was a block for one cell of Rule 110 in Banks' rule, with 256 steps per generation [22]. On 11 April 2021 a construction in B03/S0V followed, our rule 81 [23], and on 27 December 2025 a block in B34/S0134V, our rule 3312 [24]. Neither of these two rules is among our 32.
The block for 3312 is 512 cells wide and takes 8,192 steps per generation, uses mostly patterns credited to the forum member Layz Boi, and is shown on a ring of eight cells; the next post there gives a simpler version of a single block. The list at the start of the thread describes this last result as covering "B34/S0134V and compatible rules in higher dimensions", so it makes no claim about other rules of the plane. We have not checked that any of these constructions computes Rule 110 correctly.

**Proofs checked by machine.** Myreen and Carneiro [25] were, to their knowledge, the first to verify a construction in a cellular automaton with a proof assistant. Their theorem, proved in HOL4, says that a certain circuit in Conway's Game of Life, with 3,150 x 3,150 cells for each simulated cell, runs Life itself for ever, from every starting configuration. To our knowledge, ours is the first machine-checked proof that a cellular automaton is intrinsically universal.

**Searching for universal rules.** Evolutionary search has produced universal rules on the larger, eight-cell neighbourhood, where moving patterns take the place of wires [20].

## 12. Open questions

1. **Is the core rule 3728 = B3/S12o34 intrinsically universal?** It carries the two-phase signal and has turns, *flips*, which move a signal to the other side of its wire, and a *rhythm changer*, which exchanges its two phases. It also has a splitter, and two signals that meet head-on in its wires can cancel. It has neither S0, which holds the parts of 3792 and 3800 still, nor B2o, which the parts of 3736 need when a signal passes (Section 7). What is missing is a gate that can be used again and again; one that works once is known (question 4). One route to a gate is a junction that passes one signal on and sends a second one back up the first one's wire, where the two would cancel. A search with the SAT solver CaDiCaL [13], used through PySAT [14], has found no such junction so far. It covered only small junctions and a few delays, and 5 of its 256 cases did not finish (see `data/README.md`).
2. **Are the eight rules of Section 8 universal by other means?** Their wires cannot bend, but parts need not be still.
3. **Which other rules of the 4,096 are intrinsically universal?** Theorem B concerns two signals only. Among the rules of Theorem D, the question is open for twenty-one.
4. **How many are computationally universal?** At least 32 of the 2,080 essentially different rules. The constructions reported for 3312 and 81 (Section 11) would add two more. For seventeen rules, 3312 and 3728 among them, we have a working set of single-use parts in our own tests but no complete circuit; they are listed in `data/README.md`. We make no claim about how many rules are *not* universal.
5. **Which rule was Banks' second?**
6. **How small can a block be?** The blocks of Section 7 are enormous. For one particular automaton far smaller ones exist. The first block for Rule 110 in rule 3824 that we know of is Naszvadi's, from 2017 [22]. In rules 3824 and 3832 we have built and run a block for Rule 110, 471 cells long, with seven gates and three clocks from Banks' own parts, whose wires are used again in every generation (960 steps).
   In rules 3824, 3832, 3760 and 3768 we have built and run a block for Conway's Game of Life, 384 x 384 cells and 5,472 steps. These two blocks were tested in simulation and are not proved; nothing in this paper depends on them.

## References

1. J. von Neumann, *Theory of Self-Reproducing Automata*, edited by A. W. Burks. University of Illinois Press, 1966.
2. E. F. Codd, *Cellular Automata*. Academic Press, 1968.
3. E. R. Banks, Universality in cellular automata. *11th Annual Symposium on Switching and Automata Theory*, IEEE, 1970, pp. 194-215. doi:10.1109/SWAT.1970.27
4. E. R. Banks, *Information Processing and Transmission in Cellular Automata*. PhD thesis, Massachusetts Institute of Technology (Project MAC), 1971.
5. S. Wolfram, Statistical mechanics of cellular automata. *Reviews of Modern Physics* 55 (1983), 601-644. doi:10.1103/RevModPhys.55.601
6. A. Wuensche and J. M. Gómez Soto, Isotropic cellular automata: the DDLab iso-rule paradigm. arXiv:2008.11279, 2021.
7. Golly, an open-source simulator for cellular automata: help page for the QuickLife algorithm. https://golly.sourceforge.io/Help/Algorithms/QuickLife.html
8. N. H. Packard and S. Wolfram, Two-dimensional cellular automata. *Journal of Statistical Physics* 38 (1985), 901-946. doi:10.1007/BF01010423
9. N. Ollinger, Intrinsically universal cellular automata. In *The Complexity of Simple Programs 2008*, EPTCS 1 (2009), 199-204. doi:10.4204/EPTCS.1.19, arXiv:0906.3213
10. M. Delorme, J. Mazoyer, N. Ollinger and G. Theyssier, Bulking I: an abstract theory of bulking. *Theoretical Computer Science* 412 (2011), 3866-3880.
11. M. Delorme, J. Mazoyer, N. Ollinger and G. Theyssier, Bulking II: classifications of cellular automata. *Theoretical Computer Science* 412 (2011), 3881-3905. doi:10.1016/j.tcs.2011.02.024, arXiv:1001.5471
12. B. Durand and Zs. Róka, The game of life: universality revisited. In M. Delorme and J. Mazoyer (eds.), *Cellular Automata*, Kluwer, 1999, pp. 51-74.
13. A. Biere, T. Faller, K. Fazekas, M. Fleury, N. Froleyks and F. Pollitt, CaDiCaL 2.0. In *Computer Aided Verification (CAV 2024)*, LNCS 14681, pp. 133-152. doi:10.1007/978-3-031-65627-9_7 (We used version 1.9.5.)
14. A. Ignatiev, A. Morgado and J. Marques-Silva, PySAT: a Python toolkit for prototyping with SAT oracles. In *SAT 2018*, LNCS 10929, pp. 428-437. doi:10.1007/978-3-319-94144-8_26
15. E. R. Banks, *Cellular Automata*. MIT Artificial Intelligence Memo 198, 1970. http://hdl.handle.net/1721.1/5853
16. N. Ollinger, Universalities in cellular automata. In *Handbook of Natural Computing*, Springer, 2012. doi:10.1007/978-3-540-92910-9_6
17. M. Cook, Universality in elementary cellular automata. *Complex Systems* 15 (2004), 1-40.
18. E. Goles, D. Maldonado, P. Montealegre and N. Ollinger, On the complexity of the stability problem of binary freezing totalistic cellular automata. *Information and Computation* 274 (2020), 104535. doi:10.1016/j.ic.2020.104535, arXiv:1912.02953
19. A. Gajardo and E. Goles, Crossing information in two-dimensional sandpiles. *Theoretical Computer Science* 369 (2006), 463-469.
20. E. Sapin, O. Bailleux, J.-J. Chabrier and P. Collet, A new universal cellular automaton discovered by evolutionary algorithms. In *GECCO 2004*, LNCS 3102, Springer, 2004, pp. 175-187.
21. M. Cook, A concrete view of Rule 110 computation. *Electronic Proceedings in Theoretical Computer Science* 1, 2009, pp. 31-55. https://arxiv.org/abs/0906.3248
22. P. Naszvadi, post on a Rule 110 unit cell in Banks' rule, in the forum thread "List of the Turing-complete totalistic life-like CA", ConwayLife.com, 1 November 2017. https://conwaylife.com/forums/viewtopic.php?&p=52584#p52584
23. P. Naszvadi, post on B03/S0V, in the same thread as [22], 11 April 2021. https://conwaylife.com/forums/viewtopic.php?p=128058#p128058
24. P. Naszvadi, post on a Rule 110 unit cell in B34/S0134V, in the same thread as [22], 27 December 2025. https://conwaylife.com/forums/viewtopic.php?t=2597&start=125#p223249
25. M. O. Myreen and M. Carneiro, GOL in GOL in HOL: Verified circuits in Conway's Game of Life. *16th International Conference on Interactive Theorem Proving (ITP 2025)*. https://arxiv.org/abs/2504.00263
26. F. Becker, D. Maldonado, N. Ollinger and G. Theyssier, Universality in freezing cellular automata. 2018. https://arxiv.org/abs/1805.00059
