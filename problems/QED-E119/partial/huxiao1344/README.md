# A five-colour lattice strategy for Maker–Breaker (7,7,6,8)-in-a-row

Partial progress on [QED-E119](https://github.com/floration/QED/blob/main/problems/QED-E119/Statement.lean) · [huxiao1344](https://github.com/huxiao1344) · [Illustrated PDF](https://github.com/huxiao1344/maker-breaker/blob/6e07d000d932ce15afd60798a217d8fa45b73ea1/7768/7768.pdf)

**Theorem.** Starting on the empty board $\mathbb Z^2$, Maker moves first and the players alternately claim one unclaimed cell. Breaker can simultaneously prevent Maker from completing any of the following runs of consecutive cells.

| Direction | Step | Length |
| --- | --- | ---: |
| Horizontal | $(1,0)$ | 7 |
| Vertical | $(0,1)$ | 7 |
| Rising diagonal | $(1,1)$ | 6 |
| Falling diagonal | $(1,-1)$ | 8 |

This implies the $(7,7,7,8)$ bound, since a rising seven contains a rising six. **The case $(7,7,7,7)$ remains open in this argument.** Compared with four sevens, the rising target is shorter by one cell and the falling target is longer by one.

The key move is to leave one arm of each cross available for a later reply across crosses. Which arm plays this role depends on Maker's first move in that cross.

## 1. Four small sets to protect

Colour a cell by $c(x,y)=x-2y\pmod 5$. Put a cross at each centre $z$ of colour zero. Write $N_z,E_z,S_z,W_z$ for its four neighbours, with north pointing in the positive $y$ direction.

![Colour-zero centres partition the board into crosses with four distinct arm residues.](https://raw.githubusercontent.com/huxiao1344/maker-breaker/6e07d000d932ce15afd60798a217d8fa45b73ea1/7768/figures/01-lattice.svg)

**Figure 1. The five-cell partition.** Numbers give residues modulo 5. The shading groups cells by cross. The outlined cross on the left is enlarged on the right.

The crosses partition the board. Indeed, the colour of a cell determines its offset from its centre uniquely. Subtracting that offset gives a cell of colour zero.

A set is *protected* if Maker can never claim all of it. For every centre $z$, we will protect the following sets, written in order along their lines. Let $u=(3,-1)$, so $z+u$ is also a centre.

| Set | Cells in order | Colour of first cell |
| --- | --- | ---: |
| Horizontal triple | $W_z, z, E_z$ | 4 |
| Vertical triple | $S_z, z, N_z$ | 2 |
| Northwest pair | $W_z, N_z$ | 4 |
| Falling quadruple | $N_z, E_z, W_{z+u}, S_{z+u}$ | 3 |

For example, the last row has offsets $(0,1),(1,0),(2,-1),(3,-2)$ from $z$. Its first two cells lie in one cross and its last two in another.

![A triple on each axis, a rising pair and a falling quadruple inside runs of lengths 7, 7, 6 and 8.](https://raw.githubusercontent.com/huxiao1344/maker-breaker/6e07d000d932ce15afd60798a217d8fa45b73ea1/7768/figures/02-blocks.svg)

**Figure 2. From small sets to long runs.** Filled dots mark the protected set. The four open dots can be distributed between the two ends in any proportion as the run shifts. Only the falling quadruple spans two crosses.

**Why these lengths?** In each direction the colour increment is nonzero modulo 5. Thus any five consecutive cells contain a start of the required colour, and every such start gives the indicated set. A run of length $m+4$ has five possible starts for a consecutive block of length $m$. Applying this to $m=3,3,2,4$ gives exactly $7,7,6,8$.

## 2. Breaker's rule

A cross becomes active when Maker first plays in it. Breaker stones may already be present. They do not activate the cross.

**First move in a cross.** Choose an arm $b$ by the table and let $f$ be the arm opposite $b$. Record both permanently. Breaker claims $b$ if it is free.

| Maker's first cell | $b$ | $f$ | Triple perpendicular to the axis of $b$ |
| --- | --- | --- | --- |
| $W_z$ or $E_z$ | $N_z$ | $S_z$ | Horizontal |
| $N_z$ or $S_z$ | $W_z$ | $E_z$ | Vertical |
| $z$ | $N_z$ or $W_z$ | Opposite $b$ | Either, as determined by $b$ |

The northwest pair and the triple through $b$ now contain a Breaker stone. The perpendicular triple contains Maker's first cell. Pair its two other cells. The five cells are now partitioned into the perpendicular triple and the two opposite arms $b,f$. Only $f$ needs a rule for play across crosses.

**Later moves in that cross.**

- If Maker takes a member of the pair just formed, Breaker takes its mate if free.
- If Maker takes $f$, consider the unique falling quadruple containing that arm. In its **other** cross, Breaker takes either free cell of the quadruple if one exists.

Whenever no reply is required or available, Breaker takes any free cell. The same convention handles a Maker pass. All choices can be made deterministic by fixing an enumeration of the board.

![Maker plays north and then east. Breaker plays west and then south in the neighbouring cross.](https://raw.githubusercontent.com/huxiao1344/maker-breaker/6e07d000d932ce15afd60798a217d8fa45b73ea1/7768/figures/03-reply.svg)

**Figure 3. A reply across crosses.** Numbers indicate rounds. After Maker takes $N_z$, Breaker takes $W_z$, leaving $f=E_z$. When Maker takes $f$, either circled cell in the other cross suffices. Here Breaker chooses $S_{z+u}$. Only Maker can activate that cross.

## 3. Why one reply suffices

The two later rules concern disjoint cells. The local pair prevents Maker from completing the perpendicular triple, since the first Maker move on that pair leaves its mate either free or already owned by Breaker. This proves protection of the two triples and the northwest pair.

It remains to check the falling quadruples. This is where the crosses interact.

Suppose Maker ever fills a falling quadruple. Both crosses have then been activated. At each end, the two cells of the quadruple are perpendicular arms. Neither can be the recorded $b$, since Breaker owns $b$ after the first reply and Maker's first move cannot take it. Thus **each end contains its own $f$**. Indeed, a pair of perpendicular arms contains exactly one of the opposite arms $b,f$.

Consider the earlier of the two Maker moves on these $f$ cells. It is a later move in its cross, since the activation move never takes $f$. At that moment the other $f$ is still free. Maker takes it later by assumption, so Breaker cannot already own it. The rule therefore puts a Breaker stone in the opposite end of the quadruple, a contradiction.

The other cross need not have been active at the time of this reply. Its eventual $f$ is used only in the proof. Breaker needs to see just the two cells at the other end. This also explains why switching between arbitrarily many crosses cannot defeat the rule.

All four sets are protected, proving the theorem. $\square$

## 4. How much freedom is there in choosing the corner?

The proof above uses the northwest pair everywhere. One can also choose between the northwest pair $W_z,N_z$ and the southeast pair $S_z,E_z$ when a cross becomes active. Write $s(z)=0$ for northwest and $s(z)=1$ for southeast. In the first-move rule, choose $b$ from the selected pair perpendicular to Maker's arm, or take either member if Maker plays the centre. The triples and falling quadruples are protected by the same argument.

Let $V=(1,3)$ and $R=(-4,-2)$. For the rising six it suffices to impose

$$
s(z)\le s(z+V),\qquad s(z)\le s(z+R).
$$

Indeed, among the five possible starts in a rising six there is one $W_z$ of colour 4 and one $S_w$ of colour 2. The colour decreases by one per step, so $S_w$ lies two steps ahead of $W_z$ or three steps behind it. Subtracting the arm offsets gives $w-z=(1,3)$ or $(-4,-2)$. Hence $s(z)\le s(w)$. Either $z$ selects northwest or $w$ selects southeast, protecting a pair in the six.

![Two corner pairs on a rising six, a table of four choices and two compatible staircase boundaries.](https://raw.githubusercontent.com/huxiao1344/maker-breaker/6e07d000d932ce15afd60798a217d8fa45b73ea1/7768/figures/04-corners.svg)

**Figure 4. Choosing corners as play unfolds.** **A.** The example has $w=z+V$. Only $(1,0)$ misses both pairs. **B.** In coordinates $z_0+iV+jR$, moving right or up cannot decrease the bit. Filled dots record choices already made. Open dots show one completion. Moving the solid boundary to the dashed alternative changes only unassigned sites.

To make these choices online, order centres by reachability using nonnegative numbers of the two displayed steps. Keep assigned values nondecreasing on comparable centres. At a new centre choose any bit between the largest assigned predecessor value (default 0) and the smallest assigned successor value (default 1). The bounds are consistent by transitivity. If Maker ever filled a rising six, both relevant centres would already be assigned.

## 5. The missing step for seven-in-a-row

A falling seven has only four possible starts for a quadruple. For example, starting at $(1,0)$ and moving by $(1,-1)$ gives the colours $1,4,2,0,3,1,4$.

![A falling eight contains a full quadruple. Removing its last cell leaves three cells of each neighbouring quadruple.](https://raw.githubusercontent.com/huxiao1344/maker-breaker/6e07d000d932ce15afd60798a217d8fa45b73ea1/7768/figures/05-gap.svg)

**Figure 5. The missing residue class.** The shaded window starts at $(1,0)$ in both rows. Each bracket marks a quadruple starting at colour 3. Shortening the eight at the right leaves three cells of each quadruple and one cell between them.

The first four entries of the seven omit 3. The preceding quadruple starts one cell too early and the next ends one cell too late. Changing the selected corners leaves these quadruples in place. Reflecting the whole construction exchanges the two diagonal bounds, but the reflected strategy may demand a different reply to the same move.

Thus the precise gap in this proof is to protect the missing class of falling sevens while retaining the other three seven-in-a-row guarantees with one reply per turn. The example shows a gap in coverage. It does not establish a Maker win.

**Related work.** For background on replacing fixed pairs by small sets with replies that depend on the first move, see Jos Uiterwijk, [*Set Matching: An Enhancement of the Hales-Jewett Pairing Strategy*](https://arxiv.org/abs/1703.10678). The proof here is self-contained.
