# Proof and statement map

All names below are in the `PureGame` namespace. The exact elaborated types and axiom closures are in [verification.txt](verification.txt). Each mathematical claim in this note is backed by a declaration or by direct evaluation of a displayed definition in the stated theorem. The historical comparisons in [PRIORITY.md](PRIORITY.md) report other authors' work.

## Conventions

[Basic.lean](PureGame/Basic.lean) represents a set of subtractions by a predicate on the natural numbers. `Positive` excludes zero. `Bounded` asserts a uniform upper bound, the finiteness condition for a subset of the naturals. `IsSG S g` asserts for **every** heap $n$ that no move $s\in S$ with $s\le n$ reaches value $g(n)$ and every natural value below it occurs at such a target. These are exactly the two mex conditions. `unique` uses the first hypothetical disagreement. [sg_loss](PureGame/Simulation.lean) identifies the zero predicate with the normal-play losing recurrence `IsLoss`.

`Pure f d` requires $d>0$ and $f(n+d)=f(n)$ for all $n\ge0$. `Tail` permits a fixed starting threshold. `Least` requires a tail period and compares it with every positive tail period. No minimality assertion is implicit in the word “pure”. `Realizes` requires both purity and least eventual period of the exhibited SG function. The equality of a zero predicate to a specified profile holds on every heap.

## The first failure of period inheritance

Let $w$ be the first $d$ values of $g$. Consider each move as a cyclic shift modulo $d$.

1. The initial zero pattern extends periodically exactly when no move connects two zero entries.
2. The entire word extends periodically exactly when no move connects two equal entries.

[These equivalences](PureGame/Rigidity.lean) are `Rigidity.pure_outcome_iff` and `Rigidity.pure_iff`. To see sufficiency in the second, extend the word cyclically. The smaller values required at residue $i$ already have witnesses with moves at most $i$ in the first copy. Reuse them at every later copy. The shift test excludes a move to the current value. Uniqueness finishes the proof. The losing-position version needs just the witness for zero at each winning heap.

[The tree proof](PureGame/RigidityTree.lean) branches on whether each of the moves $1,\ldots,d-1$ is available. These choices determine the first $d$ SG values. At each node we verify that every shift safe for the zeros is safe for the whole word, or that the short moves already invalidate outcome purity, or that the prefix is explicitly exceptional. The node includes a check that the bounded mex search reaches an absent value. `computed_mex`, `extract`, `safe_of_move` and `cyclic_separation` justify the search, including the reduction of **all** larger moves to residues. The finite tree through $d=13$ has $1+2+\cdots+4096=8191$ nonempty prefixes. [checked](PureGame/RigidityTree.lean#L304) is reduced in the kernel. This covers unbounded move sets as well.

[rigidity](PureGame/Rigidity.lean#L11) gives inheritance for $d\le12$. [classify13](PureGame/Rigidity.lean#L258) gives the following exact move test for $\mathrm{Pure}(g=0,13)$ and failure of $\mathrm{Pure}(g,13)$ together. In one of the following rows **all** conditions must hold. The short moves column gives the entire intersection with $[1,12]$. The forbidden residues apply to **all** moves.

| Losing residues | Short moves | Forbidden residues mod 13 | Further condition |
|---|---|---|---|
| 0, 1, 7 | 2, 3, 5, 8, a nonempty subset of 10 and 11, and optionally 9 | 0, 1, 6, 7, 12 | Some move has residue 4 or 9 |
| 0, 1, 4 | 2, 5, 6, 8, 11 | 0, 1, 3, 4, 9, 10, 12 | None |

[boundary13_iff](PureGame/Rigidity.lean#L130) and `boundary13` identify the corresponding profiles and first words. The equivalence concerns failure **from zero**, so an SG transient alone suffices.

## Two constructions and the sharp bounds

For the second row take $S_k=\{2,5,6,8,11,13k-6\}$, $k\ge1$. In each cycle of $k$ blocks of length 13, start with the word `0011041322332`. In the first block set column 5 to 2. In the last set column 12 to 4. Apply both edits when $k=1$. Columns start at zero. The [Other.mex proof](PureGame/Other.lean#L78) checks short moves within and across blocks. In a column below 7 the long move looks back $k$ blocks and six columns to the right. Otherwise it looks back $k-1$ blocks and seven columns left. The two flags “first” and “last” suffice for all local checks. The zero set forces periods divisible by 13. Column 5 detects first blocks arbitrarily far along the sequence. See `second_divides`, `second_profile`, `Other.outcome`, `Other.periodic`, `Other.minimal` and [other_realization](PureGame/Other.lean#L164).

For the first row let $1\le a\le b$. Use $\{2,3,5,8,10,13a+4,13b-4\}$. The repeated word is $A^aD^{b-a}B^a$ with

~~~text
A   0011223041324
D   0011223041523
B   0011224031423
~~~

A shift forward by $a$ blocks takes the B positions exactly to the A positions. A shift forward by $b$ reverses this correspondence. These two facts make the long moves safe. They also give the only smaller-value witnesses missing within a block, a 3 at D column 10 and a 3 at B column 6. The marker at column 10 reads 3 precisely on the first $a$ blocks. Thus the least period is $13(a+b)$. See [Paired](PureGame/Paired.lean) declarations `positive`, `finite`, `max_value`, `mex`, `losses`, `periodic`, `marker`, `least` and [block_period](PureGame/Sources.lean). Choose $a=1,b=k-1$ for $k\ge2$. For $k=1$ omit both long moves and repeat A.

| Claim | Checked declarations |
|---|---|
| Both prescribed profiles have least pure and eventual period 13 | [pure_profile, profile_divides, least_profile](PureGame/Transfer.lean), [second_profile, second_divides](PureGame/Other.lean) |
| Finite realizations and the two exact spectra, with or without SG purity required | [first_realization, second_realization, spectra, eventual_spectra](PureGame.lean#L16) |
| The six moves are distinct and exhaust the set | [six_witness](PureGame/Optimal.lean) |
| Two-row illustration at $k=2$ for every heap and the distinction witnessed by the five-move game | [example_twenty, transient](PureGame.lean#L101) |
| Six distinct moves are necessary if 13 fails as an eventual SG period | [six_needed](PureGame/Optimal.lean#L32), [five_formula, five_tail](PureGame/Five.lean#L57) |
| Either heap 8 or heap 18 reaches at least four if 13 fails as a pure SG period | [height_needed](PureGame/Optimal.lean#L60) |
| Simultaneous attainment for every multiplier at least two and the sharp threshold | [sharp, threshold](PureGame.lean#L77) |

For the move bound, the first row requires five short moves and another with residue 4 or 9. In the second row, using just the five displayed moves gives `fiveValue`, which is 13-periodic from heap 6. For the value bound, the first row has $g(8)=4$. In the second row $g(16)=1$ and moves from 18 reach all four values below 4.

## Encoding another game

Write $m=\min T$, where $T$ is a nonempty set of positive moves. Let $P$ be any losing predicate satisfying the source recurrence. [losing_spec](PureGame/Simulation.lean) supplies one unconditionally for positive $T$. Call a block $i$ blue if $i\ge m$ and $P(i-m)$ holds. Read the following three states from $T$-options at block index $i$.

| Options | State | SG word |
|---|---|---|
| No nonblue target, including no move | A | 0011223041324 |
| Some nonblue target and no blue target | B | 0011224031423 |
| Both types | C | 0011225061324 |

B is exactly blue. Indeed, when $i\ge m$ there is at least one legal option and absence of a blue option is equivalent to $P(i-m)$. [blue_hit and recurrence](PureGame/Transfer.lean) prove this translation. For the five short moves and all $13t-4$, [encode](PureGame/Encode.lean#L76) checks both mex conditions by finite column cases and arbitrary legal targets. In columns 0 through 8 a long move reads column $r+4$ of block $i-t$. In the remaining columns its target lies in columns 0 through 3, which are independent of the state.

* [transfer, game_bound, game_zero, read_column, decode](PureGame/Transfer.lean) and [simulation](PureGame/Simulation.lean#L31) give the exact encoding with SG values at most 6. `lift_positive` and `lift_bounded` track validity and finiteness.
* [decode_tail, state_tail, encode_tail, period_transfer, least_transfer](PureGame/Transfer.lean#L122) prove the two directions for eventual periods. A period must preserve the zeros and the B column. Conversely, with bounded moves, sufficiently late options all lie in the periodic region of the source. The converse here assumes boundedness.
* [criterion and blocks](PureGame/Criterion.lean#L96) and [pure_lift, pure_pattern](PureGame/Simulation.lean#L38) allow unlimited moves. The lifted sequence is pure for some period if and only if every $t\in T$ satisfies $t\bmod 2m=m$. In this case the pattern is $A^mB^m$ repeated, of least period $26m$. For necessity, take a first offending move. Up to that step shorter moves interchange the two halves. A late copy of the initial A run forces B on its $m$ predecessors. The offending shift makes a legal B-to-B move. The overlap calculation is in `Criterion.lean`.
* [Quaternary.loss, Quaternary.no_period and aperiodic_source](PureGame/Aperiodic.lean) take the numbers whose least significant nonzero base-four digit is 2. The losing numbers have only digits 0 and 1. The digit recurrence forces any eventual period to be divisible by four and then gives a smaller period by division by four. [unbounded_example](PureGame/Simulation.lean#L78) lifts this source to a game with an unbounded move set, bounded SG values and no eventual SG period. The [interval_source and single_source](PureGame/Sources.lean) lemmas also check elementary source families.

## Verification boundary

[verify.mjs](verify.mjs) builds from the pinned Lean distribution with an empty local build directory. It checks that [Audit.lean](Audit.lean) lists every source line declaring a public theorem in this project's format. The compiler prints the types and the transitive axiom dependencies. The script checks all expected names and rejects any dependency outside `propext`, `Quot.sound`, `Classical.choice`. The only import outside this project is Lean's bundled `Std`. The explicit finite certificates use kernel reduction. `leanchecker --fresh -v PureGame` replays the mathematical import closure using Lean's kernel. This is a second kernel run in the same proof system. Node only orchestrates verification. Neither the literature search nor the mapping from prose to definitions is mechanically verified.
