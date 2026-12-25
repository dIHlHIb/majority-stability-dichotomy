# Formal scope

Theorem 1, the complexity classification, is **not** proved in Lean. The table lists the finite combinatorial and arithmetic steps that are.

| Claim | Coverage | Declaration |
| --- | --- | --- |
| §1 strict quota versus ceiling, odd marriage and off-multiple roommates | PROVED for the arithmetic, given the score bounds | `Quota.strict`, `Quota.oddMarriage`, `Quota.offThirds` |
| §4 house incidence identity b = v+e−α | PROVED as an equivalence for every score bound | `Packing.packing`, `Packing.challenge`, `Packing.protectedSafe` |
| §4 consistent occurrence packing versus maximum satisfied clauses | PROVED in both directions given the conflict graph | `Packing.fits`, `Packing.rows`, `Packing.readAssignment`, `Packing.selectLiteral`, `Packing.reduction` |
| §4 two-sided and house padding | PROVED in part, counts and gaps given additive block values | `Quota.copies`, `Quota.houses` |
| Theorem 1 classification and linear gaps | NOT covered as a theorem, only the components above. Complexity, reduction size, fallback completion, two-sided gadgets and universal matching constructions are missing | §§1–4 declarations above |
| Theorem 2, score bound 2v and comparison v ≤ b | PROVED in part. The rounding inequality and singleton comparison hold for finite rational lotteries with integer weight units | `Lottery.triangle`, `Lottery.support`, `Lottery.rounding`, `Lottery.minimizer`, `Lottery.pure` |
| Theorem 2, sharp gap in houses, marriage and roommates | PROVED in this model | `Lottery.tightHouses`, `Lottery.coverFour`, `Lottery.tightPairs` |
| LP and matching algorithms, polynomial running time, Theorems 3 and 4 | NOT covered | — |
| Theorem 5 | PROVED in part, the endpoint arithmetic given three rank bounds and the deficient-set clique arithmetic | `Quota.scarce`, `Quota.clique` |
| §7 rank formula, Hall and cut algorithms, §8 star construction | NOT covered | — |

### Reading the statements

`Packing` indexes a partial assignment by object. Each object has at most one recipient, and legality requires a positive rank and no repeated recipient. Each gain is counted at the object won. Empty assignments are allowed. The graph has duplicate-free exhaustive lists and two distinct ends per edge. The general lemma even permits parallel edges. `Packing.exampleEdge` gives value two. For three-literal clauses the caller supplies a graph with one vertex per position in the indicated order and exactly the conflicts in §4. `Packing.triangleEncodes` and `Packing.exampleReduction` instantiate one such input.

`Quota` uses strict integer comparisons. `Quota.exampleQuota` separates half from strict majority and tests equality at two thirds. The house padding proof uses an explicit alternative to the two minimal searches in §4. For p/q and initial population n₀ it uses p·n₀ groups of q+1 voters, then rounds the desired score plus an integer gap up to the next multiple of p, including equality. The proof supplies an exact integral quota. It does not build the combined preference lists.

`Lottery` takes ordinal ranks, including ties, on any domain of legal arrangements. Only strict improvements count. Integer weights express rational weights after a common scaling. List repetition encodes any finite rational lottery. With z the cap numerator over that list, rounding gives a pure incumbent with at most twice z divided by list length against every legal challenge. Applying the result to an optimal rational lottery uses its existence externally. `Lottery.exampleRound` instantiates the inputs. The tight examples include every partial assignment. In the two-sided games a fixed point means single. Same-side partners are allowed only in the roommate instance. The finite check in `Lottery.coverFour` is kernel reduction over all four images.

Negative tests add a unit to the packing requirement, reduce the sharp factor two to one and relax the strict ceiling test to equality.

### Checking

Run `sh check.sh` from the package root with Lean 4.19.0. The optional `LEAN_QUEUE` environment variable names a launcher that takes the command and its arguments. Each file is self-contained. The script checks the sources, prints theorem dependencies, allows only `propext`, `Quot.sound` and `Classical.choice`, and requires three altered statements to fail. No use of `native_decide`. No compilation to C is required.

Copyright 2026 dIHlHIb. Lean and shell code under MIT, exposition under CC BY 4.0 as in [LICENSE](LICENSE).
