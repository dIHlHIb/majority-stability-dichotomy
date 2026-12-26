# Fixed fractions in k-stable matchings

**dIHlHIb** · Research draft · 25 December 2026 · [Paper](paper.pdf) · [LaTeX](paper.tex)

Can you assign houses or pair people so that no other arrangement would make at least half of them better off? This paper shows when such an arrangement is guaranteed and when deciding whether one exists is computationally hard. It covers other fractions too. The program checks small examples, including cases where exactly half can gain.

## Prior work

[Thakur](https://extranet.sioe.org/uploads/sioe2021/thakur.pdf) studied strict majorities. [Aziz, Csáji and Cseh, ACM TEAC 2025](https://cgi.cse.unsw.edu.au/~haziz/kstable.pdf) (ACC) studied arbitrary quotas, gave polynomial verification and constant-quota algorithms, and proved hardness for the strict interiors in the table below. They guaranteed a majority-stable marriage and a five-sixths bound for roommates.

ACC Table 3 includes equality in both two-sided hardness ranges. Theorem 6.4(2,3) states strict ranges. Section 7 conjectures tractability beginning at two thirds in roommates. In marriage the majority guarantee allows exactly half to gain when the population is even. The paper gives separate endpoint proofs and discusses ACC Theorems 6.3 and 6.8. For scarce two-tier houses, Theorem 5.9(2) and Corollary 5.12 both include equality in different ranges. Section 7 of this draft gives a polynomial test for that case.

### Relation to the two earlier drafts by dIHlHIb

* **roommates-two-thirds-stability** proved the sharp upper bound and gave a cubic construction. Sections 1 and 8 recall that result, including the exception at two voters. The triangle lower bound on multiples of three already appears in ACC's construction.
* **roommates-exact-two-thirds-hardness** proved NP-completeness at equality with a one-voter gap and first choices forming directed triangles. Section 3 retains the local counting lemma and amplifies the gap to a linear number of votes. The new proof adds reserves and specifies more of the preference lists. The earlier proof remains useful for its smaller construction and greater freedom in ordering outsiders.

## How to read the result

Let **b** be the smallest possible maximum number of voters gaining strictly in a single alternative matching. Losses are ignored. Either matching may leave people single. Every mutually acceptable partner ranks above being single. In houses only people vote. In the other two models everyone votes.

For a fixed rational fraction **c = p/q**, existence means **qb < pn**, equivalently fewer than **ceil(pn/q)** gains. A strict majority requires floor(n/2) + 1. For instance, two voters on each side of a marriage who agree within each side on the opposite ranking give b = 2. This passes the majority test and fails the half test.

| Model | NP-complete | Always yes |
|---|---|---|
| Houses | 0 < c < 1 | c = 1 |
| Marriage | 0 < c ≤ 1/2 | 1/2 < c ≤ 1 |
| Roommates | 0 < c ≤ 2/3 | 2/3 < c ≤ 1 |

For every hard entry some constant δ > 0 makes it NP-hard to distinguish b ≤ (c − δ)n from b ≥ cn. The reductions have integral cn and strict complete lists, with balanced marriage sides. Allowing arbitrary ties and omissions gives the same classification. Off multiples of three the roommates equality test always passes, as does the marriage half test for odd n.

* A polynomial algorithm returns a matching scoring at most **2v ≤ 2b**, where v is the best randomized incumbent value against a fixed challenger. The relaxation has gap two in all three models. The linear gaps exclude a polynomial approximation scheme and uniform additive error o(n) unless P = NP.
* Strict house lists admit a search in 25^(k−1) times polynomial time, hence polynomial time for k = O(log n). Under ETH every prescribed positive integer k = f(n), computable in polynomial time in n, with f(n) = o(n) and f(n)/log n tending to infinity rules out polynomial time in all three models.
* With complete lists of at most two tiers and fewer houses than voters, every fixed positive fraction below two thirds is hard. Equality is polynomial. The proof allows the identities of unmatched voters to change. The key is how many people with second-tier assignments could get a top choice at the same time.

## Reproduce the finite checks

From this folder, with Python 3.10 or newer, standard library only, run

```sh
python3 -B check.py
```

Keep assertions enabled. The run takes about 12 seconds on a recent laptop. Look for `All checks passed` on the last line. No downloads, solver or input files are needed. The small data are defined in the script.

| Check | Expected result |
|---|---|
| Uniform two-point incumbent and challenger certificates, including partial assignments | Pure and mixed values (1, 1/2), (2, 1), (2, 1) |
| Rational thresholds and padding | 529 reduced proper fractions with denominator at most 41 |
| Small roommates, then extremal cycle examples for n = 1 through 9 | 1,339 profiles, then b = 0, 0, 2, 2, 3, 4, 4, 5, 6 |
| Marriage with ¬x alone and with x and ¬x | 5,040 perfect incumbents each, b = 6 and 7 |
| Graph incidence construction | 22 strict or tied examples |
| Strict houses, four voters over three objects, allowing empty lists | 3,876 profiles up to voter order, all four quotas |
| Complete scarce houses | 699 profiles up to voter order, two six-voter examples with b = 3 and 4, and a displacement check |
| Nine group voters with two or three helpers | 3,177 optimistic profiles, minima 5 and 6 |
| Specified triangle incumbents with 36, 36 and 48 voters | Largest challenges 23, 24 and 30 |

The checker enumerates assignments or uses exact subset recurrences. For complete balanced marriage, extending either matching suffices, so permutation enumeration and an assignment recurrence give the optimum. The roommate profile test covers all weak orders on mutual acceptability graphs through three voters and all strict complete lists at four. The group test keeps local pairs and optimistically lets one outside option block the first helper, up to three more block the second, and all others block the extra helper. It counts only demand votes. The larger triangle checks fix the incumbent and optimize the challenge. The reductions and their global lower bounds are proved in the paper.

## Limits and review

Fractions are fixed constants in the reductions. No numerical promise width, optimal algorithmic approximation factor or logarithmic upper bound for the other models is claimed. The ETH lower bound is conditional. The script uses enumeration for small matching and Hall tests. It contains no general LP solver or formal proof checker. A literature search cannot certify priority.

Proofs, programs and text were produced with heavy use of AI systems. An independent AI review re-derived the proofs and wrote separate checks. A second AI review re-derived and tested the exchange in Section 7. No human expert or journal has reviewed this work.

The PDF was built from the supplied source with pdfLaTeX and Latin Modern. Code is under MIT and text under CC BY 4.0. See [LICENSE](LICENSE) and [CITATION.cff](CITATION.cff).

## Lean 4.19.0

Theorem 1, the classification in the table above, is **not** proved in Lean. No NP-hardness statement, no polynomial running time and no row of the table is proved there. The LP, the existence guarantees, and the marriage and roommate reductions as a whole are also outside. Lean neither derives the local hypotheses below from preference lists nor assembles the global matchings.

* **Houses and rounding.** The Lean proofs cover the §4 house incidence reduction in both directions given a conflict graph, the private fallbacks given a strict completion of the lists, exact quota arithmetic, and the §5 factor-two rounding inequality with tight examples in all three models. They use arbitrary finite rational lotteries and integer units for voter weights.
* **Marriage, local steps.** Lean proves that the substitution for negative occurrences preserves the number of false clauses. In a contracted model of the clause paths it proves the exact worst surplus under a shared budget of terminal pairs. It also proves the baseline on one path, the balance equations at a source and the counting bound behind the linear gap.
* **Roommates, local steps.** Lean proves the charging bound under explicit capacity conditions, and the group lemma with five or six gains for threshold profiles, both sharp in that model. It also proves the helper order tests and the selection of disjoint false clauses.

Run `sh check.sh` with the pinned toolchain. Only core and Std are needed. See [STATUS.md](STATUS.md) for the statements and limits.

The Lean files were read and rebuilt in a separate AI review. No human expert has reviewed them.
