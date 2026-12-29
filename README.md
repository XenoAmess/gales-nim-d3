# Computing Sprague–Grundy values in Gale’s Nim

[Preprint D3](https://doi.org/10.5281/zenodo.25755955) by Jin Xu. The subtitle is *Compression and sharp stabilization bounds*.

The mathematical specifications cover the game with a variable stopping threshold, equality of complete layers, the paired recurrence, both algorithms, the bit charge bound, finite-depth observations, optimal area allowances and the numerical examples. See [the statement index](targets.tsv) for the 113 individual comparisons. Indices refer to D3. For example, in Theorem 1 the paper's B is called Star in Lean. The older B in the Lean sources is the Tight policy of Section 7. TriK characterizes the greatest index, including when k is zero. The root cost is natural and the depth costs are minimized over integers.

Use Lean 4.36.0 and the locked dependencies. From this directory run `lake exe cache get` and `lake build`. The solution imports the sources in math/ and prints the axiom closure of every target. Challenge.lean is a separate specification with a placeholder for each statement to be checked. It is never imported by the solution. The formalizations extend the author's [archive version 1.1](https://doi.org/10.5281/zenodo.25597949). The game definitions and proof dependencies come from that archive. The new files include GalesNimSharpRank, GalesNimArticle, GalesNimArticleExamples and GalesNimArticleConsequences. GalesNimArticleOverlay selects the relevant part of GalesNimDamModel.

The time bound counts explicitly priced operations and addressing. It assumes the word costs described in Section 4. The Lean results concern these mathematical specifications. Elapsed times, resource observations and statements about the run logs are empirical. The proof does not certify a C++ compiler, hardware or historical measurements. The limiting question in the conclusion remains open.

MIT license. AI assistance included proof development, checking scripts, drafting and revision.

## Comparator alignment and exact sample size

The Zenodo reproduction archive contains the original locally checked Lean project. To make the comparison reproducible across modules, the public project pins the natural-number instances in Challenge and groups definitions that share generated matchers. It uses Nat.casesOn in the jump log and direct arithmetic lemmas for three label side conditions. The first 112 targets and the dependency pins are unchanged.

The last target, GalesNim.Threshold.Dam.live_sample_count, specializes the weighted enumeration in Section 7. A subdiagram of the eight-by-seven rectangle is a descending list of at most eight positive heights bounded by seven. A list of length n has exactly n live thresholds, from 0 through n minus one. The empty list contributes none. The cardinality of the resulting dependent sum is 45,045. This checks the mathematical size of the exhaustive sample. The historical runs and timings are documented in the paper's data archive.

## Sharing the finite counts

The independent checker reached its memory limit during a direct check of the concrete tables. The new proof cancels the arithmetic offsets before substituting the concrete diagrams. The proof of the two numerical enumeration results now reuses 137 proved equalities for suffixes and upper bounds. The elementary lemmas beginSum, extendSum, and closeRow check each contribution and assemble the totals. Every equation is a Lean theorem. The specifications, all 113 targets and the toolchain are unchanged.
