# Computing Sprague–Grundy values in Gale’s Nim

[Preprint D3](https://doi.org/10.5281/zenodo.25755955) by Jin Xu. The subtitle is *Compression and sharp stabilization bounds*.

The mathematical specifications cover the game with a variable stopping threshold, equality of complete layers, the paired recurrence, both algorithms, the bit charge bound, finite-depth observations, optimal area allowances and the numerical examples. See [the statement index](targets.tsv) for the 112 individual comparisons. Indices refer to D3. For example, in Theorem 1 the paper's B is called Star in Lean. The older B in the Lean sources is the Tight policy of Section 7. TriK characterizes the greatest index, including when k is zero. The root cost is natural and the depth costs are minimized over integers.

Use Lean 4.36.0 and the locked dependencies. From this directory run `lake exe cache get` and `lake build`. The solution imports the sources in math/ and prints the axiom closure of every target. Challenge.lean is a separate specification with a placeholder for each statement to be checked. It is never imported by the solution. The formalizations extend the author's [archive version 1.1](https://doi.org/10.5281/zenodo.25597949). The game definitions and proof dependencies come from that archive. The new files include GalesNimSharpRank, GalesNimArticle, GalesNimArticleExamples and GalesNimArticleConsequences. GalesNimArticleOverlay selects the relevant part of GalesNimDamModel.

The time bound counts explicitly priced operations and addressing. It assumes the word costs described in Section 4. The Lean results concern these mathematical specifications. Elapsed times, resource observations and statements about the run logs are empirical. The proof does not certify a C++ compiler, hardware or historical measurements. The limiting question in the conclusion remains open.

MIT license. AI assistance included proof development, checking scripts, drafting and revision.

## Comparator alignment

The D3 reproduction archive contains the original locally checked Lean project. The first full preflight exposed differences in typeclass inference and the names Lean generates for shared pattern matchers across modules. For the external comparison this tree pins the natural-number instances in Challenge, groups the corresponding definitions spells out the two cases in the jump log using Nat.casesOn and uses direct arithmetic lemmas for the three label side conditions. The 112 targets, the mathematical theorem statements, the proof scripts and the dependency pins are unchanged. Use this revision for the full external check.
