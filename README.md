# Erdos Problem 642: Dense High-Girth Graphs Whose Cycles Have Strictly Fewer Chords Than Vertices

Lean 4 and Mathlib formalization resolving
[Erdos Problem 642](https://www.erdosproblems.com/642) in the negative, answering the question of
Hamburger and Szegedy (recorded by Guantao Chen, Paul Erdos, and William Staton in *J. Combin.
Theory Ser. B* **66** (1996), no. 1, 38--43, and by Paul Erdos in *Discrete Math.* **164** (1997),
no. 1--3, 81--85, p. 84) on whether every `n`-vertex simple graph in which every cycle has
strictly fewer chords than vertices has `O(n)` edges, accompanied by a self-contained 18-page AMS
paper ([`paper/erdos_642.pdf`](paper/erdos_642.pdf)).

## Mathematical Summary

Call a simple graph `G` *chord-light* (`Erdos642.CyclesHaveMoreVerticesThanChords G`) if every
simple cycle `c` of `G` has strictly fewer chords than `c.length` (equivalently, the induced
subgraph on the vertices of `c` has fewer than `2 * c.length` edges), and let
`f(n) = Erdos642.maxEdges n` be the maximum number of edges in a chord-light simple graph on
`Fin n`. Chen, Erdos, and Staton (1996) proved `f(n) = O(n^{3/2})`, and Nemanja Draganic,
Abhishek Methuku, David Munha Correia, and Benny Sudakov (*Random Structures Algorithms* **65**
(2024), no. 1, 3--16) established `f(n) = O(n (log n)^8)`. Related structural work of Zdenek
Dvorak, Beatriz Martins, Stephan Thomasse, and Nicolas Trotignon (2025, `arXiv:2502.04726`)
studies dense cycles and chords, and Nemanja Draganic and Antonio Girao (2026, `arXiv:2601.08769`)
proved that sufficiently large constant minimum degree guarantees a cycle of some length `l` with
`Omega(l / (log l)^c)` chords.

All proofs in `Erdos642.lean` compile with zero `sorry` declarations and depend only on the
standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`:

1. **Unconditional refutation of `f(n) = O(n)` and divergence of `f(n) / n` (Theorem 1.1).** As
   `n -> +infinity`, `(maxEdges n : Real) / n -> +infinity` (`tendsto_maxEdges_div_atTop`), so no
   constant `C` satisfies `(maxEdges n : Real) <= C * n` for all `n` (`not_uniform_edge_bound`)
   and `(fun n => (maxEdges n : Real))` is not `O(n)` along `atTop` (`not_erdos_642`).
2. **High-girth strongly unbalanced bipartite gadgets and arbitrary minimum degree (Theorem 1.2
   and Corollary 1.3).** By induction on `r >= 3` combining a unified spanning `p`-system edge
   invariant `|E_G(S_0, B_0)| <= (4 - eta_r) |S_0| + C_r p` with `eta_r = 1 / (2 * 4^{r - 3})` and
   `C_r = 9 * 6^{r - 3}`, a depth-`L` distance-`g` coloring tower dichotomy, uniform
   random-bijection attachment preserving local connected tree-sparsity, and multi-scale
   boundary-potential amortization with supercritical connected-component damping, we construct
   for all `r >= 3`, `R >= 2`, `g_0`, and `M_min` a finite simple bipartite chord-light graph on
   `Sum (Fin nA) (Fin M)` with `M >= M_min`, `1 <= nA`, `R * nA <= M`, uniform right degree `r`,
   pairwise distinct right neighborhoods, and girth strictly greater than `g_0`
   (`exists_bipartite_chordLight_highGirth`, average degree at least `2 * r * R / (R + 1)`).
   Minimum-degree pruning yields finite simple bipartite chord-light graphs of minimum degree at
   least `d` and girth strictly greater than `g_0` for all `d >= 1` and `g_0`
   (`exists_bipartite_chordLight_minDegree_highGirth`); whether sufficiently large constant
   minimum degree forces a cycle of length `l` with at least `eps * l` chords for a fixed
   `eps in (0, 1)` remains open.
3. **Foundational properties, tripartite baseline, exact small values, and sub-exponential upper
   bound (Theorems 1.4--1.5 and Propositions 6.1--6.2).** We prove acyclicity and injective comap
   preservation, attainment and binomial bounds for `maxEdges`, the uniform linear-bound
   characterization `isBigO_iff_uniform_edge_bound`, the complete tripartite bound
   `3 * n - 7 <= maxEdges n` for all `n >= 6`, the exact values
   `(maxEdges 0, ..., maxEdges 6) = (0, 0, 1, 3, 6, 9, 11)`, the bipartite small-set doubling
   rigidity bound `exists_degree_le_seven_of_doubling`, and the self-contained upper bound
   `maxEdges n <= 12 * n * exp(sqrt(2 * log 3 * log n))` for all `n >= 3` (`maxEdges_le_subexp`).

## Main Declarations

| Declaration | Source | Paper | Description |
| :--- | :--- | :--- | :--- |
| `Erdos642.CyclesHaveMoreVerticesThanChords` | [`Erdos642.lean#L63`](Erdos642.lean#L63) | Section 1, Eq. (1) | Chord-light predicate: every simple cycle `c` of `G` has strictly fewer chords than `c.length` |
| `Erdos642.maxEdges` | [`Erdos642.lean#L69`](Erdos642.lean#L69) | Section 1, Eq. (1) | Extremal edge count `f(n)` over all chord-light simple graphs on `Fin n` |
| `Erdos642.cyclesHaveMoreVerticesThanChords_of_isAcyclic` | [`Erdos642.lean#L215`](Erdos642.lean#L215) | Proposition 6.1 | Every acyclic simple graph is chord-light |
| `Erdos642.cyclesHaveMoreVerticesThanChords_comap` | [`Erdos642.lean#L220`](Erdos642.lean#L220) | Proposition 6.1 | Pullback invariance of chord-lightness along injective vertex maps |
| `Erdos642.le_maxEdges` | [`Erdos642.lean#L249`](Erdos642.lean#L249) | Proposition 6.1 | Every chord-light graph `G` on `Fin n` satisfies `G.edgeSet.ncard <= maxEdges n` |
| `Erdos642.exists_maxEdges` | [`Erdos642.lean#L255`](Erdos642.lean#L255) | Proposition 6.1 | Attainment of `maxEdges n` by a chord-light simple graph on `Fin n` |
| `Erdos642.maxEdges_le_choose_two` | [`Erdos642.lean#L267`](Erdos642.lean#L267) | Proposition 6.1 | Binomial upper bound `maxEdges n <= n.choose 2` |
| `Erdos642.maxEdges_zero` | [`Erdos642.lean#L275`](Erdos642.lean#L275) | Proposition 6.2, Table 3 | Exact value `maxEdges 0 = 0` |
| `Erdos642.isBigO_iff_uniform_edge_bound` | [`Erdos642.lean#L280`](Erdos642.lean#L280) | Proposition 6.1 | Equivalence of `maxEdges n = O(n)` with a uniform linear edge bound over all chord-light graphs |
| `Erdos642.three_mul_sub_seven_le_maxEdges` | [`Erdos642.lean#L523`](Erdos642.lean#L523) | Proposition 6.2 | Complete tripartite lower bound `3 * n - 7 <= maxEdges n` for all `n >= 6` |
| `Erdos642.maxEdges_one` | [`Erdos642.lean#L689`](Erdos642.lean#L689) | Proposition 6.2, Table 3 | Exact value `maxEdges 1 = 0` |
| `Erdos642.maxEdges_two` | [`Erdos642.lean#L692`](Erdos642.lean#L692) | Proposition 6.2, Table 3 | Exact value `maxEdges 2 = 1` |
| `Erdos642.maxEdges_three` | [`Erdos642.lean#L696`](Erdos642.lean#L696) | Proposition 6.2, Table 3 | Exact value `maxEdges 3 = 3` |
| `Erdos642.maxEdges_four` | [`Erdos642.lean#L700`](Erdos642.lean#L700) | Proposition 6.2, Table 3 | Exact value `maxEdges 4 = 6` |
| `Erdos642.maxEdges_five` | [`Erdos642.lean#L705`](Erdos642.lean#L705) | Proposition 6.2, Table 3 | Exact value `maxEdges 5 = 9` |
| `Erdos642.maxEdges_six` | [`Erdos642.lean#L819`](Erdos642.lean#L819) | Proposition 6.2, Table 3 | Exact value `maxEdges 6 = 11` |
| `Erdos642.exists_degree_le_seven_of_doubling` | [`Erdos642.lean#L1285`](Erdos642.lean#L1285) | Theorem 1.4 | Bipartite small-set doubling rigidity yielding a vertex of degree at most `7` |
| `Erdos642.maxEdges_le_subexp` | [`Erdos642.lean#L1460`](Erdos642.lean#L1460) | Theorem 1.5, Eq. (4) | Self-contained bound `maxEdges n <= 12 * n * exp(sqrt(2 * log 3 * log n))` for all `n >= 3` |
| `Erdos642.exists_bipartite_chordLight_highGirth` | [`Erdos642.lean#L8711`](Erdos642.lean#L8711) | Theorem 1.2 | Arbitrary-size high-girth bipartite chord-light graphs with `R * nA <= M`, right degree `r`, and distinct right neighborhoods |
| `Erdos642.exists_bipartite_chordLight_minDegree_highGirth` | [`Erdos642.lean#L8732`](Erdos642.lean#L8732) | Corollary 1.3 | Finite simple bipartite chord-light graphs of minimum degree `>= d` and girth `> g_0` |
| `Erdos642.tendsto_maxEdges_div_atTop` | [`Erdos642.lean#L8792`](Erdos642.lean#L8792) | Theorem 1.1, Eq. (2) | Divergence `(maxEdges n : Real) / n -> +infinity` along `atTop` |
| `Erdos642.not_uniform_edge_bound` | [`Erdos642.lean#L8797`](Erdos642.lean#L8797) | Theorem 1.1 | Nonexistence of a constant `C` with `(maxEdges n : Real) <= C * n` for all `n` |
| `Erdos642.not_erdos_642` | [`Erdos642.lean#L8803`](Erdos642.lean#L8803) | Theorem 1.1 | Refutation of Erdos Problem 642: `(fun n => (maxEdges n : Real))` is not `O(n)` along `atTop` |

## Repository Layout

- `Erdos642.lean` -- standalone Lean 4 entry point (2 public definitions and 21 exported
  theorems, 8,809 lines over 3 Mathlib imports).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 21 exported theorems.
- `paper/erdos_642.tex`, `paper/erdos_642.pdf` -- self-contained 18-page AMS paper aligned 1-to-1
  with all 23 public declarations of `Erdos642.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
lake env comparator comparator.json
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the Apache
License, Version 2.0 (`LICENSE`).
