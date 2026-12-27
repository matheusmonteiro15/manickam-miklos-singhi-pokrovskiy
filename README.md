# Pokrovskiy's Linear Bound for the Manickam–Miklós–Singhi Conjecture

> **Proved theorem (`ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy`).** There is an absolute constant $C$ such that whenever $k \ge 1$, $n \ge Ck$, and real numbers $x_1,\dots,x_n$ satisfy $\sum_i x_i = 0$, at least $\binom{n-1}{k-1}$ of the $k$-element subsets $S \subseteq \{1,\dots,n\}$ satisfy $\sum_{i \in S} x_i \ge 0$.

This is a standalone, sorry-free Lean 4 (`v4.37.1`) / Mathlib formalization of **Pokrovskiy's linear bound** for the Manickam–Miklós–Singhi conjecture (2015), matching verbatim the statement and `nonnegSubsetCount` definition in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f1a3c195f344443d9086d175f44f3ae9a57587d2/FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean). The formal proof gives the explicit threshold $C = 10^{46}$.

## Mathematical Background

For $n,k \in \mathbb{N}$ and $x : \mathrm{Fin}\,n \to \mathbb{R}$, `nonnegSubsetCount n k x` counts the $k$-subsets $S$ of $\{1,\dots,n\}$ whose weight sum is nonnegative:
$$
\texttt{nonnegSubsetCount}\ n\ k\ x
  = \#\left\{S \subseteq \mathrm{Fin}\,n : |S| = k,\ \sum_{i \in S} x_i \ge 0\right\}.
$$
The Manickam–Miklós–Singhi conjecture (1988) asks whether $\sum_i x_i = 0$ and $n \ge 4k$ imply
$$
\texttt{nonnegSubsetCount}\ n\ k\ x \ge \binom{n-1}{k-1}.
$$
Pokrovskiy (2015) proved a linear-in-$k$ threshold $n \ge Ck$ for some absolute constant $C$, with the formalized argument yielding $C = 10^{46}$. The quadratic case $n \ge 8k^2$ is proved by the antitone-weight / block-sum method following Chowdhury, Sarkis and Shahriari (2014). For the remaining sparse range $10^{46}k \le n < 8k^2$, the proof studies Pokrovskiy's cyclic double-interval hypergraph: cover and transverse claims are combined using Dyson transforms and a $\mathbb{Z}/k\mathbb{Z}$ sumset-growth theorem. A permutation-averaging lemma passes from an estimate on cyclic double intervals to arbitrary $k$-subsets.

## Proof Structure

- `Challenge.lean`: verbatim Mathlib-only statement of `nonnegSubsetCount` and the target theorem `ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy` (contains the expected `sorry` placeholder).
- `Pokrovskiy/Defs.lean`: local `nonnegSubsetCount` definition and the elementary $k=1$ case.
- `Pokrovskiy/Averaging.lean`: permutation-averaging lemma, the reduction propositions `H1` (quadratic range) and `H2` (sparse cyclic range), and the assembly theorem `main` with constant $10^{46}$.
- `Pokrovskiy/Quadratic.lean`: the quadratic-range theorem (`OMA.npokStep1`, proving `H1` for $n \ge 8k^2$) via antitone rearrangement and block/factorial estimates.
- `Pokrovskiy/Hypergraph.lean`: the cyclic double-interval hypergraph `Idx n k`, cyclic interval sums, edge sums, shifts/reflections, and the slot/bundle counting lemmas.
- `Pokrovskiy/AddComb.lean`: representation counts, Dyson transforms, and the sumset-growth estimate in $\mathbb{Z}/k\mathbb{Z}$ (`sumset_growth_zmod`).
- `Pokrovskiy/Cover.lean`: nonnegative and bad edges, invariance under shifts and reflections, and the cover claim (`claim_cover`).
- `Pokrovskiy/Transverse.lean`: interior pairs, propagation sets, and the transverse claim (`claim_transverse`).
- `Pokrovskiy/Main.lean`: combination of cover and transverse claims in `PokrovskiyMain.prove_H2` and export of `OMA.npokStep2` (proving `H2`).
- `Pokrovskiy.lean`: library root importing all proof modules.
- `Solution.lean`: exports the proved target theorem by applying `Averaging.main` to `OMA.npokStep1` and `OMA.npokStep2`.

## Theorem Table

| Module | Main result |
|---|---|
| `Pokrovskiy.Defs` | `nonnegSubsetCount`; `manickam_miklos_singhi_conjecture.variants.one` ($k=1$) |
| `Pokrovskiy.Averaging` | `average`; `main : H1 → H2 → target` with $C = 10^{46}$ |
| `Pokrovskiy.Quadratic` | `OMA.npokStep1 : H1` ($n \ge 8k^2$) |
| `Pokrovskiy.Hypergraph` | cyclic double-interval definition and bundle/slot bounds |
| `Pokrovskiy.AddComb` | `sumset_growth_zmod` |
| `Pokrovskiy.Cover` | `claim_cover` |
| `Pokrovskiy.Transverse` | `claim_transverse` |
| `Pokrovskiy.Main` | `PokrovskiyMain.prove_H2`; `OMA.npokStep2 : H2` |
| `Solution` | `ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy` |

## Verification

```bash
lake --wfail build Pokrovskiy Solution
python3 scripts/check-lean-sources.py
lake build Challenge   # expected: one `sorry` warning in Challenge.lean
./scripts/verify-comparator.sh
```

The target declaration depends only on the standard axioms `[propext, Classical.choice, Quot.sound]`; the proof library contains no `sorry`, `admit`, or `axiom`.

## References

- N. Manickam, D. Miklós, and N. M. Singhi, *On the number of nonnegative partial sums of a nonnegative sum*, Colloq. Math. Soc. János Bolyai 52 (1988), 385–392.
- N. Manickam and N. M. Singhi, *First distribution invariants and EKR theorems*, J. Combin. Theory Ser. A 48 (1988), 91–103.
- A. Chowdhury, G. Sarkis, and S. Shahriari, *The Manickam–Miklós–Singhi conjectures for sets and vector spaces*, J. Combin. Theory Ser. A 128 (2014), 84–103; [arXiv:1309.2212](https://arxiv.org/abs/1309.2212).
- A. Pokrovskiy, *A linear bound on the Manickam–Miklós–Singhi conjecture*, J. Combin. Theory Ser. A 133 (2015), 280–306; [arXiv:1308.2176](https://arxiv.org/abs/1308.2176).
- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f1a3c195f344443d9086d175f44f3ae9a57587d2/FormalConjectures/Paper/ManickamMiklosSinghiConjecture.lean): source of the verbatim statement and `nonnegSubsetCount` definition (Apache-2.0).

## Attribution

The modular Lean proof in `Pokrovskiy/` is adapted for this standalone repository (split into modules, namespaced, and adjusted for Lean 4.37.1) from the Apache-2.0 formalization in [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents/blob/cd28346d3cd479bbe30b43678b2c44ae7355aba5/proofs/ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.pokrovskiy.lean). The underlying mathematical argument is due to Pokrovskiy (2015), with the reduction and estimates referenced in the source header (including contributions by `@steveDOTdigital`, `@marcusbuffett`, and `@nijv`).

Packaged for submission to the [Palomar Registry](https://submit.palomar-registry.org/) (`version: "v0.4"`). The repository is released under Apache-2.0; see `LICENSE`.
