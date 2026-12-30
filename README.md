# The exact Zarankiewicz number z(15,15;4,4) = 145

A 15 × 15 Boolean matrix can have **145 ones** without containing an all-ones 4 × 4 submatrix. Every 15 × 15 Boolean matrix with at least 146 ones contains an all-ones 4 × 4 submatrix. The four rows and four columns may be chosen anywhere. They need not be consecutive.

This project formalizes the exact value in Lean 4.36.0. Two local kernel checks accepted the same solution export. The [metadata](formalization.yaml) records the scope, sources, contributors and review status. No Palomar verification or registration is claimed.

## Claim and mathematical context

[Challenge.lean](src/Challenge.lean) states `Zarankiewicz15.exact_15_4` as the conjunction of an existence claim at 145 and a universal bound of 145. A matrix is a function from two indices in `Fin 15` to `Bool`. Two injections from `Fin 4` select distinct indices on each axis. The forbidden pattern requires all sixteen intersections to be true. The flattened row lists count each of the 225 entries exactly once. There are no degree or symmetry assumptions on the input.

In extremal graph theory, the same maximum counts edges in a simple bipartite graph with fifteen vertices per part and no copy of K₄,₄. The two parts index rows and columns. Edges correspond to ones. This interpretation explains the degree arguments below. The formal theorem uses matrices.

The finite value sharpens a bound in the tables used by researchers studying Zarankiewicz numbers and bipartite Ramsey problems. [Collins, Riasanovsky, Wallace and Radziszowski, Table 5](https://arxiv.org/pdf/1604.01257#page=13) reported an upper bound of 151. The [Leaps in Bounds history](https://leapsinbounds.org/constants/zarankiewicz-15-4/) tracks the construction at 145 and Moshe Barak's later upper bound of 147. Excluding weight 146 closes that two-unit gap. We have not established whether this upper bound of 145 was known before our submission to Leaps in Bounds. This port covers only the stated parameters and makes no priority claim.

## How to read the proof

[Witness.lean](src/Witness.lean) checks [pinetail-a's construction](https://github.com/daniel-munro/leaps-in-bounds/blob/fc842d169def986ba9802315521ddcd3bfbd10c3/certificates/zarankiewicz/zarankiewicz-15-4-lower-145.yml). The certificate credits the search to Antigravity. Column zero occupies the least significant bit of each mask, so the printed binary strings reverse the displayed rows.

For the upper bound, clear excess ones from any hypothetical counterexample until exactly 146 remain. This preserves avoidance. Deleting any row and column then leaves an admissible 14 × 14 matrix of weight at most 129. Thus the sum of the two deleted line weights, less their intersection, is at least 17. A row with at most seven ones would force every column to have at least ten, giving at least 150 ones. Transposition gives the same conclusion for columns.

[Public14.lean](src/Public14.lean) derives `Ten.order14` from the included port of [Barak's order-14 proof](https://github.com/daniel-munro/leaps-in-bounds/pull/665). [Complete15.lean](src/Complete15.lean) derives the deletion hypothesis for the minimum-degree-eight branch. [Exact15.lean](src/Exact15.lean) supplies `Ten.order14` to `upper_from_order14`. No literature bound remains as an assumption.

[Split.lean](src/Split.lean) organizes the cases. A row and a column both of weight eight would remove at most sixteen ones together, contradicting the deletion bound. When the minimum is eight, transposition therefore lets us take a row of weight eight with all columns of weight at least nine. Once minimum degree eight is excluded, the minimum is at least nine and the maximum across both axes is at least ten because 15 × 9 < 146.

| Degree condition | Entry module | Exclusion lemma |
| --- | --- | --- |
| Minimum 8 | [JobsDone](src/JobsDone.lean) | `Review75.exclude_small_given` |
| Minimum ≥ 9, maximum 10 | [Phase8B](src/Phase8B.lean) | `EightB.exclude_ten` |
| Minimum ≥ 9, maximum 11 | [Phase9](src/Phase9.lean) | `Nine.exclude_eleven` |
| Minimum ≥ 9, maximum 12 or 13 | [Phase10](src/Phase10.lean) | `Ten.exclude_middle` |
| Minimum ≥ 9, maximum 14 or 15 | [Phase9High](src/Phase9High.lean) | `High.exclude_fourteen` |

The [original proof guide](https://github.com/yuon145/zarankiewicz-15-4-lean/blob/bf61568638dc4dde8e34e8462eccf5438e3e4729/docs/PROOF.md) explains the reductions and finite computations. [Solution.lean](src/Solution.lean) applies `Zarankiewicz15.by_injections`. Challenge contains one intentional `sorry` for the problem statement. Solution imports only Exact15 directly. Its dependency closure excludes Challenge. Elaborate the entry modules separately because they declare the same theorem name.

## Earlier work and contributions

- The [earlier public repository](https://github.com/yuon145/zarankiewicz-15-4-lean/tree/bf61568638dc4dde8e34e8462eccf5438e3e4729) already includes the equality `z15_4_4` and the injection formulation. [Leaps in Bounds PR 926](https://github.com/daniel-munro/leaps-in-bounds/pull/926) contributed only the upper bound, recorded there as **Attested**. The earlier Board15 and Exact15 checks concern separate exports.
- This port brings the development into the Lean module system, exposes necessary declarations and imports, expands packed order-14 source and provides separate Challenge and Solution modules for the equality. It includes the proof sources and has no external Lake packages. The earlier optional Mathlib bridge stays in the original distribution.
- [Moshe Barak's result](https://doi.org/10.5281/zenodo.25423323) supplies the order-14 bound. [MathWorld](https://mathworld.wolfram.com/ZarankiewiczNumber.html) describes Robert Foster's separate confirmation. The adapted [order-14 sources](src/LeapsInBounds/Proofs/Z14129) derive from the [Leaps in Bounds snapshot](https://github.com/daniel-munro/leaps-in-bounds/tree/fc842d169def986ba9802315521ddcd3bfbd10c3/formal/LeapsInBounds/Proofs/Z14129).

### Human responsibility and AI contributions

**yuon145** selected the problem, directed verification and requested separate AI reviews. As the human author and maintainer of this formalization, yuon145 takes responsibility for the result and its attribution, investigates reported errors and coordinates corrections.

yuon145 reports using **ChatGPT 6.3 Astra Pro** for most of the work and **Codex 6.3 Astra Ultra** occasionally for review.

- **Proof development.** Under yuon145's direction, ChatGPT developed the order-15 upper-bound argument and wrote the original Lean formalization and checking programs.
- **Port and verification.** AI assistance covered the module port, local builds, export checks, kernel runs and documentation. Earlier project notes mention the Codex environment for the port and local testing. The records do not identify the model used for each run.
- **Review.** Separate AI reviews examined the sources, provenance, exported proof and logs, and repeated statement, axiom and control checks. The review status is `agent-reviewed`. No human peer review is claimed.

## Build and local evidence

Use the pinned [toolchain](lean-toolchain) in a fresh Linux workspace. For a conservative local build one may limit concurrency. The full build can take hours.

```sh
export LEAN_NUM_THREADS=1
lake build +Challenge
lake build +Solution
```

[comparator.json](comparator.json) selects one theorem and permits `propext`, `Classical.choice` and `Quot.sound`. Local `Lake.Check.compareAt` and `Lake.Check.checkAxioms` succeeded. The following two runs on the port used the same solution export of 366,468,053 bytes, SHA-256 `395b696229bc26883a9cfe7a8a5c3bba9db6105bc7449eed4e2bd76f2fa873e2`.

| Local checker | Wall time | Peak RSS | Recorded outcome |
| --- | ---: | ---: | --- |
| Lean 4.36.0 leanchecker | 17,802.422 s | 6.02 GiB | accepted, exit 0 |
| con-ron from Lean 4.37.0-rc2, two jobs | 5,065.126 s | 4.43 GiB | accepted, exit 0 |

The runs overlapped. The separate review inspected both full replay logs and repeated smaller controls. It did not repeat the two full replays. The registry builds and exports from source under its own controls, so its elapsed times and export bytes can differ. The local timings indicate a risk of exceeding the standard execution budget. No full NanoDa verdict is claimed. Private logs, exports and audit tools are excluded from the source tree.

## Licensing and notices

The [MIT License](LICENSE) applies to the new contributions to this project to the extent the contributor can license them. Third-party material remains subject to its original terms. The [third-party notices](THIRD_PARTY_NOTICES.md), [order-14 MIT text](licenses/ext14/LICENSE) and [other upstream MIT text](licenses/official/LICENSE) are preserved.

The paths, exported declarations and two YAML certificates described in the inherited notices and [ORIGIN.txt](licenses/ext14/ORIGIN.txt) refer to the earlier distribution. This source tree omits the exported proof data. The license here applies to this distribution and leaves the earlier repository's terms unchanged.
