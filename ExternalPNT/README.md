# Provenance and compatibility

These files are a proof-preserving port of the Wiener–Ikehara and fixed-arithmetic-progression prime number theorem development in [WanfangChen/Erdos](https://github.com/WanfangChen/Erdos), commit `97cf619ff3621df225fce2918ff0adaa0d208275`, under the Apache-2.0 license. The `PNT*` support files and `WienerCore` originate in that repository's `Erdos279/External` directory and acknowledge the PrimeNumberTheoremAnd development. The arithmetic-progression files originate in its `Erdos279` directory.

The upstream source targets Lean 4.27.0-rc1. The squares archive backported it to Lean 4.19.0 and removed blueprint metadata. The previous port targeted Lean and Mathlib 4.33.1. The current version updates the imports, renamed APIs and tactics for Lean and Mathlib 4.37.0. `Squares.Chebyshev` now imports Mathlib’s Chebyshev estimates and supplies the extra lemmas used here. Mathematical hypotheses and conclusions are preserved. The proof terms are checked by the Lean kernel. No new axioms are introduced.

`LICENSE` is copied from the source repository. Upstream file names are retained to make comparison straightforward.

The original Wiener–Ikehara source is [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), tag `v4.27.0-rc1`, as recorded in the upstream third-party notice.
