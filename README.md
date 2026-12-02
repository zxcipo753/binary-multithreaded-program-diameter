# The exact diameter of binary multithreaded programs

**Peiwei Wu and Qian Peng** · The University of Melbourne · [Archived manuscript and proof](https://doi.org/10.5281/zenodo.24748082)

A program has one shared bit and one private bit per thread. A step changes the shared bit and the private bit of a single thread according to that thread's own relation. For every (n ≥ 5), the greatest finite shortest-path length over all programs on (n) threads and all reachable endpoints is **3n**. The question and the sharp lower-bound construction are due to Alexander Malkis. [Original problem (OEIS A290642)](https://oeis.org/A290642) · [Malkis and Borgwardt (2017)](https://doi.org/10.1109/ICDCS.2017.290)

The upper bound comes from choosing a different path to the same endpoint. Three threads suffice to do all repeated work. The other threads act at most once each. Their upward and downward flips of the shared bit can be counted and restored, giving a finite certificate independent of (n). [Manuscript](diameter.pdf) · [Theorem in Lean](proof/MalkisDiameter.lean)

Public research notes by `moridinamael` proposed the flux argument. In note 908904, `kent234535` proposed a three-controller conjecture and reported exploratory four-thread tests. The exchange proof treats all thread counts in the theorem. [Discussion of the original problem](https://lefttosolve.com/p/oeis-a290642)

### Verify the proof

The proof uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Mathlib environment with cached objects, run the following commands from the repository root.

```sh
proof_dir=$(pwd)
cd /path/to/pinned-mathlib-project
lake env python3 "$proof_dir/proof/verify_diameter.py" --build "$proof_dir/build"
```

A suitable environment is the Left to Solve checkout of Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, or a Mathlib checkout at the revision above with the matching Lean toolchain. For a fresh Mathlib checkout, run `lake exe cache get` before the verification command. The driver compiles the dependency tree in order. It checks the final theorem's axiom report against `propext`, `Classical.choice`, and `Quot.sound`.

The standalone statement contains the original definitions of programs, global states, paths and attainable distances. To check the exact registered target as well, download the pinned upstream statement and pass it to the same driver. The driver checks its SHA-256 digest. The registered wrapper copies the **type** of the upstream conjecture.

```sh
curl -fL https://raw.githubusercontent.com/lefttosolve2/open-math-agents/89d351db9f6d2c0151b641dffaf07fec3b3dc20e/statements/oeis-a290642.lean -o "$proof_dir/upstream.lean"
lake env python3 "$proof_dir/proof/verify_diameter.py" --build "$proof_dir/build-registry" --original-statement "$proof_dir/upstream.lean"
```

### What to inspect

| Source | Mathematical role |
| --- | --- |
| [ClockLower](proof/ClockLower.lean) | The clock potential increases by one on every allowed step and attains (3n). |
| [LabelledRepair](proof/LabelledRepair.lean) | A controller exchange lifts to a run with the original thread labels. |
| [PumpTrace](proof/PumpTrace.lean) | A controller cycle restores two excess flips within the length budget. |
| [OrdinaryBookProof](proof/OrdinaryBookProof.lean), [FoldedBookProof](proof/FoldedBookProof.lean) | Closure under controller moves, worker moves and changes of the visit flag. |
| [AllSeedRows](proof/AllSeedRows.lean) | Explicit short paths cover the finite boundary requirements. |
| [RepairsBookProof](proof/RepairsBookProof.lean) | The 36 pairs of rules permit keeping or exchanging a controller. |
| [MalkisDiameter](proof/MalkisDiameter.lean) | The four finite results discharge every hypothesis of the general bound. |

An independent antichain calculation uses standard C++17.

```sh
c++ -O3 -std=c++17 basis_certificate.cpp -o check-basis
./check-basis
```

It checks 17,568 implications over 6,458,424 minimal antecedents and 586,437 shortest-path requirements over 15,200 concrete programs. The Lean proof checks its own certificates.

### Author contributions and use of AI

Peiwei Wu and Qian Peng directed the project toward a complete proof of the registered diameter conjecture. They used OpenAI Codex to develop the normal-form argument, construct and test the finite certificates, implement the Lean formalization, and draft the exposition. The public discussion of single-thread flux and pumping by `moridinamael` informed the counter-extension argument. [Research notes](https://lefttosolve.com/p/oeis-a290642)

The code is distributed under Apache-2.0 and the manuscript under CC BY 4.0. The source and attribution for the registered definitions appear in [NOTICE](NOTICE).
