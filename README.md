# The exact diameter of binary multithreaded programs

**Peiwei Wu and Qian Peng** · The University of Melbourne · [Version 1.2.0 manuscript and proof](https://doi.org/10.5281/zenodo.24749690)

For every $n\ge5$, the maximum finite shortest-path length over all binary programs with $n$ labelled threads is exactly $3n$. Each thread has one private bit and can update it together with a single shared bit using its own transition rules. Malkis exhibited a program attaining $3n$ and conjectured the matching upper bound. [Original problem (OEIS A290642)](https://oeis.org/A290642) · [Prior work on upper bounds](https://doi.org/10.1016/j.jpdc.2021.11.008)

The proof also gives the upper bound $D(n)\le\max(3n,n+10)$ for $n\ge3$, attaining the known values 13 and 14 at three and four threads. [Uniform bound and independent-thread argument](proof/UniformBound.lean)

The proof constructs a short path to any reachable endpoint. Three threads suffice to perform all repeated moves. The paper gives a five-thread example where all three are necessary, with a seven-step execution that a reader can check by hand. For the length bound, the upward and downward shared-bit flips of the other threads are counted, reduced to a finite range, and restored within the budget. [Read the paper (PDF)](diameter.pdf) · [Exact diameter in Lean](proof/MalkisDiameter.lean) · [Why three controllers are necessary](proof/ThreeNecessary.lean)

Public research notes by `moridinamael` proposed the flux argument. In note 908904, `kent234535` proposed a three-controller conjecture and reported exploratory four-thread tests. The exchange proof treats all thread counts in the theorem. [Discussion of the original problem](https://lefttosolve.com/p/oeis-a290642)

### Verify the proof

The proof uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. In a Mathlib environment with cached objects, run the following commands from the repository root.

```sh
proof_dir=$(pwd)
cd /path/to/pinned-mathlib-project
lake env python3 "$proof_dir/proof/verify_diameter.py" --build "$proof_dir/build"
```

A suitable environment is the Left to Solve checkout of Formal Conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, or a Mathlib checkout at the revision above with the matching Lean toolchain. For a fresh Mathlib checkout, run `lake exe cache get` before the verification command. The driver compiles the dependency tree in order. It checks the final theorem's axiom report against `propext`, `Classical.choice`, and `Quot.sound`.

To check the theorem against the original problem statement, the archive includes the exact upstream text. The driver verifies its SHA-256 digest, takes the type of the registered conjecture, and checks the proof of that proposition along with the separate sharpness example. Use the same Mathlib environment for this check.

```sh
lake env python3 "$proof_dir/proof/verify_diameter.py" --build "$proof_dir/build-registry" --original-statement "$proof_dir/upstream/oeis-a290642.lean.txt"
```

### What to inspect

| Source | Mathematical role |
| --- | --- |
| [ClockLower](proof/ClockLower.lean) | The clock potential increases by one on every allowed step and attains $3n$. |
| [LabelledRepair](proof/LabelledRepair.lean) | A controller exchange lifts to a run with the original thread labels. |
| [PumpTrace](proof/PumpTrace.lean) | A controller cycle restores two excess flips within the length budget. |
| [OrdinaryBookProof](proof/OrdinaryBookProof.lean), [FoldedBookProof](proof/FoldedBookProof.lean) | Closure under controller moves, worker moves and changes of the visit flag. |
| [AllSeedRows](proof/AllSeedRows.lean) | Explicit short paths cover the finite boundary requirements. |
| [RepairsBookProof](proof/RepairsBookProof.lean) | The 36 pairs of rules permit keeping or exchanging a controller. |
| [ThreeNecessary](proof/ThreeNecessary.lean) | Three specified threads must each act at least twice to reach the chosen endpoint in a five-thread program. |
| [UniformBound](proof/UniformBound.lean) | An independent one-step thread raises a prescribed distance by exactly one, yielding the small-case upper bounds from the five-thread theorem. |
| [MalkisDiameter](proof/MalkisDiameter.lean) | The four finite results discharge every hypothesis of the general bound. |

An independent antichain calculation uses standard C++17.

```sh
c++ -O3 -std=c++17 basis_certificate.cpp -o check-basis
./check-basis
```

It checks 17,568 implications over 6,458,424 minimal antecedents and 586,437 shortest-path requirements over 15,200 concrete programs. The Lean proof checks its own certificates.

### Author contributions and use of AI

Peiwei Wu and Qian Peng directed the investigation of Malkis's diameter conjecture. They used OpenAI Codex to develop the controller-exchange and length arguments, construct and test the finite certificates, formalize the proofs in Lean, and draft and revise the manuscript.

The code is distributed under Apache-2.0 and the manuscript under CC BY 4.0. The source and attribution for the registered definitions appear in [NOTICE](NOTICE).
