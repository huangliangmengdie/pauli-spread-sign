# Formal proof guide

[Paper](../PauliSpreadSign.pdf) · [Root module](Spread.lean) · [Axiom audit](Audit.lean) · [Toolchain](lean-toolchain) · [Dependency lockfile](lake-manifest.json)

## From the finite field to the sign theorem

Start with [Threshold](Spread/Threshold.lean). The quantifier over states is inside the equivalence in `Spread.NT.classify`. For $n\ge3$ there exists a negative state. The name `all_negative` refers to availability of a witness in each dimension.

| Question | Entry points |
| --- | --- |
| What data specify a Pauli system? | [Walsh](Spread/Walsh.lean), [Existence](Spread/Existence.lean) |
| Which measurement probabilities and expectation values are used? | [Pauli](Spread/Pauli.lean), [Born](Spread/Born.lean), [MUB](Spread/MUB.lean) |
| What is $T$? | [Variance](Spread/Variance.lean) sets the normalization by the ordered-pair sum. The grouping formula is in [Transform](Spread/Transform.lean). |
| Where are the fifteen squares and counterexamples? | [Four](Spread/Four.lean), [Counter](Spread/Counter.lean), [Small](Spread/Small.lean), [Sixteen](Spread/Sixteen.lean), [Families](Spread/Families.lean) |
| How are the two character ensembles realized? | [CharacterState](Spread/CharacterState.lean), [Oscillator](Spread/Oscillator.lean), [TorusState](Spread/TorusState.lean) |
| How are their transforms combined? | [Helleseth](Spread/Helleseth.lean), [TorusSurface](Spread/TorusSurface.lean), [XEnergy](Spread/XEnergy.lean), [TwoWeights](Spread/TwoWeights.lean) |
| How is nonnegativity excluded? | [OddUnconditional](Spread/OddUnconditional.lean), [EvenUnconditional](Spread/EvenUnconditional.lean), [Jacobi](Spread/Jacobi.lean), [Involution](Spread/Involution.lean) |

The special-case entropy application in the introduction belongs to the companion project. The formalized question here is the sign of the line correction and its variants.

## Build and inspect

All source paths here are relative to `Proof/`. Work in this directory with [elan](https://github.com/leanprover/elan) and Git installed. Mathlib's cache avoids compiling its dependencies locally.

~~~bash
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

The [audit output](../Verification/clean_audit.log) lists the axiom dependencies of 24 selected statements. The allowed standard dependencies are `propext`, `Classical.choice` and `Quot.sound`. No project-specific axiom or proof placeholder is required. To see the type of any statement, place `import Spread` followed by a line containing `#check` and its full name in a temporary Lean file. Run `lake env lean` on that file.

[replay.sh](replay.sh) invokes Lean's `leanchecker` for each of the 85 source modules under `Spread/`, one at a time. External Mathlib modules are dependencies. The [record](../Verification/clean_replay.log) covers the local modules. For a clean local rebuild, remove only `Proof/.lake/build` from this project and repeat the commands above.
