# Independent checks

Run `python3 Verification/check_all.py` from the repository root on Python 3.11 or later. This directory uses only the standard library. Run without `-O` so assertions are enabled. The checks do not call a numerical optimizer or require Lean.

| Script | Computation |
| --- | --- |
| [binary_examples.py](binary_examples.py) | Computes Pauli expectations and the quartic arrays directly in Gaussian integers and rational numbers. Tests the two grouping identities, the four- and eight-dimensional square formulas and three explicit negative examples. |
| [tori.py](tori.py) | Enumerates ordered triples in the two groups for $q=4,8,16,32,64$, using the absolute trace. Independently sums the Kloosterman expressions and compares the spectra, first moments, joint energy and involution energy. Reproduces the table in §8.1. |
| [endpoints.py](endpoints.py) | Cross-multiplies rational functions over the integer polynomial ring and checks the positive Horner evaluations at 8 and 1024. |

The first script uses the low bit as its additive character to match the explicit states in §2. The second uses absolute trace to match §§3–7. A finite list of examples alone cannot settle the quantifier over all binary dimensions. The uniform part is proved in the paper and [formal development](../Proof/Spread/Threshold.lean).

## Integrity and scope

[check_all.py](check_all.py) verifies every entry in [SHA256SUMS](../SHA256SUMS) and compares the saved audit and replay to the local source inventory. The hash manifest detects changes relative to this snapshot. It does not establish authorship. Start with a fresh copy to repeat a release check after editing sources.

The default command repeats the Python computations. To repeat the formal verification as well, install the Lean dependencies in the [proof guide](../Proof/README.md) and add `--lean` for the build and axiom audit, or `--replay` for those steps and the local kernel replay.
