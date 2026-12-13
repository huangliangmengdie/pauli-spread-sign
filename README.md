# The sign of the Pauli spread correction in binary dimension

[Paper · PDF](PauliSpreadSign.pdf) · [LaTeX](Manuscript/paper.tex) · [Lean guide](Proof/README.md) · [Independent checks](Verification/README.md) · [中文说明](README.zh-CN.md)

**Research preprint • 13 December 2026 • Not peer reviewed**

For $q=2^n$, take the $q+1$ commuting Pauli classes of a binary finite field. For each unordered line in a class, let $a,b,c$ be the three expectation values, with signs chosen multiplicatively within the class. Sum

$$3abc-a^2b^2-b^2c^2-c^2a^2$$

over all such lines and classes to obtain $T$. **The inequality $T\ge 0$ holds for every pure state if and only if $n\le 2$.** The line sum is empty in dimension two. In dimension four $2T$ is a sum of fifteen explicit real squares. In dimension eight one pure state makes every class contribution negative.

## How the proof works

1. Group a symmetric array of quartic polynomials by the field product of its indices. Two Parseval identities give the correction as a difference of norms.
2. Use explicit states and restriction along subfields for degrees divisible by four and for degree six.
3. For all remaining degrees, construct pure states from two cyclic groups of orders $q-1$ and $q+1$. Their Fourier transforms sample complementary trace classes. An exact second moment is incompatible with nonnegative weights on both groups. An exceptional cubic character requires a separate estimate.

The result concerns the finite-field spread. It rules out one proposed extension of a four-dimensional entropy argument. It gives no exact high-dimensional entropy minimum. If all commuting Pauli pairs are included, a different, always nonnegative identity holds in [AllPairs.lean](Proof/Spread/AllPairs.lean).

The main statements are [`Spread.NT.classify` and `Spread.NT.no_squares`](Proof/Spread/Threshold.lean). The companion project `seven-bits-mubs` treats the four-dimensional entropy problem. The proof here is self-contained.

## Reproduce the results

Run the commands below from the project root. The first uses Python 3.11 or later and only the standard library. It checks the release hashes, checks consistency of the saved logs and runs the independent computations. Run without Python's optimization flag.

~~~bash
python3 Verification/check_all.py
~~~

For a new formal verification, install [elan](https://github.com/leanprover/elan) and Git. The first download requires internet access. Lean and Mathlib are pinned to v4.36.0. Use a separate project directory for each paper.

~~~bash
cd Proof
export LEAN_NUM_THREADS=2
lake exe cache get
lake build
lake env lean Audit.lean
bash replay.sh
~~~

The release includes a [build log](Verification/clean_build.log), an [audit of 24 declarations](Verification/clean_audit.log) and a [kernel replay log for 85 local modules](Verification/clean_replay.log). The proof does not call the verification scripts.

To build the PDF from the root, use TeX Live with mathpazo, microtype and the usual AMS packages.

~~~bash
mkdir -p build
for pass in 1 2 3; do
  pdflatex -halt-on-error -output-directory=build Manuscript/paper.tex
done
~~~

## Attribution and reuse

This is an AI-assisted preprint, released for independent review. OpenAI Codex assisted with literature searches, proof development, writing, formalization and verification scripts. No individual authorship or institutional affiliation is asserted. A Lean check applies to the stated formal theorems. The interpretation of the statements, exposition and assessment of prior work remain open to scrutiny.

Please cite *The Sign of the Pauli Spread Correction in Binary Dimension* and identify the version of `pauli-spread-sign` by its repository commit or archive checksum. Code, including Lean, Python and build configuration, is under the [MIT License](LICENSE). Manuscripts, their sources and figures, original research data and prose are under [CC BY 4.0](LICENSES/CC-BY-4.0.txt) to the extent rights are held by the contributors. Credit the project by title and link to the source. Third-party works and dependencies retain their own terms.
