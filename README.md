# Primitive solutions of V⁴ + pY² = Z⁵ with even Z for p = 31, 71

[Read the paper on Hexagon](https://hexagonmath.org/2612.06144) (hexagon:2612.06144).

OpenAI’s GPT models developed the mathematical proof, wrote the paper
and produced the Lean formalization and both verification programs.
Xan Morice-Atkinson prompted the models, asked follow-up questions
and coordinated the submission.

For positive integers V, Y and Z with gcd(V, pY) = 1 and Z even, the
following list is complete.

| p | V | Y | Z |
|---:|---:|---:|---:|
| 31 | 1 | 1 | 2 |
| 71 | 44059 | 1107503003 | 9810 |

[Theorem 1](Quintic.lean) is `Beal.Quintic.quintic_classification`.
It states both directions in natural number arithmetic. The proof has no
search bound and makes no claim for odd Z.

## Check the proof

Install [elan](https://github.com/leanprover/elan) and Git. From the
repository root, use the supplied Lean 4.36.0 toolchain and Lake manifest.

```sh
lake exe cache get
lake build Quintic
```

The first command downloads the Mathlib cache. The build checks all
certificates in Lean. Its dependencies include
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
and Michael Stoll’s
[EllipticCurves](https://github.com/MichaelStollBayreuth/EllipticCurves/tree/2164fb57f067b75cd515029cddb2be50fd059983).
Python and PARI are unnecessary for the proof.

For an additional check, run the following command in the same directory.

```sh
bash checks/verify.sh
```

This builds the proof and checks an [independent statement](checks/Statement.lean)
that imports only Lean’s `Init`. It expresses coprimality and parity using
`Nat.gcd` and the remainder modulo two. [Audit.lean](checks/Audit.lean)
derives this statement from the classification. Both declarations should
report only `propext`, `Classical.choice` and `Quot.sound`.

[Replay.lean](checks/Replay.lean) traverses the proof dependencies, rejects
unexpected axioms and unsafe or partial dependencies, and rechecks those
declarations in an empty environment using the installed Lean kernel.
The replay driver runs separately from the proof. Success ends with
`Replayed audit successfully in empty kernel environment`.

## Guide to the argument

1. [Orientation](Quintic/Orientation.lean) gives the rational parametrisation.
   [Reduction](Quintic/Reduction.lean) recovers the triples once the slope
   is known.
2. [ClassChecker](Quintic/ClassChecker.lean) verifies the class number
   certificates for [31](Quintic/Class31.lean) and [71](Quintic/Class71.lean).
   [Masks](Quintic/Masks.lean), [Sieve](Quintic/Sieve.lean) and
   [Forms](Quintic/Forms.lean) isolate the unit class in each field.
3. [Curves](Quintic/Curves.lean) constructs the elliptic curve point.
   [Image](Quintic/Image.lean) bounds the two square-class images by 4
   and 8. [Rank](Quintic/Rank.lean) deduces the rank bound of 3 using
   Stoll’s descent formula.
4. [Points](Quintic/Points.lean) supplies three global points per curve.
   [Formal](Quintic/Formal.lean) and [Components](Quintic/Components.lean)
   construct the logarithms. [Secant](Quintic/Secant.lean) compares each
   candidate with the first point locally.
5. [Residues](Quintic/Residues.lean) and [Pack](Quintic/Pack.lean) use
   the minors to exclude all other slopes. [Quintic.lean](Quintic.lean)
   combines the two cases.

## Reproduce the paper’s calculations

With [uv](https://docs.astral.sh/uv/) and Python 3.12 or later, run both
programs with assertions enabled. They specify cypari2 2.2.4 and were
tested with PARI 2.17.2. PARI’s choice of basis and units can affect
the literal tables.

```sh
uv run scripts/check_quintic_tables.py
uv run scripts/verify_quintic_paper.py
```

The first program starts from the printed data. It computes dyadic
squares, uses reciprocity for Hilbert symbols and integrates a Taylor
expansion of the differential. The second reconstructs the field data,
performs the local tests, computes logarithms by affine addition and
compares the coefficients, points and residues with the Lean sources.
The programs share PARI for number field arithmetic.

| Check | 31 | 71 |
|---|---:|---:|
| Unit mask | 24 | 23 |
| Z modulo 8 | 2 | 2 |
| Logarithm minor modulo p | 12 | 53 |
| Surviving increments modulo p | 0, 3 | 0 |
| Unique slope after lifting | −1 | −373/409 |

## Attribution and citation

Astra, ChatGPT and Codex carried out the literature search, computations
and review. Codex wrote the Lean proof and both Python programs.
The [archived release](https://doi.org/10.5281/zenodo.25329515) lists
Xan Morice-Atkinson, the human submitter, in its citation metadata.

The proof and verification programs are available under the
[MIT license](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.
