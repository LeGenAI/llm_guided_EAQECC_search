# Verification

This page lists the verification records of the paper *Researcher-in-the-Loop Evolutionary Discovery of
Entanglement-Assisted Quantum Code Families* ([arXiv:2610.41183](https://arxiv.org/abs/2610.41183)). The records
themselves are in the folders linked below.

## Lean: Theorem 1 and Lemma 2

The Lean project is [`formal/eaqecc/`](formal/eaqecc/README.md), with Lean `v4.29.0-rc6` and Mathlib
`1ea3462986d06c85c98fb18c10082274043405e4`. Its README explains how to rebuild it.

| check | date | result | record |
|---|---|---|---|
| Linux Comparator, Theorem 1 | 2026-10-30 | PASS (`Your solution is okay!`, [line 63](formal/eaqecc/verification/linux-2026-10-30/Theorem1-comparator.log#L63)) | [`linux-2026-10-30/`](formal/eaqecc/verification/linux-2026-10-30/README.md) |
| Linux Comparator, Lemma 2 | 2026-10-30 | PASS (`Your solution is okay!`, [line 59](formal/eaqecc/verification/linux-2026-10-30/Lemma2-comparator.log#L59)) | [`linux-2026-10-30/`](formal/eaqecc/verification/linux-2026-10-30/README.md) |
| Kernel build, macOS arm64 | 2026-10-30 | PASS, 7 modules | [`kernel-build-macos.json`](formal/eaqecc/verification/kernel-build-macos.json) |

The Comparator checks that each proved statement coincides with the statement-only Challenge file and that its proof,
replayed in the Lean kernel, uses only the permitted axioms. The theorems use only `propext`, `Classical.choice` and
`Quot.sound`. The only `sorry` are the two statements of the Challenge files, which `lake build` does not build.

## Nonexistence results: SAT and DRAT

[`artifacts/refutations/registry.json`](artifacts/refutations/registry.json) lists the ten nonexistence results. In
the fresh check of 2026-09-21, all ten CNF files were UNSAT and all ten proofs passed `drat-trim`
([record](artifacts/refutations/verification/2026-09-21/README.md)). The
[external verification guide](docs/EXTERNAL_VERIFICATION.md) explains how to install the solvers and repeat the
check.

## All results of the paper

[`docs/RESULTS_AND_EVIDENCE.md`](docs/RESULTS_AND_EVIDENCE.md) maps each result of the paper to its evidence, and
[`docs/VALIDATION.md`](docs/VALIDATION.md) records the validation of the public tree on 2026-09-22.
