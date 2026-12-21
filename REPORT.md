# TensorRanksII — build and audit record

**Numbering.** This record uses the published numbering of the paper: Theorem 1.1 (weighted rounding), Corollary 1.2 (asymmetric descent) and Theorem 1.3 (order-`d` cyclic-arc simplex tensors). The Lean module and declaration names (`Theorem12.lean`, `Cor13.lean`, `Cor13bInfra.lean`, `Cor13b.lean`, `cor13_part1`, `cor13_part2`, …), the docstrings inside the Lean sources, and the audit reports in `audits/` use an earlier numbering in which the order-`d` theorem (published Theorem 1.3) was called Theorem 1.2 and the asymmetric-descent corollary (published Corollary 1.2) was called Corollary 1.3; the Lean sources are kept byte-identical to the audited build.

## Final build (`build_final/`)

Clean from-scratch build into an empty olean directory, Lean `v4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, one thread per module, options
`-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`.

| Module | Lines | Result | Compiler output | Source SHA-256 (first 16) |
|---|---:|---|---|---|
| `TensorRanksII/Defs.lean` | 628 | rc=0 | empty | `8cad5f2a709f39bf` |
| `TensorRanksII/ArcTensor.lean` | 412 | rc=0 | empty | `3943e817ee93e721` |
| `TensorRanksII/Weighted.lean` | 558 | rc=0 | empty | `ab9aabfa390aa0ef` |
| `TensorRanksII/ArcCount.lean` | 389 | rc=0 | empty | `48adfb86fa04c4c7` |
| `TensorRanksII/ArcCover.lean` | 438 | rc=0 | empty | `dc8d15627b9aa79d` |
| `TensorRanksII/OrderD.lean` | 144 | rc=0 | empty | `9cf844708f9a021b` |
| `TensorRanksII/OrderDCount.lean` | 638 | rc=0 | empty | `a381c826033b3775` |
| `TensorRanksII/Prop22.lean` | 259 | rc=0 | empty | `a08a2e324fa7688a` |
| `TensorRanksII/OrderDFF.lean` | 476 | rc=0 | empty | `31f658fd85e9c987` |
| `TensorRanksII/Theorem12.lean` | 586 | rc=0 | empty | `c7c4fdc879773a2f` |
| `TensorRanksII/OrderDGen.lean` | 226 | rc=0 | empty | `af7181e3805adaf7` |
| `TensorRanksII/Asym.lean` | 237 | rc=0 | empty | `c87092932ac816a1` |
| `TensorRanksII/Thm11Sharp.lean` | 368 | rc=0 | empty | `48c09e44af552981` |
| `TensorRanksII/Cor13.lean` | 329 | rc=0 | empty | `d8492e8e3186ec66` |
| `TensorRanksII/DSum.lean` | 483 | rc=0 | empty | `668cbed6552b6cf3` |
| `TensorRanksII/Cor13bInfra.lean` | 243 | rc=0 | empty | `6138b53440e3f3d8` |
| `TensorRanksII/Cor13b.lean` | 885 | rc=0 | empty | `5344213cd5a6cdde` |
| `TensorRanksIICheck/AxTensorRanksII.lean` | 160 | rc=0 | 97 axiom lines | `86f808c06b18828e` |

Total: 7,459 lines. "Compiler output empty" means no errors and no warnings (linters at their defaults).
The full hashes are in `build_final/RESULTS.txt`; they equal the hashes of the files under `lean/`
(see `SHA256SUMS` and `VERIFICATION.md`).

## Axioms

`TensorRanksIICheck/AxTensorRanksII.lean` runs `#print axioms` on 97 declarations covering every headline
result. Every one reports exactly `[propext, Classical.choice, Quot.sound]`
(`build_final/TensorRanksIICheck_AxTensorRanksII.out`). No file contains `sorry`, `admit`, an `axiom`
declaration, `native_decide`, `unsafe`, `implemented_by`, `extern` or `opaque`, and no file raises
`maxHeartbeats`.

## Named hypotheses

Cited results that are not formalized enter as explicit hypotheses (`def … : Prop` or `structure`) of
the theorems that use them; see the table in `README.md`:

- **Wang–Wang joint mixability** `H_WW16_jointMix` (B. Wang and R. Wang, *Joint mixability*, Math. Oper.
  Res. 41(3) (2016) 808–826, Theorem 3.1): used only in Case 1 of Theorem 1.1(1) (`sliceRank_le_case1`).
  Case 2 (`sliceRank_le_case2`) is proved with an explicit one-parameter family.
- **Derksen** (H. Derksen, *The G-stable rank for tensors and the cap set problem*, Algebra Number Theory
  16(5) (2022) 1071–1097): base-field invariance `H_Derksen_BaseChangeD` (Theorem 1.1(2), Corollary 1.2(1))
  and the descent inequality `H_Derksen_descent` (upper halves of Theorem 1.3(1)–(2)). The weighted
  `G`-stable rank enters through the interface `DerksenGStableRankD`, specified by Derksen's
  linear-programming formula; the interface is inhabited (`DerksenGStableRankD.lp`) and unique for `α > 0`
  (`DerksenGStableRankD.rkG_eq_sInf`).
- **Kopparty–Moshkovitz–Zuiddam** (`GeomRankD`) and **Baily–Lampert** (`H_BailyLampert`): only the
  geometric-rank statements of Theorem 1.3(2).

Theorem 1.3(1) (`SR_{F_q}(T_{n,d}) = dn(dn+1)`), Proposition 2.2, Lemma 2.1, the asymmetric family
(`SR_{F_q} = L₀(L₀+1)`) and Corollary 1.2(2) use no named hypotheses.

## Audits (`audits/`)

Each milestone was audited for statement faithfulness against `main.tex` by an independent reviewer
that had not written the code; responses list the fixes, all included in the final build.

| Report | Scope | Verdict |
|---|---|---|
| `AUDIT_T15_M1_1.md` | Defs … Theorem12 (Lemma 2.1, Proposition 2.2, Theorem 1.3(1)–(2) over `F_q`) | 24 faithful, 3 weaker; 0 must-fix, 2 should-fix (both fixed: `OrderDGen.lean` for every `σ` and basis; `2 ≤ d` guard on Derksen descent) |
| `AUDIT_T15_M2_1.md` | Weighted, ArcCover, Asym, Thm11Sharp, Cor13 (Theorem 1.1, Corollary 1.2(1)) | 9 faithful, 3 harmless generalizations; 0 must-fix, 1 should-fix (fixed: inhabitant and uniqueness of the Derksen LP interface) |
| `AUDIT_T15_M2b_1.md` | DSum, Cor13bInfra, Cor13b (Corollary 1.2(2) over `F_q`) | 12 faithful, 3 harmless generalizations; 0 must-fix, 0 should-fix, 7 nits (docstrings, fixed) |

Responses: `AUDIT_T15_M1_1_RESPONSE.md`, `AUDIT_T15_M2_1_RESPONSE.md`, `AUDIT_T15_M2b_1_RESPONSE.md`.

## Release copy

In this copy, `audits/*.md` and `build_final/` were redacted: absolute paths became package-relative,
and the build host name and internal build identifiers were removed. The Lean sources are byte-identical
to the compiled files whose hashes are recorded in `build_final/RESULTS.txt`. See `VERIFICATION.md`.
