# TensorRanksII — Lean 4 companion record

Lean 4 / Mathlib formalization of the finite-field core of Sections 1–3 of the paper

> Tejasvi Singh Tomar, *Higher-Order Slice-Rank Stability, Weighted G-Stable Rank Rounding,
> Non-Commutative Rank, and Complete Classification of Geometric Rank ≤ 3 Tensors* (2026).
> Zenodo `10.5281/zenodo.25449562` (concept `10.5281/zenodo.25449561`), aiXiv `2612.07817`,
> Hexagon `2612.04849`.

References of the form "line N" point to lines of the paper's LaTeX source `main.tex`.

**Numbering.** This record uses the published numbering of the paper: Theorem 1.1 (weighted rounding), Corollary 1.2 (asymmetric descent) and Theorem 1.3 (order-`d` cyclic-arc simplex tensors). The Lean module and declaration names (`Theorem12.lean`, `Cor13.lean`, `Cor13bInfra.lean`, `Cor13b.lean`, `cor13_part1`, `cor13_part2`, …), the docstrings inside the Lean sources, and the audit reports in `audits/` use an earlier numbering in which the order-`d` theorem (published Theorem 1.3) was called Theorem 1.2 and the asymmetric-descent corollary (published Corollary 1.2) was called Corollary 1.3; the Lean sources are kept byte-identical to the audited build.

License: Apache-2.0 (see `LICENSE`).

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 17 library modules (`lean/TensorRanksII/*.lean`) + 1 check module (`lean/TensorRanksIICheck/AxTensorRanksII.lean`) |
| Build | clean from-scratch build into an empty olean directory: 18/18 modules compiled, 0 errors, 0 warnings (`build_final/`) |
| Axioms | every checked declaration depends only on `[propext, Classical.choice, Quot.sound]` (see `VERIFICATION.md`) |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | independent statement-faithfulness audit of each milestone, with responses (`audits/`) |

## Building

The recorded build compiled each file directly with `lean` (single-threaded, options
`-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`) against a prebuilt Mathlib at
the commit above, in dependency order:

1. `Defs`
2. `ArcTensor`, `Weighted`
3. `ArcCount`, `ArcCover`
4. `OrderD`, then `OrderDCount`, `Prop22`, `OrderDFF`, `Theorem12`
5. `OrderDGen`, `Asym`, then `Thm11Sharp`, `Cor13`, `DSum`, `Cor13bInfra`, `Cor13b`
6. `TensorRanksIICheck/AxTensorRanksII` (prints the axioms of every headline declaration)

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the
recorded build did not go through Lake.

## What is formalized

"Named hypothesis" means a cited published result taken as an explicit premise of the theorems
that use it (see the next section). Everything else is proved outright.

### Foundations (`Defs.lean`)
- Order-`d` tensors `TensorD F J`, slice rank (mode-sorted slice decompositions), base change, zero
  sets and analytic rank contracting a chosen mode (lines 85–87).
- Lovett's inequality `AR_F(T) ≤ SR_F(T)` for every `d ≥ 2` over every finite field, proved from
  scratch: `analyticRank_le_sliceRank`.

### Section 2: order-`d` cyclic-arc simplex tensors
- Cyclic-arc forms and tensors for a general monomial family (`ArcTensor.lean`); the order-`d`
  family (A) ⊔ (B) ⊔ (C) with general caps (`OrderD.lean`).
- Lemma 2.1 (both parts, general form): `arcTensor_sliceRank_le`, `arcTensor_baseChange_sliceRank_le`,
  `simplexD_sliceRank_le`, `simplexD_baseChange_sliceRank_le`.
- Proposition 2.2 (zero-set count, general caps and the constant `C_{d,n}`):
  `od_card_formZeroSet_le`, `prop_order_d_count`, `prop_order_d_count_tensor`.
- Theorem 1.3(1)–(2) over finite fields (`OrderDFF.lean`, `OrderDGen.lean`, `Theorem12.lean`):
  - `SR_{F_q}(T_{n,d}) = dn(dn+1)` for every degree-`dn` extension `K/F_q`, every `σ ∈ Gal(K/F_q)` and
    every basis, with no named hypotheses: `simplexGen_sliceRank_exact`;
  - `AR_{F_{q^m}}(T_{n,d}) ≥ dn(dn+1) − log C_{d,n}/(m log q)` for `gcd(m, dn) = 1` (also at `m = 1`) and the
    limit superior: `simplexGen_AR_coprime`, `simplexDFF_AR_ge_base`, `simplexDFF_AR_le`, `simplexDFF_AR_limsup`;
  - `SR_{F̄_q}(T_{n,d}) ≤ dn(2n+1)` (no hypotheses) and `≥ 2n(dn+1)` (Derksen descent):
    `simplexGen_sliceRank_algClosed_le`, `simplexGen_sliceRank_algClosed_ge`;
  - `c_d(F_q) = d/2` for all `d ≥ 2` (lower half without hypotheses, upper half from Derksen descent):
    `cd_lower`, `cd_upper`, `cd_eq_half`; `sup AR_{F_q}/SR_{F̄_q} = d/2` for `d ≥ 3`: `sup_AR_SR_eq_half`;
  - for every rank function with the cited properties of geometric rank: `1 ≤ GR(T_{n,d}) ≤ dn(2n+1)`,
    the amplitude bound `(dn(dn+1) − GR)/GR ≥ (d−2)n/(2n+1)`, and `d/2 ≤ C_d(q) ≤ d − 1`:
    `simplexDFF_GR_bounds`, `simplexDFF_amplitude`, `Cdq_lower`, `Cdq_upper`.

### Section 3: weighted `G`-stable rank rounding and asymmetric descent
- `C(α) = max(max_r 1/α_r, (1/2) ∑_r 1/α_r)`: `Calpha` (line 102); the `∏_r GL` action and invariance of
  slice rank: `glActD`, `sliceRank_glActD_eq`.
- Theorem 1.1(1) over every perfect field, `SR_F(T) ≤ C(α)·rk^α_{G,F}(T)`: `thm11_part1`. Case 1
  (`sliceRank_le_case1`) uses joint mixability through a probability measure on `ℝ^d`; Case 2
  (`sliceRank_le_case2`) uses an explicit one-parameter family and no hypothesis.
- Theorem 1.1(2) over every finite field, `sup_{T ≠ 0} SR_F(T)/rk^α_{G,F}(T) = C(α)`: `thm11_part2`. It
  uses the rank-one tensor, or the asymmetric cyclic-arc tensors `T^{(p,q₀)}` (`Asym.lean`:
  `SR_{F_q} = L₀(L₀+1)` with no hypotheses). The `F̄`-cover of Lemma 2.1(1) becomes an explicit
  change of basis (`ArcCover.lean`: `rkG_arcTensor_le`, Dedekind independence `embMat_det_ne_zero`).
- Corollary 1.2(1) over every perfect field, `d ≥ 2`: `SR_F(T) ≤ ⌊Φ_d(s)⌋` for every tensor with an
  `F̄`-slice decomposition using `s_r` slices in mode `r`: `cor13_part1`.
- Corollary 1.2(2) over every finite field, `d ≥ 2`, with no named hypotheses: for every direction
  `v ≠ 0` and `ε > 0`, there is a nonzero tensor with `F̄`-slice counts `s` within `ε` of the direction of
  `v` and `SR_F(T) > (1 − ε) Φ_d(s)`: `cor13_part2` (`DSum.lean`: direct sums and identity tensors;
  `Cor13bInfra.lean`, `Cor13b.lean`).

## Named hypotheses

These enter only as explicit premises (`def … : Prop` or `structure`), never as axioms.

| Name | File | Statement | Source | Used by |
|---|---|---|---|---|
| `H_WW16_jointMix d` | `Weighted.lean` | for `a ∈ ℝ_{>0}^d` with `2a_r ≤ ∑_s a_s` for all `r`, there is a probability measure on `ℝ^d` whose marginals are uniform on `[0, a_r]`, carried by `∑_r x_r = (∑_r a_r)/2` | B. Wang and R. Wang, *Joint mixability*, Math. Oper. Res. 41(3) (2016) 808–826, Theorem 3.1 (line 343) | Case 1 of Theorem 1.1(1), hence Theorem 1.1 and Corollary 1.2(1) |
| `H_Derksen_BaseChangeD DF Dbar` | `ArcCover.lean` | `rk^α_{G,F}(T) = rk^α_{G,F̄}(T_{F̄})` over a perfect field (only `≤` is used) | H. Derksen, *The G-stable rank for tensors and the cap set problem*, Algebra Number Theory 16(5) (2022) 1071–1097, Theorems 2.4, 2.5, 4.4 and Corollary 4.2 (line 332; used at line 371) | Theorem 1.1(2), Corollary 1.2(1) |
| `H_Derksen_descent F d` | `Theorem12.lean` | `2·SR_F(T) ≤ d·SR_{F̄}(T)` for `d ≥ 2` | Derksen 2022, Theorem 2.5, Corollary 3.7, Proposition 4.9 (lines 89, 313) | upper halves in Theorem 1.3(1)–(2) |
| `GeomRankD F d` | `Theorem12.lean` | a rank function with `GR(T) ≥ 1` for `T ≠ 0` and `GR(T) ≤ SR_{F̄}(T)` | S. Kopparty, G. Moshkovitz and J. Zuiddam, *Geometric rank of tensors and subrank of matrix multiplication*, Discrete Anal. 2023:1, Theorem 4.1 (lines 86, 89) | the `GR` statements of Theorem 1.3(2) |
| `H_BailyLampert F d G` | `Theorem12.lean` | `AR_{F_q}(T) ≤ (d−1)·GR(T)` | B. Baily and A. Lampert, *Strength is bounded linearly by Birch rank*, arXiv:2410.00248v3 (2025), Theorem 2.5(2) (lines 89, 315) | `C_d(q) ≤ d − 1` only |

The weighted `G`-stable rank itself enters through the interface `DerksenGStableRankD F d` (in
`Weighted.lean`), which specifies `rk^α_{G,F}` by Derksen's linear-programming formula
`rk^α_{G,F}(T) = inf_{g ∈ G(F)} LP_α(supp(g·T))` ([Der22, Theorems 2.4, 2.5, 4.4 and Corollary 4.2],
line 332). This is not an assumption: the interface is inhabited for every `d ≥ 1`
(`DerksenGStableRankD.lp`) and determines `rk^α_G` uniquely for `α > 0` (`DerksenGStableRankD.rkG_eq_sInf`).
What is cited, and not formalized, is Derksen's theorem identifying this LP infimum with his `G`-stable
rank.

## Not formalized

- The number-field and integral parts of Theorems 1.1(2) and 1.3 and of Corollary 1.2(2)
  (Dirichlet/Minkowski/Chebotarev); Theorem 1.3(3); the Lang–Weil identification
  `liminf_m AR_{F_{q^m}}(T) = GR(T)`.
- Sections 4–6 (non-commutative rank, geometric rank ≤ 3, higher formats).

## Acknowledgement

Generative AI tools were used to write code, run analyses and draft text; the author directed the
work and takes full responsibility for its content. The audit reports in `audits/` are independent
readings of the Lean sources against the paper by AI agents that did not write the code.

## Layout

```
LICENSE                 Apache-2.0
README.md               this file
REPORT.md               build and audit record
SHA256SUMS              SHA-256 of every other file
VERIFICATION.md         verification summary (build, axioms, forbidden tokens, source hashes, redaction scan)
lean/                   lean-toolchain, lakefile.toml, LICENSE, TensorRanksII/*.lean, TensorRanksIICheck/*.lean
build_final/            RESULTS.txt (source hashes, per-module exit codes) and per-module compiler output
audits/                 independent audit reports and responses
```
