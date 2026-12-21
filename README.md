# TensorRanksII — Lean 4 companion record (version 2)

Lean 4 / Mathlib formalization of the finite-field core of Sections 1–3 and of Section 4
(Theorem 1.4) of the paper

> Tejasvi Singh Tomar, *Higher-Order Slice-Rank Stability, Weighted G-Stable Rank Rounding,
> Non-Commutative Rank, and Complete Classification of Geometric Rank ≤ 3 Tensors* (2026).
> Zenodo `10.5281/zenodo.25449562` (concept `10.5281/zenodo.25449561`), aiXiv `2612.07817`,
> Hexagon `2612.04849`.

References of the form "line N" point to lines of the paper's LaTeX source `main.tex`.

**Version 2** adds Section 4 (non-commutative rank of bounded-rank matrix spaces): all three parts of
Theorem 1.4 and Lemma 4.2, plus the tightness of Theorem 1.4(2) for `r = 0, 1, 2, 3, 4`. The 17 library
modules and the check module of version 1 are unchanged, byte for byte (`Defs.lean` is shared).

**Numbering.** This record uses the published numbering of the paper: Theorem 1.1 (weighted rounding), Corollary 1.2 (asymmetric descent), Theorem 1.3 (order-`d` cyclic-arc simplex tensors) and Theorem 1.4 (non-commutative rank). The Section 4 modules (`Ncrk*.lean`) and their audits use this published numbering. The version 1 module and declaration names (`Theorem12.lean`, `Cor13.lean`, `Cor13bInfra.lean`, `Cor13b.lean`, `cor13_part1`, `cor13_part2`, …), the docstrings inside those sources, and the `AUDIT_T15_*` reports use an earlier numbering in which the order-`d` theorem (published Theorem 1.3) was called Theorem 1.2 and the asymmetric-descent corollary (published Corollary 1.2) was called Corollary 1.3; those sources are kept byte-identical to the audited build.

License: Apache-2.0 (see `LICENSE`).

## Status

| | |
|---|---|
| Toolchain | Lean `v4.35.0` (`lean/lean-toolchain`) |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Modules | 31 library modules (`lean/TensorRanksII/*.lean`: 17 for Sections 1–3, 14 `Ncrk*` for Section 4) + 3 check modules (`lean/TensorRanksIICheck/`: `AxTensorRanksII`, `AxNcrk`, `AllModules`) |
| Build | clean from-scratch build into an empty olean directory: 34/34 modules compiled, 0 errors, 0 warnings (`build_final/`) |
| Axioms | every checked declaration depends only on `[propext, Classical.choice, Quot.sound]` or a subset of it (see `VERIFICATION.md`) |
| Forbidden constructs | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `unsafe`, `implemented_by`, `extern`, `opaque` |
| Review | independent statement-faithfulness audit of each milestone, with responses (`audits/`) |

## Building

The recorded build compiled each file directly with `lean` (single-threaded, options
`-DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false`) against a prebuilt Mathlib at
the commit above, in dependency order (at most four files at a time):

1. `Defs`, `NcrkDefs`
2. `ArcTensor`, `Weighted`, `NcrkG`, `NcrkTransport`
3. `ArcCount`, `ArcCover`, `NcrkBlock`; then `OrderD`, `NcrkRec`; then `OrderDCount`, `NcrkPopcount`
4. `Prop22`, `NcrkRank2`, `NcrkDescent`; then `OrderDFF`, `NcrkRank2Prim`, `NcrkLem42`; then
   `Theorem12`, `NcrkRank2Struct`
5. `OrderDGen`, `Asym`, `NcrkGBound`; then `Thm11Sharp`, `NcrkTight`, `NcrkSlice`
6. `Cor13`, `TensorRanksIICheck/AxNcrk`; then `DSum`, `Cor13bInfra`, `Cor13b`
7. `TensorRanksIICheck/AxTensorRanksII`, `TensorRanksIICheck/AllModules` (imports all 31 library
   modules together, so that the build checks that they coexist without name clashes)

`lean/lakefile.toml` is provided for convenience (`lake exe cache get && lake build`), but the
recorded build did not go through Lake.

## What is formalized

"Named hypothesis" means a cited published result taken as an explicit premise of the theorems
that use it (see the section after next). Everything else is proved outright. Section 4 uses no named
hypotheses.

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

### Section 4: non-commutative rank of bounded-rank matrix spaces (version 2)
Every statement below holds in every characteristic (finite fields and `q = 2` included) and uses no
named hypothesis.
- **Definitions** (`NcrkDefs.lean`, line 174): `crk L` (maximum rank in a matrix space
  `L ⊆ Mat_{m × n}(K)`), compressions `IsCompression L U Y` (`A(U) ⊆ Y` for all `A ∈ L`; the paper's
  `(p, q)`-compression with `p = dim Y`, `q = codim U`, `Y = W^⊥`), and `ncrk L`, *defined* as the minimal
  compression size `dim Y + codim U`. This is the quantity line 174 calls `ncrk`; its identification with
  the non-commutative rank is Fortin–Reutenauer's theorem [FR04, Theorem 1], which is not formalized.
  For `L ⊆ Mat(F)`, `L ⊗_F F̄` is modelled as the `F̄`-span of the entrywise image of `L` (`scalarExt`,
  `NcrkPopcount.lean`), with `F̄ = AlgebraicClosure F`.
- **Theorem 1.4(1)**, `ncrk(L ⊗ F̄) ≤ 2r − s₂(r)` with `r = crk(L ⊗ F̄)`, for every field `F`:
  `ncrk_scalarExt_algClosure_le` (and `ncrk_scalarExt_le` for any infinite extension). Proof as in
  lines 460–480: rank normal form (`NcrkTransport.lean`), the block lemma `S ≡ 0`, `RQ = 0`
  (`NcrkBlock.lean`, via a Schur complement and polynomial constant terms), `r_Q + r_R ≤ r` and the
  recursion `ncrk L ≤ r + ncrk Q(L)`, `ncrk L ≤ r + ncrk R(L)` (`NcrkRec.lean`).
- **Theorem 1.4(2)**, `ncrk(L ⊗ F̄) ≤ g(r)` with `g(0) = 0`, `g(4) = 6`, `g(r) = r + g(⌊r/2⌋)`, its closed
  form `2r − s₂(r) − 1_{∃ t ≥ 0, 4·2^t ≤ r < 5·2^t}`, and `ncrk ≤ 6` for `r = 4`, for every field `F`:
  `ncrk_scalarExt_algClosure_le_gfun`, `ncrk_scalarExt_algClosure_le_gfun_closed`,
  `ncrk_scalarExt_algClosure_le_six` (`NcrkG.lean`, `NcrkGBound.lean`). The rank-`≤ 2` input
  (Lemma `lem:rank2-class`, lines 409–448) is formalized as `rank2_structure` (`NcrkRank2*.lean`): for a
  space with `crk ≤ 2 < ncrk`, nonzero elements have rank 2, with at least 4 columns there is a common
  kernel vector, and there is an annihilating functional `ψ`. These are three consequences of case (4)
  (primitive `Alt₃`) of the lemma, not the four-type classification itself. In the `r = 4` step (line 482)
  the paper's Grassmannian "sweep" is replaced by this functional and the fact that a space over an
  infinite field is not a union of three proper subspaces.
- **Tightness of Theorem 1.4(2) for `r = 0, 1, 2, 3, 4`** (line 184): for every field `F` there is
  `L ⊆ Mat(F)` with `crk(L ⊗ F̄) = r` and `ncrk(L ⊗ F̄) = g(r) = 0, 1, 3, 4, 6`: `ncrk_tight_scalarExt`
  (`NcrkTight.lean`; witnesses `0`, `E₁₁`, `Alt₃`, `Alt₃ ⊕ E₁₁`, `Alt₃ ⊕ Alt₃` from line 486, via
  `crk Alt₃ = 2`, `ncrk Alt₃ = 3` and additivity of `crk` and `ncrk` under block-diagonal sums).
- **Lemma 4.2** (lines 452–458), over a perfect field `F`: an `F`-defined compression of `L` of size
  exactly `ncrk(L ⊗ F̄)`: `lem_ncrk_descent` (`NcrkLem42.lean`: submodularity, the greatest optimal
  first space `U*`, `Gal(F̄/F)`-invariance; `NcrkDescent.lean`: Galois descent of subspaces,
  `finrank_Fpts`, using Mathlib's infinite Galois theory).
- **Theorem 1.4(3)** (line 185), over a perfect field `F`: if `rank M(x) ≤ r` for every `x ∈ F̄^a`
  (equivalent to the paper's `max = r`, since `g` is monotone), then `SR_F(T) ≤ g(r) ≤ 2r − s₂(r)`:
  `sliceRank_le_gfun`, `sliceRank_le_gfun_le`; also `SR_F(T) ≤ ncrk(M(F^a) ⊗ F̄)`: `sliceRank_le_ncrk`
  (`NcrkSlice.lean`, with the slice rank of `Defs.lean`).
- The statements over an infinite field `K` with `crk` and compressions over `K` itself
  (`ncrk_le_two_mul_sub_popcount`, `ncrk_le_gfun`, `ncrk_le_gfun_closed`, `ncrk_le_six_of_crk_eq_four`,
  `ncrk_tight`) are `K`-rational variants; for algebraically closed `K` they are the paper's statements.

## Named hypotheses (Sections 2–3 only)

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
- In Section 4: the tightness of Theorem 1.4(2) at `r = 6` (the space `X(2, 5)` and its `30 × 30` blow-up,
  line 486); the identification of `ncrk` with the non-commutative rank [FR04]; the four-type statement
  of Lemma `lem:rank2-class` as such (only the consequences above).
- Sections 5–6 (geometric rank ≤ 3, higher formats).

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
