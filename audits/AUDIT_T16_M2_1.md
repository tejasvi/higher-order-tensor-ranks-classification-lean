> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T16 / Milestone 2: statement faithfulness of Theorem 1.4(2) (`ncrk(L) ≤ g(r)`, `r = 4 ⇒ ncrk ≤ 6`)

Auditor: independent and read-only. Nothing was built, run or modified; this report is the only file written.

**Scope.**
- In scope: Theorem 1.4(2) (the bound `ncrk ≤ g(r)`, the closed form, and the `r = 4` case), the function `g`, the consequences of Lemma `lem:rank2-class` that the proof uses, and the proof steps at lines 482 and 484.
- Out of scope: the tightness sentence (line 184), Part (1) (audited in `AUDIT_T16_M1_1.md`) and Part (3). For tightness I only checked that no docstring claims it is formalized.

**Paper.** `main.tex`:

| Item | Line(s) |
|---|---|
| crk, (p,q)-compression, ncrk | 174 |
| Theorem 1.4 (`thm:ncrk-popcount`) | 176–187 |
| Part (2): `r = 4` and `g` | 180 |
| Part (2): closed form | 182 |
| Tightness sentence (out of scope) | 184 |
| `lem:rank2-class` | 409–421 (statement), 423–448 (proof) |
| ... Type (1,1) step, "Symmetrically dim W_R ≠ 1" | 433 |
| ... primitive case: `dim W_Q = dim W_R = 2`, `rank Q ≤ 1` | 435 |
| ... `r(B) = (q₂, −q₁)` | 437 |
| ... `t⁰` identity | 439–442 |
| ... `P(C)` scalar, `B₁`/`B₂` relations | 443–445 |
| Proof of Part (2): `r = 4` | 482 |
| Proof of Part (2): `g`, monotonicity, induction | 484 |

**Lean.** Files under `lean/`, with SHA-256 prefixes taken at 01:24Z after reading:

| File | SHA-256 prefix |
|---|---|
| `TensorRanksII/NcrkG.lean` | `c111c794` |
| `TensorRanksII/NcrkRank2.lean` | `ea8ea2c4` |
| `TensorRanksII/NcrkRank2Prim.lean` | `897fe5e6` |
| `TensorRanksII/NcrkRank2Struct.lean` | `eb3aeee2` |
| `TensorRanksII/NcrkGBound.lean` | `23f970ab` |
| `TensorRanksIICheck/AxNcrk.lean` | `c503af8a` |

For context I also read `NcrkDefs`, `NcrkRec` (`blkQ`, `blkR`, `block_core`, `crk_blkQ_add_crk_blkR`) and `NcrkPopcount`.

**Method.**
- I read all five new files line by line and checked every statement against the paper by hand.
- For the helper statements I re-derived the algebra on paper: polarization for `rv_formula`; coefficient matching for `P_structure`; the `3×3` determinant for `identity_I`.
- I checked satisfiability with an explicit `Alt₃` model.
- I diffed the `theorem`/`lemma` names of all ten modules against `AxNcrk.lean`.

## Summary verdict

**PASS. The statements are faithful. There are 0 MUST-FIX, 2 SHOULD-FIX and 5 NIT findings.**

**The headline theorems are Theorem 1.4(2) verbatim, for every field `F`.** This covers any characteristic and all finite fields, including `q = 2`, since `AlgebraicClosure F` is always infinite and no other hypothesis is assumed.
- `ncrk_scalarExt_algClosure_le_gfun` (`NcrkGBound.lean:179`) is the bound `ncrk ≤ g(r)`.
- `ncrk_scalarExt_algClosure_le_gfun_closed` (`:186`) is the closed form.
- `ncrk_scalarExt_algClosure_le_six` (`:195`) is the `r = 4` case.
- In all three, crk and compressions are over `F̄`, exactly as on line 174.

**`g`, the indicator and the closed form are exact.**
- `gfun` matches `g` exactly.
- `InFourFive r` is exactly `∃ t ≥ 0, 4·2^t ≤ r < 5·2^t`.
- `gfun_eq` is the closed form of line 182. Its ℕ-subtraction is exact: the indicator is 1 only when `r ≥ 4`, and then `2r − s₂(r) ≥ r ≥ 4`.

**The K-rational variants are correct and at least as strong** for `L ⊆ Mat(K)` with `K` infinite. Their docstrings say they are "K-rational".

**`r4_contra` and `ncrk_le_gfun_aux` state exactly what lines 482 and 484 need.**
- The module docstring accurately says that the Grassmannian "sweep" is replaced by the annihilating functional `ψ`.
- `ψ` is meaningful: `ψ = 0` cannot satisfy the statement, because `diag(I₂,0)` lies in the space.

**`rank2_structure` is correct.** Its three conclusions are true and their thresholds are right. It is not the four-type classification. Some docstrings describe it a little too strongly (S2).

**Coverage is complete:** all 110 `theorem`/`lemma` names of the ten modules appear in `AxNcrk.lean`, and nothing else does.

**What needs fixing is documentation only:** five wrong line references (S1), the description of `rank2_structure` (S2), and wording NITs.

## Findings

### S1. SHOULD-FIX: some `main.tex` line references in `NcrkRank2*.lean` are wrong for the final `main.tex`

These references are correct: 180, 182, 184, 409–448, 443–445, 482 and 484.

These are wrong:

| File:line | Cites | What is actually at that line | Should cite |
|---|---|---|---|
| `NcrkRank2.lean:16`, `:317` | 435 for Type (1,1) | `dim W_Q = dim W_R = 2`, `rank Q ≤ 1` | 433 |
| `NcrkRank2.lean:18`, `:410` | 435, "symmetrically" | the "Symmetrically" on 435 is `rank R ≤ 1`; "Symmetrically `dim W_R ≠ 1`" is on 433 | 433 |
| `NcrkRank2Prim.lean:13` | 441–447 for `r(B) = λ(−q₁,q₀)`, … | the `r(B)` derivation is on 437 | 437–447 |
| `NcrkRank2Prim.lean:33` (`rv_formula`) | 441 | the identity display | 437 |
| `NcrkRank2Prim.lean:204` (`identity_I`) | 443 | "Evaluating this identity…" | 439–442 |
| `NcrkRank2.lean:20`, `NcrkRank2Prim.lean:8,172`, `NcrkRank2Struct.lean:44` | 437–447 for the primitive case | the case starts at 435 (`rank Q, R ≤ 1`, support in the `3×3` block) | 435–447 (minor) |

**Fix:** replace the numbers as in the table.

### S2. SHOULD-FIX: say that `rank2_structure` proves three consequences of `lem:rank2-class`(4), not the `Alt₃` classification itself

**Statement** (`NcrkRank2Struct.lean:237-245`). For infinite `K`, `M ⊆ Mat_{p×q}(K)`, `crk M ≤ 2` and `¬ ncrk M ≤ 2`:
1. `∀ X ∈ M, X ≠ 0 → 2 ≤ rank X`;
2. `4 ≤ card q → ∃ z ≠ 0, ∀ X ∈ M, X z = 0`;
3. there is a `ψ : Mat → (K^p)^∨`, linear in `X`, with `ψ(X)(X x) = 0` for `X ∈ M`, such that every `z ∈ ⋃_{X₀∈M} im X₀` killed by all `ψ(X)` is 0.

**All three conclusions are true and are what line 482 uses.**
- For algebraically closed `K` they follow from case (4) of the lemma. That case has dimension 3, because line 482 shows that ≤ 2-dimensional subspaces of `Alt₃` have `ncrk ≤ 2`.
- Concretely: nonzero elements of `Alt₃` have rank 2; with `b ≥ 4` columns, columns `4..b` vanish after the change of basis; and `im X(u,s,t) = (s,t,−u)^⊥` gives `ψ`.
- The thresholds are right. With exactly 3 columns (`Alt₃` itself) there is no common kernel vector.
- The hypotheses are satisfiable: for `Alt₃` over infinite `K`, `ncrk_K ≥ ncrk_{K̄} = 3`.
- `ncrk` takes no junk values here, because `[Fintype p]` is assumed.

**Generalization.** For a general infinite `K`, with crk and ncrk both `K`-rational, the statement goes beyond the paper, whose lemma is stated over `k̄`. It is still true, since it is proved. This should be documented.

**The problem: three docstrings describe the result as the `Alt₃` classification.**
- `NcrkRank2Struct.lean:10-11` says `M` "is of primitive `Alt₃` type (`main.tex` Lemma `lem:rank2-class`, case (4); …)".
- `:141` (`rank2_structure_norm`) is headed "(`main.tex` Lemma `lem:rank2-class`)".
- `:234-235` (`rank2_structure`) says "(primitive `Alt₃` type, `main.tex` Lemma `lem:rank2-class` …)".

None of the following is formalized: the normal form `PMQ ⊆ Alt₃`, `dim M = 3`, `b, c ≥ 3`, or the other three types.

The docstrings never claim the four-type classification, and the `NcrkRank2.lean` module docstring is accurate ("the parts of the classification … used in Theorem 1.4(2)"). But a reader could cite `rank2_structure` as a formalization of Lemma 4.1(4).

**Fix:** reword `:10-12` along these lines: "By `lem:rank2-class` (not formalized), such an `M` is of primitive `Alt₃` type. We prove only the three consequences used at line 482, over any infinite `K` with `K`-rational `crk`/`ncrk` (the paper works over `k̄`)." In the docstrings at `:141` and `:234`, change "(Lemma `lem:rank2-class`)" to "(consequences of `lem:rank2-class`(4) used at line 482)".

### N1. NIT: the `gfun_values` docstring says "The tight values"
**Where:** `NcrkG.lean:136`.

**The problem.** The lemma only computes `g` at 0, 1, 2, 3, 4, 6. "Tight" could be read as saying that tightness (line 184, not formalized) is proved. No other docstring makes such a claim; the module docstring at `:12-13` correctly says just "the values".

**Fix:** "The values of `g` at `r = 0, 1, 2, 3, 4, 6` listed at `main.tex` line 184. Tightness itself is not formalized."

### N2. NIT: give `ncrk_le_gfun` the same note as Part (1)'s K-rational variant
**Where:** `NcrkGBound.lean:142-143`, and similarly `:157` and `:165`.

**What is already right.** They say "`K`-rational", "crk and compressions over `K` itself". The module docstring at `:21-22` points to the statement for arbitrary fields.

**Correctness.** For `L ⊆ Mat(K)` with `K` infinite, `ncrk_{K̄} ≤ ncrk_K ≤ g(crk_K) = g(crk_{K̄})`, so the variant is at least as strong as the paper. `[Infinite K]` is necessary and is not vacuous.

**Fix (consistency with `ncrk_le_two_mul_sub_popcount` after M1 S3):** add "For algebraically closed `K` this is Theorem 1.4(2) verbatim; for general infinite `K` it implies Theorem 1.4(2) for `L ⊆ Mat(K)` via `crk_K = crk_{K̄}`, `ncrk_{K̄} ≤ ncrk_K` (not formalized). The paper-faithful statement is `ncrk_scalarExt_algClosure_le_gfun`."

### N3. NIT: `ncrk_scalarExt_le_gfun` is a statement over `E` unless `E` is algebraically closed
**Where:** `NcrkGBound.lean:200`.

**The problem.** The docstring says "Theorem 1.4(2) for `L ⊗_F E` with any infinite extension field `E`". For `E` not algebraically closed, crk and compressions are over `E`, so this is the K-rational variant at `K = E`.

**Fix:** follow the Part (1) sibling: "(e.g. any algebraically closed `E ⊇ F`, giving independence of the choice of `F̄`; for general infinite `E` this is the `E`-rational variant)". Part (1)'s `ncrk_scalarExt_le` (`NcrkPopcount.lean:114`, outside M2) could say the same.

### N4. NIT: the `ψ` docstrings understate the statement ("some `im X₀`")
**Where:** `NcrkRank2Prim.lean:18-19,322-323`, `NcrkRank2Struct.lean:17-18`.

**The problem.** "The only vector in some `im B₀` killed by every `ψ(B)` is `0`" reads as if it were about one particular `B₀`. The statement actually quantifies over every `X₀ ∈ L` (`∀ z, (∃ X₀ ∈ L, ∃ x, X₀ x = z) → …`), which is stronger.

**Fix:** "every `z` lying in `im X₀` for some `X₀ ∈ L` and killed by all `ψ(X)`, `X ∈ L`, is `0`".

### N5. NIT: some statements carry `DecidableEq` instances they do not use
**Where:**
- `rank2_structure` (`NcrkRank2Struct.lean:237-238`) takes `[DecidableEq p] [DecidableEq q]`;
- `r4_contra` (`NcrkGBound.lean:37`) and `rank2_structure_norm` take `[DecidableEq m'] [DecidableEq n']`.

No term in these statements depends on them, so any instance (for example `Classical.decEq`) gives the same proposition. They are harmless.

**Fix (optional):** drop them and use `classical` in the proofs.

## Checks with no finding (summary)
- **`gfun`** (`NcrkG.lean:19-22`). It is `0 ↦ 0`, and `r+1 ↦ if r+1 = 4 then 6 else (r+1) + gfun((r+1)/2)`. That is `g` exactly, and `gfun_zero`, `gfun_four` and `gfun_of_ne` are the paper's three clauses.
  - Spot checks: `g(5) = 8`, `g(8) = 14`, `g(9) = 15`, `g(10) = 18`. Each equals `2r − s₂ − 1_{[4,5)·2^t}`.
- **Decidability.** `open Classical in` for `if InFourFive …` is harmless: the `if` equals 1 iff the proposition holds, whatever the instance.
- **`gfun_strictMono`** is the strict monotonicity of line 484. `gfun_le_fpc` gives `g ≤ f`.
- **Headline statements.**
  - Hypotheses: only `[Field F]`, `[Fintype m] [Fintype n]`, `L : Submodule F (Matrix m n F)`. There is no `DecidableEq` and every type is `Type*`.
  - The closed form is written inline with `(Nat.digits 2 ·).sum`.
  - In `…_le_six`, the hypothesis `crk(L_{F̄}) = 4` is the paper's "`r = 4`", with `r` taken over `F̄` (line 174).
- **`r4_contra`** (`NcrkGBound.lean:36-40`).
  - Hypotheses: normalized `L` (`diag(I₄,0) ∈ L`, `crk L ≤ 4`); `crk Q(L), crk R(L) ≤ 2`; `ncrk Q(L), ncrk R(L) > 2`. Conclusion: `False`.
  - This is exactly the state line 482 reaches: from `ncrk = 7`, it derives `r_Q = r_R = 2` and `ncrk Q = ncrk R = 3`.
  - It is not trivially contradictory: `ncrk Q > 2` needs `n' ≥ 3`.
  - The argument checks out:
    - the common kernel vector `z` of `R(L) ⊆ Mat_{m'×4}` comes from conclusion (2) of `rank2_structure`, with `card (Fin 4) = 4`;
    - whenever `Q(B), R(B) ≠ 0`, both have rank 2, so `im Q(B) = ker R(B)`;
    - `B ↦ ψ(Q(B))(z)` is linear in `B` and vanishes on `L` (`exists_ne_zero_three`);
    - this forces `z = 0`.
  - It plays the role of the paper's line `ℓ_R` and the "sweep", as the module docstring at `:11-17` says.
- **`ncrk_le_gfun_aux`** (`:92-93`).
  - `k = 0` gives `ncrk = 0`.
  - `k = 4`: if `crk Q ≤ 1` or `crk R ≤ 1` then `ncrk ≤ 5`; if `ncrk Q ≤ 2` or `ncrk R ≤ 2` then `ncrk ≤ 6`; otherwise `r4_contra` applies. This matches line 482, including "`f(0)=0`, `f(1)=1` force `r_Q = r_R = 2`".
  - `k ∉ {0, 4}`: `g(k) = k + g(⌊k/2⌋)`, `min(r_Q, r_R) ≤ ⌊k/2⌋ < k`, the induction hypothesis and `gfun_mono`. This is line 484.
  - It quantifies over `Type` only; `ncrk_le_gfun` re-indexes, so the public statements are universe-polymorphic.
- **`ncrk_le_two_of_colLine`** (`NcrkRank2.lean:319-321`).
  - The hypothesis that all columns of all `Q(B)` lie on `K∙x` is `dim W_Q ≤ 1`, and the conclusion `ncrk ≤ 2` is true.
  - The proof also covers the subcases `Q ≡ 0` and `R ≡ 0`, i.e. Types (0,2) and (2,0).
  - The compression `(K∙x ⊕ K^{n'}, K∙x ⊕ 0)` is a (1,1)-compression.
- **`colLine_of_kerLine`** (`:411-414`). The hypothesis that all `R(B)` kill `x ≠ 0` is `dim W_R ≤ 1`. Together with `R ≢ 0` and `RQ = 0` it gives that all `Q`-columns lie on `K∙x`. This is true; it reduces the symmetric case to the previous lemma.
- **`rv_formula`** (any field). It holds by polarizing `r·q = 0` at `B₁`, `B₂` and at `C` with `q(C) = 0`. It is the paper's `J = λ[[0,−1],[1,0]]` up to the sign of `λ` and 0-indexing.
- **`P_structure`.** Its conclusions match the paper's `p₁₂(B₂) = 0`, `p₂₁(B₁) = 0`, `p₂₁(B₂) = (p₁₁−p₂₂)(B₁)`, `p₁₂(B₁) = −(p₁₁−p₂₂)(B₂)` and "`P(C)` scalar", after re-indexing. `μ ∉ {0,1}` is satisfiable over infinite `K`.
- **`identity_I`.** The `3×3` minor on rows `{inl 0, inl 1, inr i₀}` and columns `{inl 0, inl 1, inr j₀}` equals `w(e_{j₀})·v_{i₀}·λ·(identity)`. Since `crk ≤ 2` and the prefactor is nonzero, the identity holds. This matches line 441, up to sign.
- **`PrimFacts` is satisfiable.** Take `m' = n' = Fin 1` and the space `{[[u,0,s],[0,u,t],[t,−s,0]]}`, with `w = id`, `e = c = v = 1`, `λ = −1`, `α = β = 0`. Every field holds, and the determinant is identically 0, so `crk = 2`.
- **`PrimFacts.two_le_rank`** is true, and it does not need `hA`: `q(B) = 0` forces `B = p₀₀(B)·diag(I₂,0)`.
- **`kernel_vector_of_hyperplane`**: `z = (0, u)` with `0 ≠ u ∈ U`, using `n' ≥ 2` and `S ≡ 0`.
- **`primFacts_nonempty`** takes the hypotheses of line 435 in an equivalent form: `Q` kills a hyperplane, and the `R`-columns lie on a line. The Lean obtains them from `ncrk Q, ncrk R ≤ 1` (Part (1)) instead of [Gan26, Lemma 11.1]. That is legitimate.
- **Universes and instances** are fine throughout. There is no `sorry`, `axiom`, `native_decide` or `implemented_by` in the ten modules.
- **Coverage.** The 110 `theorem`/`lemma` names in the ten modules match the 110 `#print axioms` entries in `AxNcrk.lean` exactly. None is missing, none is extra, and there are no duplicates. The `def`s and the `structure PrimFacts` correctly have no entries.

## Paper item → Lean declaration

| Paper item (`main.tex` line) | Lean declaration (file:line) | Verdict |
|---|---|---|
| `g(0)=0`, `g(4)=6`, `g(r)=r+g(⌊r/2⌋)` (180) | `gfun`, `gfun_zero/four/of_ne` (G:19,24,26,30) | FAITHFUL, exact |
| `1_{∃t≥0: 4·2^t ≤ r < 5·2^t}` (182) | `InFourFive` (G:36) | FAITHFUL, exact |
| Closed form `g = 2r − s₂ − 1` (182) | `gfun_eq` (G:85) | FAITHFUL; ℕ-subtraction exact |
| `g` strictly increasing (484) | `gfun_strictMono`, `gfun_mono` (G:132,134) | FAITHFUL |
| Values `0,1,3,4,6,10` (184) | `gfun_values` (G:137) | FAITHFUL as values; tightness not formalized and not claimed (N1 wording) |
| **Thm 1.4(2)** `ncrk ≤ g(r)`, any `F` (180–182) | `ncrk_scalarExt_algClosure_le_gfun` (GB:179) | **FAITHFUL, verbatim** |
| **Thm 1.4(2)** closed form, any `F` (182) | `ncrk_scalarExt_algClosure_le_gfun_closed` (GB:186) | **FAITHFUL, verbatim** |
| **Thm 1.4(2)** `r = 4 ⇒ ncrk ≤ 6`, any `F` (180) | `ncrk_scalarExt_algClosure_le_six` (GB:195) | **FAITHFUL, verbatim** |
| Thm 1.4(2) for `L ⊆ Mat(K)`, `K` infinite | `ncrk_le_gfun`, `…_closed`, `ncrk_le_six_of_crk_eq_four` (GB:144,159,166) | STRONGER (K-rational); docstrings honest (N2 optional) |
| Thm 1.4(2) over another closure `E` | `ncrk_scalarExt_le_gfun` (GB:201) | FAITHFUL for closed `E`; `E`-rational otherwise (N3) |
| Lemma 4.1: Type (1,1) step (433) | `ncrk_le_two_of_colLine` (R2:319) | TRUE; any infinite `K`; line ref (S1) |
| Lemma 4.1: "symmetrically" (433) | `colLine_of_kerLine` (R2:411) | TRUE; line ref (S1) |
| Lemma 4.1: `r(B) = λ(q₂,−q₁)` (437) | `rv_formula` (P:34) | TRUE (any field); line ref (S1) |
| Lemma 4.1: `t⁰` identity (439–442) | `identity_I` (P:206) | TRUE; line ref (S1) |
| Lemma 4.1: `P(C)` scalar, `B₁`/`B₂` relations (443–445) | `P_structure` (P:86) | TRUE |
| Lemma 4.1: primitive-case outcome (435–447) | `PrimFacts`, `primFacts_nonempty` (P:174, S:45) | TRUE, satisfiable |
| `Alt₃`: no rank-1 elements; image `(s,t,−u)^⊥` (482) | `PrimFacts.two_le_rank`, `PrimFacts.exists_psi` (P:253,324) | TRUE, non-vacuous (N4 wording) |
| `ℓ_R`: fixed line in `ker R(B)` (482) | `kernel_vector_of_hyperplane` (P:426); conclusion (2) of `rank2_structure` | TRUE |
| Lemma 4.1(4) consequences for `crk ≤ 2 < ncrk` (409–448, 482) | `rank2_structure`, `rank2_structure_norm` (S:237,142) | TRUE; not the classification; docstrings overstate (S2) |
| `r = 4` contradiction (482) | `r4_contra` (GB:36) | FAITHFUL; `ψ` replaces the sweep (documented) |
| Induction via `eq:rq-rr` and `eq:ncrk-rec` (484) | `ncrk_le_gfun_aux` (GB:92) | FAITHFUL |
| Axiom coverage | `AxNcrk.lean` (110 entries) | COMPLETE |

File key: G = `NcrkG.lean`, R2 = `NcrkRank2.lean`, P = `NcrkRank2Prim.lean`, S = `NcrkRank2Struct.lean`, GB = `NcrkGBound.lean`.
