> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T16 / Milestone 2b: statement faithfulness of the tightness of Theorem 1.4(2) for `r = 0,1,2,3,4`

Auditor: independent and read-only. Nothing was built, run or modified. This report is the only file written.

**Scope.** The tightness sentence of Theorem 1.4(2) (`main.tex` line 184), restricted to `r = 0..4`, together with its justification at line 486. `r = 6` (`X(2,5)`) is deliberately out of scope; I checked only that nothing claims it.
**Paper:** `main.tex`. Definitions are at 174; Part (2) at 180–184; the tightness sentence at 184; the witnesses at 486. `Alt₃(k̄)` is displayed at **417**, inside `lem:rank2-class`(4), lines 415–419. Line 422 is blank: it sits between `\end{lemma}` (421) and `\begin{proof}` (423).
**Lean:** `lean/TensorRanksII/NcrkTight.lean` (SHA-256 `338532eb`, read at 01:53Z). For context I read `NcrkDefs` (`66aaa647`), `NcrkG` (`424c1941`), `NcrkRec` (`sumSub`), `NcrkPopcount` (`scalarExt`), `NcrkGBound` (headline statements), and audits M1 and M2 with their responses.
**Method:** I read every declaration line by line and checked it by hand against the paper. I re-derived `crk`/`ncrk` of each witness over an arbitrary field, and re-derived both directions of the direct-sum additivity.

## Summary verdict

**PASS. The statements are faithful. There are 0 MUST-FIX, 2 SHOULD-FIX and 3 NIT findings.**

- **Witnesses.** `alt3`/`Alt3` is exactly the paper's `Alt₃`: same entries, same signs, and the whole 3-dimensional space. `dsumSp` is the block-diagonal direct sum with `A₁`, `A₂` independent. `0` and `E₁₁` are modelled as `⊥` and `⊤` in `Mat_{1×1}(K)`.
- **Tightness statements.** `tight_zero`…`tight_four` and `ncrk_tight` state `crk = r` and `ncrk = g(r)` for `r = 0..4`, over every field `K`, with `crk`/`ncrk` taken over `K`.
  - Applied to an algebraically closed `K` of each characteristic (e.g. `AlgebraicClosure (ZMod p)`, `AlgebraicClosure ℚ`), these are the paper's quantities, since `K̄ = K` and `L ⊗_K K̄ = L`.
  - So "tight in every characteristic" for `r ≤ 4` is covered.
  - The remaining gaps (an informal `K̄ ≅ K` identification, and no `scalarExt` version) are only partly documented (S1).
- **Additivity.** `crk_dsumSp` and `ncrk_dsumSp` are correct over every field, and they are the additivity invoked at line 486.
- **No overclaim.** `r = 6` is explicitly marked as not formalized, both in the module docstring and in `ncrk_tight`.
- **Documentation.** Two line references are wrong (S2), and one docstring in `NcrkG` is now stale (N1).

## Findings

### S1. SHOULD-FIX: `ncrk_tight` and the module docstring say "over every field `K`" without saying these are `K`-rational witnesses or where the gap to line 184 lies
**Where:** `NcrkTight.lean:10-11` and `:405-407`.

**What is fine.** The statement is true and non-junk for every `K`. The parenthetical "for algebraically closed `K` … crk and ncrk over `K` are the paper's quantities" is correct, and it is exactly what makes "in every characteristic" go through.

**What is missing.** By the convention set in M1 S3 and M2 N2, `K`-rational statements must say so, and must say what is left informal. Three points are unstated:
1. **Non-algebraically-closed `K`.** For such `K`, `ncrk_tight K` does not give the paper's tightness for `L ⊆ Mat(K)`. It gives `ncrk_K L = g(r)`, and since `ncrk_{K̄} ≤ ncrk_K`, that only yields `ncrk(L_{K̄}) ≤ g(r)`.
2. **Finite `K`.** Here the `K`-rational upper bound is not available: `ncrk_le_gfun` needs `[Infinite K]`. So "tightness" in the docstring's sense is only meaningful for infinite, in practice algebraically closed, `K`. The header "Tightness … over every field `K`" reads too broadly.
3. **The `K̄ ≅ K` identification.** For algebraically closed `K`, identifying `crk_K`/`ncrk_K` with the headline form `crk/ncrk (scalarExt (AlgebraicClosure K) L)` is not formalized. Unlike Theorem 1.4(2) itself (`ncrk_scalarExt_algClosure_le_gfun`), there is no `scalarExt` tightness statement, so the stronger reading "for every field `F` there is `L ⊆ Mat(F)` with `crk(L_{F̄}) = r`, `ncrk(L_{F̄}) = g(r)`" is not formalized. That reading is true, because the witnesses are defined over the prime field.

**Fix, docstring only (sufficient).**
- At `:405-407`, use: "**`K`-rational witnesses for the tightness of Theorem 1.4(2), `r = 0..4`** (`main.tex` line 184): over every field `K` there is `L ⊆ Mat(K)` with `crk_K L = r` and `ncrk_K L = g(r)` (crk and compressions over `K`). For algebraically closed `K` of each characteristic these are the paper's quantities (`K̄ = K`; the identification with `scalarExt (AlgebraicClosure K)` is not formalized). Together with `ncrk_le_gfun`, this is tightness in every characteristic. For non-closed `K` it implies only `ncrk(L_{K̄}) ≤ g(r)`. `r = 6` is not formalized."
- Mirror this at `:10-11`.

**Optional, statement-level fix.** Add `ncrk_tight_scalarExt (F) : ∀ r ∈ {0,…,4}, ∃ m n _ _ (L : Submodule F (Matrix m n F)), crk (scalarExt (AlgebraicClosure F) L) = r ∧ ncrk (scalarExt (AlgebraicClosure F) L) = gfun r`. It needs four lemmas, all easy spans of images:
- `scalarExt E Alt3 = Alt3`;
- `scalarExt E ⊥ = ⊥`;
- `scalarExt E ⊤ = ⊤` for `Fin 1`;
- `scalarExt E (dsumSp L₁ L₂) = dsumSp (scalarExt E L₁) (scalarExt E L₂)`.

### S2. SHOULD-FIX: the `Alt₃` line reference "line 422" is wrong for the final `main.tex`
**Where:** `NcrkTight.lean:73` (`alt3`) and `:84` (`Alt3`).

**The problem.** Line 422 is blank. `Alt₃(k̄)` is defined in the display at line 417, inside `lem:rank2-class`(4), lines 415–419. The notation `X(u,s,t)` with this argument order is the one used at line 482. The brief also cited 422, so the error is presumably inherited.

**Fix:** at `:73`, write "(`main.tex` line 417; notation `X(u,s,t)` as at line 482)". At `:84`, write "(`main.tex` lines 415–417)".

### N1. NIT: the `gfun_values` docstring is now stale
**Where:** `NcrkG.lean:136-137`.

**The problem.** It says "Tightness itself is not formalized." That was added in response to M2 N1. It is no longer true for `r ≤ 4`.

**Fix:** "The values … listed at line 184. Tightness for `r = 0..4` is `ncrk_tight` (`NcrkTight.lean`); `r = 6` is not formalized."

### N2. NIT: the module docstring attributes the named witnesses to `ncrk_tight`
**Where:** `NcrkTight.lean:13-14`.

**The problem.** `ncrk_tight` is an existential and does not expose which spaces witness it. The named witnesses, which are the paper's line-486 list, are certified by `tight_zero`…`tight_four`.

**Fix:** write "(`tight_zero` … `tight_four`; packaged existentially as `ncrk_tight`)".

**Optional addition.** For `[IsAlgClosed K]`, add a corollary combining `ncrk_le_gfun` with `ncrk_tight`. For example: `IsGreatest {k | ∃ m n _ _ L, crk L = r ∧ ncrk L = k} (gfun r)` for `r ≤ 4`. That is "the bound is tight" as one statement.

### N3. NIT: the direct-sum docstrings should state their generality and the paper reference
**Where:** `NcrkTight.lean:279` and `:292`.

**The problem.** Both lemmas hold over every field `K` with `K`-rational `crk` and compressions. The paper uses them over `F̄`. Also, `crk_dsumSp` has no line reference.

**Fix:** "(any field `K`, crk and compressions over `K`; in particular over `F̄`; `main.tex` line 486)" on both.

## Checks with no finding (summary)
- **`alt3`** (`:74`). `!![0,u,t; -u,0,-s; -t,s,0]` matches line 417 entry for entry, signs included.
- **`Alt3`.** `Alt3 = range alt3L` with `alt3L v = alt3 (v 0) (v 1) (v 2)`: this is all of `Alt₃(K)`, of dimension 3, not a subspace of it. It is alternating in every characteristic: zero diagonal and skew.
- **`crk_Alt3 = 2`, `ncrk_Alt3 = 3`, any field (including `F₂`).** I re-derived both.
  - `alt3 1 0 0` has a nonzero `2×2` minor, and every element kills `(s,t,−u)`.
  - For `u ≠ 0`, the vectors `{X u : X ∈ Alt₃}` span a 2-dimensional space. Hence a compression with `dim U = 1, 2, 3` has size `≥ 4, 3, 3`, and `dim U = 0` gives size 3.
  - Line 486 instead cites the `2×2` blow-up; the docstring correctly says that a direct case check is used.
- **`dsumSp`** (`:224`) `= (L₁.prod L₂).map dsumL`, with `dsumL (A₁,A₂) = fromBlocks A₁ 0 0 A₂`. This is `{diag(A₁,A₂) : A₁ ∈ L₁, A₂ ∈ L₂}`, with `A₁` and `A₂` independent, as `mem_dsumSp` confirms. `Alt₃ ⊕ E₁₁` and `Alt₃ ⊕ Alt₃` have the paper's order and are block-diagonal.
- **`0` and `E₁₁`.** They are `⊥` and `⊤` in `Mat_{1×1}(K)`; `⊤ = K·E₁₁` there. The paper fixes no ambient size, and `crk`/`ncrk` are invariant under zero padding, so nothing is lost in an existential.
- **`crk_dsumSp`** (`:280`). It is true over any field, because `rank diag(A₁,A₂) = rank A₁ + rank A₂` and `A₁`, `A₂` are maximized independently.
- **`ncrk_dsumSp`** (`:293`). It is true over any field.
  - `≤`: take `(U₁⊕U₂, Y₁⊕Y₂)`.
  - `≥`: project `U` to each block (`U₁` is the image of `U` under `v ↦ v ∘ inl`) and slice `Y` (`Y₁ = {y : (y,0) ∈ Y}`). Then `dim U ≤ dim U₁ + dim U₂` and `dim Y ≥ dim Y₁ + dim Y₂`.
  - All four index types carry `Fintype`, so `ncrk` has no junk value.
- **Helpers.** `crk_eq_zero_of_ncrk_eq_zero`, `crk_le_card_width`, `two_le_finrank_of_pair` and `rank_alt3_le` are true as stated, with minimal `Fintype` hypotheses.
- **`tight_*`** (`:353-403`). They are stated against `gfun r`, not literals. `gfun_values` and `gfun_four` give `0, 1, 3, 4, 6`, which matches line 184. `K` is explicit, with only `[Field K]`; no `[Infinite K]` is needed, and none is assumed.
- **`ncrk_tight` hygiene** (`:408`).
  - The `∃ (m n : Type) (_ : Fintype m) (_ : Fintype n)` binders are used as local instances in `crk L`/`ncrk L`. `Fintype` is a `Subsingleton`, so the choice of instance cannot produce junk.
  - `Fintype m` excludes the infinite-row junk of `ncrk` noted in M1 N1.
  - Restricting to `Type` loses nothing in an existential.
- **Line references `184` and `486`** (`:8`, `:17`, `:292`, `:405`) are correct. The statement that `r = 6` is not formalized appears at `:18-19` and `:407`. There is no overclaim anywhere.

## Paper item → Lean declaration

| Paper item (`main.tex` line) | Lean declaration (`NcrkTight.lean`:line) | Verdict |
|---|---|---|
| `Alt₃(k̄)` (415–417) | `alt3` (:74), `alt3L` (:77), `Alt3` (:85) | FAITHFUL, exact; line ref wrong (S2) |
| `crk Alt₃ = 2` (486, implicit) | `crk_Alt3` (:130) | FAITHFUL, any field |
| `ncrk Alt₃ = 3` (486, via blow-up) | `ncrk_Alt3` (:203) | FAITHFUL, any field; direct proof (documented) |
| Direct sum `L₁ ⊕ L₂` (486) | `dsumL` (:218), `dsumSp` (:224), `mem_dsumSp` (:228) | FAITHFUL (block-diagonal, independent blocks) |
| Additivity of `crk` (486) | `crk_dsumSp` (:280) | FAITHFUL, any field (N3) |
| Additivity of `ncrk` (486) | `ncrk_dsumSp` (:293) | FAITHFUL, any field (N3) |
| `r = 0`: `0`, `g = 0` (184, 486) | `tight_zero` (:353) | FAITHFUL |
| `r = 1`: `E₁₁`, `g = 1` | `tight_one` (:362) | FAITHFUL (`E₁₁` as `Mat_{1×1}`) |
| `r = 2`: `Alt₃`, `g = 3` | `tight_two` (:381) | FAITHFUL |
| `r = 3`: `Alt₃ ⊕ E₁₁`, `g = 4` | `tight_three` (:387) | FAITHFUL |
| `r = 4`: `Alt₃ ⊕ Alt₃`, `g = 6` | `tight_four` (:397) | FAITHFUL |
| "Tight in every characteristic", `r = 0..4` (184) | `ncrk_tight` (:408), at algebraically closed `K` of each characteristic | FAITHFUL via `K̄ = K` (informal); `K`-rational for other `K`; docstring under-documented (S1) |
| Same, "for every field `F`" with `crk`/`ncrk` over `F̄` | none (no `scalarExt` version) | NOT FORMALIZED; should be documented (S1, optional fix) |
| `r = 6`: `X(2,5)`, `g = 10` (184, 486) | none | OUT OF SCOPE; correctly marked as not formalized |
| `g` values `0,1,3,4,6,10` (184) | `gfun_values` (`NcrkG.lean:138`) | FAITHFUL; docstring stale (N1) |
