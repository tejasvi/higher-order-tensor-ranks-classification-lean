> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T16 / Milestone 1: statement faithfulness of Theorem 1.4(1) (`ncrk(L) ≤ 2r − s₂(r)`)

Auditor: independent and read-only. Nothing was built, run or modified; this report is the only file written.
**Scope.** Theorem 1.4(1) only, plus the definitions and proof steps it uses. Parts (2) and (3) are out of scope.

**Paper.** `main.tex`. Actual locations in this file:

| Item | Line(s) |
|---|---|
| Definitions of crk, (p,q)-compression and ncrk via [FR04, Thm 1] | 174 |
| `thm:ncrk-popcount` | 176–187 |
| Part (1) | 179 |
| Section 4 begins | 405 |
| Proof of the theorem | 460–480 |
| Normalisation to `diag(I_r,0)` and the minor of `tA+B` | 463–466 |
| `S ≡ 0` and `RQ = 0` | 467 |
| `eq:rq-rr` | 468–470 |
| Compression construction and `eq:ncrk-rec` | 471–474 |
| Part (1): `f`, closed form, monotonicity and the induction | 476–480 |

The numbering is right: `theorem`, `corollary` and the other environments share one counter (lines 10–18), giving Thm 1.1, Cor 1.2, Thm 1.3, **Thm 1.4** = `thm:ncrk-popcount`. The line numbers in the brief ("170–186", "450–461", "~456") do not match this file; lines 450–458 are Lemma `lem:ncrk-descent`.

**Lean.** All files are under `lean/`. SHA-256 prefixes were taken at 00:23Z, after reading:

| File | SHA-256 prefix |
|---|---|
| `TensorRanksII/NcrkDefs.lean` | `4fb2d450` |
| `TensorRanksII/NcrkTransport.lean` | `9c4812c9` |
| `TensorRanksII/NcrkBlock.lean` | `42a190b9` |
| `TensorRanksII/NcrkRec.lean` | `21a5bc26` |
| `TensorRanksII/NcrkPopcount.lean` | `5ea8444f` |
| `TensorRanksIICheck/AxNcrk.lean` | `6643ca8b` |

Side note: `TensorRanksII/NcrkG.lean` (the `g` function of Part (2), out of scope) appeared in the directory at 00:22:45Z, while this audit was running. I did not audit it, and `AxNcrk.lean` does not import it.

**Method.** I read the paper and all six files line by line. I checked each definition and statement against the paper by hand, including the identification `Y = W^⊥`, the row/column conventions, the block conventions and the ℕ-subtraction. Every `theorem`/`lemma` name in the five modules was diffed against the `#print axioms` list in `AxNcrk.lean`.

## Summary verdict

**PASS. The statements are faithful. There are 0 MUST-FIX, 3 SHOULD-FIX and 5 NIT findings.**

**The headline theorem is Theorem 1.4(1) verbatim** for every field `F`: any characteristic, finite fields, and `q = 2`. It is `ncrk_scalarExt_algClosure_le` (`NcrkPopcount.lean:104-108`).
- It has no hypotheses on `F` beyond `[Field F]`; `Infinite (AlgebraicClosure F)` is found automatically.
- Inputs: `Fintype` index types `m` (rows, `c`) and `n` (columns, `b`), and an `F`-subspace `L`.
- Conclusion: `ncrk(L_{F̄}) ≤ 2·crk(L_{F̄}) − s₂(crk(L_{F̄}))`, where `L_{F̄} = scalarExt (AlgebraicClosure F) L` is the `F̄`-span of the entrywise image of `L`.
- Both crk and compressions are taken over `F̄`, exactly as the paper defines them at line 174.

**The definitions are correct and have no junk values.**
- `crk` is a bounded, nonempty `sSup` in ℕ, so it is an attained maximum.
- `ncrk` is the `sInf` over a nonempty set, so it is an attained minimum.
- `dim Y + codim U` is exactly the paper's `p + q` under `Y = W^⊥`.
- The ℕ-subtractions `card n − finrank U` and `2r − s₂(r)` are both exact.

**The intermediate lemmas state what the paper's steps state**, sometimes in slightly greater generality:
- the block lemma, `eq:rq-rr` and `eq:ncrk-rec`;
- the normal form and its invariance;
- the closed form and monotonicity of `f`.

**The 45 `theorem`/`lemma` declarations in the five modules are exactly the 45 entries of `AxNcrk.lean`.** None is missing and none is extra.

**What needs fixing is documentation only:**
- the `main.tex` line references are almost all wrong for the final `main.tex` (S1);
- the docstrings do not say clearly that `ncrk` is defined as the minimal compression size, i.e. that FR04 is not formalized (S2);
- the "over an infinite field" theorem is a K-rational variant, and its docstring does not say so (S3).

## Findings

### S1. SHOULD-FIX: almost every `main.tex` line reference is wrong for the final `main.tex`
Only "405" (the start of Section 4) and the labels `eq:rq-rr` and `eq:ncrk-rec` are correct. None of the earlier paper versions matches the cited lines consistently.

| File:line | Cites | What is actually at that line | Should cite |
|---|---|---|---|
| `NcrkDefs.lean:10` | lines 184–186, 405 | 184–186 are the end of Part (2) and Part (3) | 174, 176–187, 405 |
| `NcrkDefs.lean:14,16,20,38` | line 184 (definitions of crk, compression, ncrk) | the tightness sentence of Part (2) | 174 |
| `NcrkDefs.lean:21,110,149,159` | line 459 (`f`, closed form, monotonicity) | a blank line | 476 (and 477–479 for monotonicity) |
| `NcrkTransport.lean:11,17` | line 456 (normalisation) | inside the proof of `lem:ncrk-descent` | 463 |
| `NcrkBlock.lean:12,16,105` | line 456 (block lemma) | inside the proof of `lem:ncrk-descent` | 463–467 (`S≡0`, `RQ=0` at 467) |
| `NcrkRec.lean:13,86` | line 456 | inside the proof of `lem:ncrk-descent` | 467 |
| `NcrkPopcount.lean:18,82,102` | lines 175–181 | blank line 175, then Thm 1.4 header through Part (2)'s display | 174–179 (Part (1) is 179) |
| `NcrkPopcount.lean:20` | proof at lines 450–461 | `lem:ncrk-descent` and the first line of the proof | 460–480 |

**Fix:** cite by label (`thm:ncrk-popcount`, `eq:rq-rr`, `eq:ncrk-rec`) and add the final `main.tex` line numbers from the table, or drop line numbers altogether.

### S2. SHOULD-FIX: say explicitly that `ncrk` is *defined* as the minimal compression size and that FR04 is not formalized
**The Lean is right; only the wording needs to change.** `ncrk` (`NcrkDefs.lean:44-45`) is defined directly as `sInf {dim Y + (card n − dim U) : A(U) ⊆ Y ∀A∈L}`.

The check against the paper's (p,q)-compression (line 174: `U ⊆ F̄^b` of codimension `q`, `W ⊆ (F̄^c)^∨` of codimension `p`, `W(A(U)) = 0`):
- **Rows and columns.** `Matrix m n K` acts by `A *ᵥ u` with `u : n → K`. So `n` is the column index `b` and `U ≤ K^n = F̄^b`; `m` is the row index `c` and `Y ≤ K^m = F̄^c`. This matches `Mat_{c×b}`.
- **Same compressions.** Given `W`, set `Y := W^⊥`. Then `dim Y = c − dim W = p`, and `W(A(U)) = 0 ⟺ A(U) ⊆ W^⊥`. Conversely, given `Y`, set `W := Y^⊥`, which has codimension `dim Y`, and use `Y^⊥⊥ = Y`. So the two notions correspond one-to-one, and `p + q = finrank Y + (card n − finrank U)`. The docstring at `NcrkDefs.lean:15-18` states this correctly.
- **No junk value.** The `sInf` is over a nonempty set: `(⊥,⊥)` gives the value `card n` (`exists_compression_eq_ncrk`).
- **Safe subtraction.** `finrank U ≤ card n`, so `card n − finrank U` is exact.

**The problem.** The docstrings at `NcrkDefs.lean:19-20` ("the non-commutative rank (by FR04, Theorem 1, the minimal compression size)") and `NcrkDefs.lean:43` ("The non-commutative rank `ncrk L`: …") can be read as saying the Lean object is the free-skew-field rank, or that FR04 is proved. Neither is the case.

**Fix:** change `NcrkDefs.lean:43` to: "`ncrk L` is *defined* as the minimal size `dim Y + codim U` of a compression of `L`. This is the quantity `main.tex` (line 174) calls `ncrk`; that it equals the non-commutative rank is Fortin–Reutenauer [FR04, Thm 1], which is not formalized." Make the same edit at lines 19–20.

**Suggested README wording:** "`ncrk(L)` is formalized as the minimal compression size `p + q` of `L ⊗_F F̄` over `F̄`, which is how the paper uses it. Its identification with the non-commutative rank is [FR04, Theorem 1] and is taken as the definition, not proved."

### S3. SHOULD-FIX: `ncrk_le_two_mul_sub_popcount` is a K-rational variant of Theorem 1.4(1); its docstring should say so
**Statement** (`NcrkPopcount.lean:82-89`): for any infinite field `K` and `L ≤ Mat_{m×n}(K)`, `ncrk L ≤ 2·crk L − s₂(crk L)`. Here **both** crk and compressions are over `K` itself.

**Why it is at least as strong as the paper.** For `L ⊆ Mat(K)` with `K` infinite, it implies the paper's statement by two standard facts:
- `crk_K(L) = crk_{K̄}(L⊗K̄)`, because a nonzero minor polynomial has a `K`-point where it does not vanish;
- `ncrk_{K̄}(L⊗K̄) ≤ ncrk_K(L)`, because a `K`-compression base-changes to a `K̄`-compression of the same size.

So the Lean result is at least as strong as the paper's when `K` is infinite, and it equals the paper's statement verbatim when `K` is algebraically closed.

**Limitations.**
- The two bridging facts above are not formalized.
- The `[Infinite K]` hypothesis is necessary for the K-rational form (over a finite field, `crk_K` can fall below `crk_{K̄}`), and it is not vacuous.

**The problem.** The docstring calls this result "Theorem 1.4(1) over an infinite field", and the module docstring at lines 11–13 describes it the same way. Neither says that crk and compressions are `K`-rational.

**Fix:** reword along these lines: "**K-rational variant of Theorem 1.4(1)**: for infinite `K`, with crk and compressions over `K` itself. For algebraically closed `K` this is Thm 1.4(1) verbatim. For general infinite `K` it implies Thm 1.4(1) for `L ⊆ Mat(K)` via `crk_K = crk_{K̄}` and `ncrk_{K̄} ≤ ncrk_K` (not formalized). The paper-faithful statement for arbitrary `F` is `ncrk_scalarExt_algClosure_le`."

### N1. NIT: `ncrk` and `IsCompression` do not require `[Fintype m]`, so `ncrk` has a junk value of 0 for infinite row types
**Where:** `NcrkDefs.lean:31,44-45`. The section declares only `[Fintype n]`.

**The junk case.** If `m` is infinite, `finrank K (⊤ : Submodule K (m → K)) = 0`. The pair `U = ⊤`, `Y = ⊤` then gives `ncrk L = 0` for every `L`.

**No statement is affected.**
- Every theorem that bounds `ncrk` from above takes `[Fintype m]`: `ncrk_le_fpc`, `ncrk_le_two_mul_sub_popcount`, `ncrk_scalarExt_algClosure_le`, the `ncrk_transport*` lemmas, and `ncrk_le_add_ncrk_blk{Q,R}`. For the last two, `[Fintype m']` comes from the section variable at `NcrkRec.lean:83`, which is not omitted.
- The lemmas without it (`ncrk_le_of_compression`, `ncrk_le_card_width`, `ncrk_eq_zero_of_crk_eq_zero`) are true regardless.

**Fix:** add `[Fintype m]` to the `ncrk` signature, or add a one-line docstring remark that the definition is meaningful only for finite `m`.

**`crk` is fine:** it is bounded by `card n` (`crk_bddAbove`) and contains 0 because `0 ∈ L`. `Nat.sSup_mem` gives attainment (`exists_rank_eq_crk`) and `rank_le_crk` gives maximality, so `crk` is exactly `max_{A∈L} rank A` with no junk value.

### N2. NIT: the headline theorem is tied to Mathlib's `AlgebraicClosure F`
**Where:** `NcrkPopcount.lean:104`.

**Harmless as stated.** The paper's `F̄` is *an* algebraic closure. Any two are `F`-isomorphic, and crk and ncrk are invariant under such an isomorphism.

**Optional fix:** add a one-line corollary for any `E` with `[Field E] [Algebra F E] [IsAlgClosed E]`, or more generally `[Infinite E]`: `ncrk (scalarExt E L) ≤ 2·crk(scalarExt E L) − s₂(·)`. It follows immediately from `ncrk_le_two_mul_sub_popcount` and makes the independence from the choice of closure explicit.

### N3. NIT: the `scalarExt` docstring "`L ⊗_F E ⊆ Mat_{m×n}(E)`" should say "image of"
**Where:** `NcrkPopcount.lean:97-100`.

**The model is correct.** `Submodule.span E {A.map (algebraMap F E) : A ∈ L}` is exactly the image of the canonical map `L ⊗_F E → Mat_{m×n}(F) ⊗_F E ≅ Mat_{m×n}(E)`, since `a ⊗ e ↦ e·a`. That map is injective because `E` is flat over `F`. This is also how the paper reads `L ⊗_F F̄ ⊆ Mat_{c×b}(F̄)` (line 461).

Injectivity is not formalized, but it is not needed: crk and ncrk depend only on the subspace of `Mat(E)`.

**Fix:** wording only, e.g. "image of the canonical (injective) map `L ⊗_F E → Mat_{m×n}(E)`, i.e. the `E`-span of `L`".

### N4. NIT: the transport docstrings say "invertible", but the hypotheses are one-sided inverses
**Where:**
- `crk_transport` (`NcrkTransport.lean:56-59`) assumes only `P'P = 1` and `QQ' = 1`, i.e. `P` injective and `Q` surjective. This is more general than its docstring "for invertible `P`, `Q`".
- `ncrk_transport_le` (`:81-85`) is similar; its docstring states the hypotheses correctly.
- In `ncrk_transport` (`:113-117`), the hypothesis `hcard` is implied by `hP`, `hP2`, `hQ` and `hQ2`. It is redundant but satisfiable.

**Impact:** none.

**Fix (optional):** say "left-invertible `P`, right-invertible `Q`" in the `crk_transport` docstring.

### N5. NIT: the `NcrkRec` module docstring understates how general the recursion lemmas are
**Where:** `NcrkRec.lean:10-16`. The header places all four results under the assumptions "containing `diag(I_r,0)`, `crk L ≤ r`, over an infinite field".

**Actual hypotheses.** `ncrk_le_add_ncrk_blkQ` and `ncrk_le_add_ncrk_blkR` (`:153-154`, `:175-176`) assume only `S ≡ 0` on `L`, and hold over any field. This matches the paper: line 471 uses only `S(B) = 0`.

The compression constructions in the docstrings are accurate:
- **Q-case** (`:151-152`): `(0 × U', Y' × 0)`. Here `B(0,u') = (Q u', S u') = (Q u', 0)`. This gives `dim Y = p₁` and `codim U = r + q₁`, which is the paper's `(p₁, r+q₁)`.
- **R-case** (`:173-174`): `(U' × K^{n'}, K^r × Y')`. This gives `(r + p₁, q₁)`, the paper's "symmetrically".

**Fix (optional):** move "(any field; only `S ≡ 0` is assumed)" into the third bullet.

## Checks with no finding (summary)
- **`popc` and `fpc`.**
  - `popc r = (Nat.digits 2 r).sum` is `s₂(r)`: the digits are little-endian base-2, so each is 0 or 1, and `s₂(0) = 0`.
  - `fpc 0 = 0` and `fpc (r+1) = (r+1) + fpc((r+1)/2)`, which is the paper's `f` (line 476).
  - `fpc_eq` gives `f(r) = 2r − s₂(r)`, and `popc_le` (`s₂(r) ≤ r ≤ 2r`) makes this ℕ-subtraction exact. Truncation could only matter if `s₂ > 2r`, which never happens.
  - `fpc_mono` gives monotonicity; the paper proves strict monotonicity, but monotone is all the induction needs.
  - The final statements write `(Nat.digits 2 (crk L)).sum` inline, which keeps them transparent.
- **Block conventions.** `Matrix (Fin r ⊕ m') (Fin r ⊕ n')` means `c = r + m'` and `b = r + n'`.
  - `blkQ = toBlocks₁₂` is `r × (b−r)`, the paper's `Q`.
  - `blkR = toBlocks₂₁` is `(c−r) × r`, the paper's `R`.
  - `toBlocks₂₂` is `S`. These all match `B = [[P,Q],[R,S]]` (line 463).
- **`block_S_RQ`** (`NcrkBlock.lean:107-110`): `∀u∈K, rank(diag(I_r,0) + u·B) ≤ r` implies `S = 0 ∧ RQ = 0`, for infinite `K`.
  - Over infinite `K`, this hypothesis is exactly what "the minor of `tA+B` vanishes identically in `t`" means.
  - Using `A + uB` instead of `tA + B` is an equivalent rescaling.
  - The hypothesis is satisfiable, e.g. with all blocks zero.
- **`block_core`** (`NcrkRec.lean:88-90`): `diag(I_r,0) ∈ L` and `crk L ≤ r` give `S(B) = 0` and `R(B)Q(B) = 0` for all `B ∈ L` (line 467). Since `diag(I_r,0) ∈ L` already forces `crk L ≥ r`, the condition `≤ r` is the same as `= r`.
- **`crk_blkQ_add_crk_blkR`** (`:97-99`): `crk Q(L) + crk R(L) ≤ r`, which is `eq:rq-rr` with `r_Q`, `r_R` as on line 467. `L.map blkQ` is exactly `{Q(B) : B ∈ L}`.
- **Normalisation.** `exists_normal_form` gives two-sided invertible `P`, `Q` with `PAQ = fromBlocks 1 0 0 0`, as on line 463. Together with `crk_transport` and `ncrk_transport`, this is the paper's "choose bases".
- **Induction step** (`ncrk_le_fpc_aux`): it uses `min(r_Q, r_R) ≤ ⌊r/2⌋` and `fpc_mono`, as on line 480. The paper's special cases `r ≤ 1` and `b = r` or `c = r` (lines 461 and 463) are covered uniformly, with possibly empty `m'` or `n'`.
- **Universes and instances.**
  - `ncrk_le_fpc_aux` quantifies over `m n : Type`, but it is internal. `ncrk_le_fpc` re-indexes to `Fin ⊕ Fin`, so every user-facing theorem is universe-polymorphic (`Type*` for `K`, `F`, `m`, `n`).
  - No `DecidableEq` appears in any final statement; proofs use `classical`.
  - The only typeclass assumptions are `[Fintype m] [Fintype n]`, which any finite matrix size needs, and `[Infinite K]` for the K-rational variant.
  - Arbitrary `Fintype` index types instead of `Fin c`, `Fin b` is a harmless generalization (`b = 0` or `c = 0` is allowed and trivial).
- **Satisfiability.** No hypothesis in any audited statement is vacuous or contradictory.
- **Axiom list.**
  - **Coverage:** the 45 `#print axioms` lines in `AxNcrk.lean` are exactly the 45 `theorem`/`lemma` declarations of the five modules.
  - **Not covered:** the 14 lemmas in the new `NcrkG.lean` are not in the list. Add them when Part (2) is submitted.

## Paper item → Lean declaration

| Paper item (`main.tex` line) | Lean declaration (file:line) | Verdict |
|---|---|---|
| `crk(L) = max_{A∈L⊗F̄} rank A` (174) | `crk` (Defs:34), with `rank_le_crk` and `exists_rank_eq_crk`; applied to `scalarExt F̄ L` | FAITHFUL; attained max, no junk |
| (p,q)-compression (174) | `IsCompression L U Y` (Defs:39), with `Y = W^⊥`, `p = dim Y`, `q = codim U` | FAITHFUL |
| `ncrk(L)` = min compression size over `F̄` (174, via FR04) | `ncrk` (Defs:44) on `scalarExt F̄ L` | FAITHFUL as the min compression size; FR04 not formalized (S2); junk only for infinite `m` (N1) |
| `L ⊗_F F̄ ⊆ Mat_{c×b}(F̄)` (174, 461) | `scalarExt` (Popcount:98) | FAITHFUL (image of the injective canonical map; N3) |
| `s₂(r)` (177) | `popc`, written inline as `(Nat.digits 2 r).sum` | FAITHFUL |
| **Thm 1.4(1)**, any `F` (179) | `ncrk_scalarExt_algClosure_le` (Popcount:104) | **FAITHFUL, verbatim** |
| Thm 1.4(1) for `L ⊆ Mat(K)`, `K` infinite | `ncrk_le_two_mul_sub_popcount` (Popcount:84) | STRONGER (K-rational); needs a docstring note (S3) |
| Normalisation to `diag(I_r,0)` (463) | `exists_normal_form`, `crk_transport`, `ncrk_transport` (Transport:131,57,113) | FAITHFUL |
| `S ≡ 0`, `RQ = 0` (467) | `block_S_RQ` (Block:107), `block_core` (Rec:88) | FAITHFUL (infinite `K`, which `F̄` is) |
| `eq:rq-rr`: `r_Q + r_R ≤ r` (468–470) | `crk_blkQ_add_crk_blkR` (Rec:97) | FAITHFUL |
| `eq:ncrk-rec` (471–474) | `ncrk_le_add_ncrk_blkQ` and `ncrk_le_add_ncrk_blkR` (Rec:153,175) | FAITHFUL; more general (only `S ≡ 0`, any field) |
| `f(r) = r + f(⌊r/2⌋) = 2r − s₂(r)`, monotone (476–479) | `fpc`, `fpc_eq`, `fpc_mono` (Defs:111,150,160) | FAITHFUL |
| Induction (480) | `ncrk_le_fpc_aux` and `ncrk_le_fpc` (Popcount:35,70) | FAITHFUL |
