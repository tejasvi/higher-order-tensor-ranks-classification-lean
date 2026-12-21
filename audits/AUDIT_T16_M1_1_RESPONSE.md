> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# Response to AUDIT T16 / Milestone 1 / round 1 (Theorem 1.4(1))

Verdict received: PASS, 0 MUST-FIX, 3 SHOULD-FIX, 5 NIT. All findings were documentation/hygiene; no statement changed.

| Finding | Action |
|---|---|
| S1 wrong `main.tex` line references | Fixed in all six modules to final `main.tex` lines: definitions 174, Theorem 1.4 at 176–187 (Part (1) at 179), proof 460–480, normalisation 463, `S ≡ 0` / `RQ = 0` 467, `f` 476 (monotone 476–479); `NcrkG`: `g` 180, closed form 182, tight values 184, monotonicity 484. Labels `eq:rq-rr`, `eq:ncrk-rec` kept. |
| S2 `ncrk` wording | `NcrkDefs` module and `ncrk` docstrings now say `ncrk` is *defined* as the minimal compression size (the quantity line 174 calls `ncrk`); the FR04 identification with the non-commutative rank is not formalized. Same wording to be used in the README. |
| S3 infinite-field theorem | `ncrk_le_two_mul_sub_popcount` docstring now reads "K-rational variant of Theorem 1.4(1)", states that crk/compressions are over `K`, notes the unformalized link `crk_K = crk_{K̄}`, `ncrk_{K̄} ≤ ncrk_K`, and points to `ncrk_scalarExt_algClosure_le` as the paper-faithful statement. |
| N1 `ncrk` without `[Fintype m]` | Signature kept (frozen for a downstream package); docstring remark added that the definition is meant for finite `m` and every result assumes `[Fintype m]`. |
| N2 tied to `AlgebraicClosure F` | Added `ncrk_scalarExt_le (E) [Infinite E]` for any infinite extension field `E` (e.g. any algebraically closed `E ⊇ F`). |
| N3 `scalarExt` "⊆" | Docstring now "the image of `L ⊗_F E` in `Mat_{m × n}(E)`". |
| N4 "invertible" / redundant `hcard` | Transport docstrings now state the one-/two-sided inverse hypotheses; `ncrk_transport` docstring notes `hcard` is implied but kept. |
| N5 `NcrkRec` module docstring | Now says the recursion lemmas need only `S ≡ 0` (any field). |

`NcrkG.lean` (the function `g` of Part (2): definition, closed form, `g ≤ f`, strict monotonicity, tight values) was added during the audit; it is outside M1's statement scope and was not audited here. Its 14 results are now in `AxNcrk.lean`.

**Clean rebuild** (olean root moved aside on the box first): 7/7 modules rc=0, 0 warnings; `AxNcrk` 60/60 within `[propext, Classical.choice, Quot.sound]` (49 full + 11 subsets), 0 `sorryAx`; 1,099 lines.
