> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# Response to AUDIT T16 / Milestone 2 / round 1 (Theorem 1.4(2))

Verdict received: PASS, 0 MUST-FIX, 2 SHOULD-FIX, 5 NIT. All findings were docstrings/line references; no statement changed.

| Finding | Action |
|---|---|
| S1 wrong `main.tex` line refs in `NcrkRank2*.lean` | Fixed: Type (1,1) and "symmetrically" -> line 433; primitive case -> 435–447; `r(B)` formula -> 437 (analysis 437–443); `t⁰`-identity -> 439–442; `P` structure -> 443. |
| S2 `rank2_structure` described too strongly | `NcrkRank2Struct` module and theorem docstrings now say it proves three consequences of case (4) of `lem:rank2-class` used at line 482, not the classification (normal form `PMQ ⊆ Alt₃`, `dim = 3`, Types (2,0)/(0,2)/(1,1) not formalized as such), and that for non-algebraically-closed `K` with `K`-rational crk/ncrk it goes beyond the paper's lemma over `k̄`. `NcrkGBound` and `NcrkRank2Prim` module docstrings adjusted accordingly. |
| N1 "tight values" | `gfun_values` docstring: "the values ... listed at line 184. Tightness itself is not formalized." |
| N2 `ncrk_le_gfun` note | Added the "verbatim for algebraically closed `K`; implies the paper via `crk_K = crk_{K̄}`, `ncrk_{K̄} ≤ ncrk_K` (not formalized); paper-faithful statement is `ncrk_scalarExt_algClosure_le_gfun`" note. |
| N3 `ncrk_scalarExt_le_gfun` for non-closed `E` | Docstring (and Part (1)'s `ncrk_scalarExt_le`) now: Theorem 1.4 for algebraically closed `E ⊇ F`; the `E`-rational variant otherwise. |
| N4 ψ wording "some `im X₀`" | Now "every vector lying in `im X₀` for some `X₀ ∈ M` and killed by all `ψ(X)`, `X ∈ M`, is `0`" (module and theorem docstrings). |
| N5 unused `DecidableEq` binders | Kept (harmless; used inside proofs via `exists_normal_form` / submatrix minors). |

**Clean rebuild** (olean root moved aside on the box first): 11/11 modules rc=0, 0 warnings; `AxNcrk` 110/110 within `[propext, Classical.choice, Quot.sound]` (96 full + 14 subsets), 0 `sorryAx`; 2,419 lines.
