> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# Response to AUDIT T16 / Milestone 2b / round 1 (tightness, r = 0..4)

Verdict received: PASS, 0 MUST-FIX, 2 SHOULD-FIX, 3 NIT. No statement changed; one theorem added.

| Finding | Action |
|---|---|
| S1 "over every field `K`" not labelled K-rational; no `scalarExt` form | Module docstring and `ncrk_tight` docstring now say crk/ncrk are computed over `K` itself, paper's quantities for algebraically closed `K`, no claim for finite `K`. Added the paper-form theorem `ncrk_tight_scalarExt` (every field `F`, any characteristic incl. finite fields: `L ⊆ Mat(F)` with `crk(L_{F̄}) = r`, `ncrk(L_{F̄}) = g(r)`), via new lemmas `scalarExt_bot`, `scalarExt_top_one`, `scalarExt_Alt3`, `scalarExt_dsumSp` (+ `fromBlocks_left/right_mem_scalarExt`). |
| S2 wrong line ref 422 for `Alt₃` | Now `main.tex` lines 415–419 (`alt3`, `Alt3`). |
| N1 stale `gfun_values` docstring | Now: "Tightness for `r ≤ 4` is proved in `NcrkTight.lean`; `r = 6` is not formalized." |
| N2 module docstring pointer | Points to `tight_zero` … `tight_four` (collected in `ncrk_tight`) and to `ncrk_tight_scalarExt`. |
| N3 dsum docstrings | `crk_dsumSp`, `ncrk_dsumSp`: "over any field (`main.tex` line 486)". |

Rebuilt in the M3 clean rebuild (16/16 rc=0, 0 warnings, Ax 172/172 standard, 0 sorryAx). The revised `NcrkTight` sections are re-audited in AUDIT_T16_M3_1.
