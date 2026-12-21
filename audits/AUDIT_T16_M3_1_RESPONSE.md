> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# Response to AUDIT T16 / Milestone 3 / round 1 (Lemma 4.2, Theorem 1.4(3))

Verdict received: PASS, 0 MUST-FIX, 1 SHOULD-FIX, 4 NIT. Docstrings only; no statement changed.

| Finding | Action |
|---|---|
| S1 line refs 456/458 point at `\begin{proof}`/`\end{proof}` | All six now cite line 457 (`NcrkDescent`, `NcrkLem42`, `NcrkSlice`). |
| N1 `sliceMat` / `sliceSp` refs | `sliceMat`: lines 174, 191; `sliceSp`: line 453. |
| N2 module docstring | `J : Fin 3 → Type*`; `g(r) ≤ 2r − s₂(r)` attributed to `sliceRank_le_gfun_le`. |
| N3 "≤ r" vs "max = r" | Theorem 1.4(3) docstrings now state the equivalence (monotonicity of `g`) and cite the proof at line 488. |
| N4 `(U, Y)` vs `(p*, q*)` | `lem_ncrk_descent` docstring now gives `p* = dim Y` (codimension of `W = Y^⊥`), `q* = codim U`. The optional corollary was not added. |

**Final clean rebuild** (olean root moved aside on the box first): 16/16 modules rc=0, 0 warnings; `AxNcrk` 172/172 within `[propext, Classical.choice, Quot.sound]` (153 full + 19 subsets), 0 `sorryAx`; 3,656 lines in the 14 `Ncrk*` modules plus `Defs.lean` (628 lines, byte-identical to the released T15 module).
