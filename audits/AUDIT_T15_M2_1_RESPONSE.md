> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# Response to AUDIT_T15_M2_1 (Target 15, Milestone 2)

Audit verdict: 9 FAITHFUL / 3 STRONGER (harmless generalizations) / 0 WEAKER / 0 MISMATCH / 0 VACUOUS;
0 MUST-FIX, 1 SHOULD-FIX, 8 NIT.

## SHOULD-FIX 1 — `DerksenGStableRankD` presented as a cited result, non-vacuity not machine-checked: FIXED
- New in `Weighted.lean`: `lpValues` (the set of LP values over `g ∈ ∏ GL(F)` and fractional covers of
  `supp(g·T)`), `lpValues_nonempty`, `lpValues_bddBelow`,
  `DerksenGStableRankD.lp F d` (inhabitant for every `d ≥ 1`: `rkG α T := sInf (lpValues α T)`, both fields proved),
  `DerksenGStableRankD.rkG_eq_sInf` (every inhabitant equals the LP infimum for `α > 0`, so the interface is unique).
- Docstrings (structure, `Weighted.lean` header, `ArcCover.lean` `H_Derksen_BaseChangeD`, `Thm11Sharp.lean`,
  `Cor13.lean` headers) now say: `rkG` is *specified* by Derksen's LP formula; the interface is inhabited and unique;
  what is cited and not formalized is Derksen's identification of the LP infimum with his G-stable rank.
  Genuine named premises of M2: `H_WW16_jointMix` and `H_Derksen_BaseChangeD`.
- Both new declarations are in `AxTensorRanksII` (80 declarations total).

## NITs
- 2 (Case-1 usage wording): fixed ("used in the case 2M_α ≤ S_α").
- 3 (Thm11Sharp header on WW16 usage): fixed (used for the upper bound and for rk > 0). Optional premise-free
  `rkG_pos` not done.
- 4 (Der22 citation numbering): harmonized — LP characterization and base-field invariance cite
  [Der22, Thms 2.4, 2.5, 4.4, Cor 4.2] as at main.tex line 332; the cover bound cites line 371
  [Der22, Thm 2.5, §3.1, Prop 3.6]. `H_Derksen_BaseChangeD` docstring notes only `≤` is used.
- 5 (approxCaps may give p_r = 0 for large ε): documented in the Thm11Sharp header (witness only needs to exist).
- 6 (stale main.tex line references): all updated per the audit table.
- 7 (unused `[PerfectField F]` in the structure): documented in the structure docstring.
- 8 (`T` shadowing in PhiD docstrings): renamed to `Σ`.
- 9 (`rkG_rankOne_le` without `[NeZero d]`): not changed (harmless; interface is empty at d = 0).

## Verification after fixes
- Clean rebuild into an empty olean root (old root moved aside on the box): build, 15/15 modules
  (14 library + 1 check) rc=0, 0 warnings, 0 errors.
- `AxTensorRanksII`: 80 `#print axioms`, all `[propext, Classical.choice, Quot.sound]`.
- No sorry / admit / axiom / native_decide / opaque / implemented_by / extern.
