> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# Response to AUDIT_T15_M1_1 (Target 15, Milestone 1)

Audit verdict: 24 FAITHFUL / 3 WEAKER / 0 STRONGER / 0 MISMATCH / 0 VACUOUS; 0 MUST-FIX, 2 SHOULD-FIX, 9 NIT.

## SHOULD-FIX 1 — Theorem 1.2(1) only for sigma = Frobenius, basis extBasis: FIXED
- `OrderDFF.coprime_setup` now takes an arbitrary F-basis `bK` of `F_{q^{L0}}` (the proof only used
  nondegeneracy of the trace form, valid for every basis).
- New module `TensorRanksII.OrderDGen`:
  - `simplexD_transport` (T_{n,d} is natural under F-algebra isomorphisms K ≃ K', via `arcTensor_baseChange`);
  - `simplexExt_baseChange`, `simplexExt_AR_coprime`, `simplexExt_sliceRank_exact` (every sigma in Gal(F_{q^{dn}}/F_q) is a
    Frobenius power; tau := tau_Frob^e);
  - `simplexGen_sliceRank_exact`: SR_{F_q}(T_{n,d}) = dn(dn+1) for EVERY degree-dn extension K/F_q, every sigma in Gal(K/F_q),
    every basis (no named premises);
  - `simplexGen_AR_coprime` (eq:ord-d-AR) in the same generality;
  - `simplexGen_sliceRank_algClosed_le` (sigma a generator) and `simplexGen_sliceRank_algClosed_ge` (Derksen).
- Docstrings of `simplexDFF_sliceRank_exact`, `simplexDFF_sliceRank_algClosed_ge`, `simplexDFF_sliceRank_algClosed_le`
  now state the (K = F_{q^{dn}}, sigma = Frobenius) specialization and point to the general versions.

## SHOULD-FIX 2 — H_Derksen_descent false at d = 1: FIXED
- The premise is now `2 ≤ d → ∀ T, 2 SR_F(T) ≤ d SR_F̄(T)`, documented; all uses pass `2 ≤ d`.

## NITs addressed
- `simplexDFF_SR_ratio` docstring no longer claims the explicit (dn+1)/(2n+1) bound as a Lean statement.
- "Lemma 2.1(1)" labels now say "slice-rank part".
- `GeomRankD` docstring notes d ≥ 1 (no such function at d = 0; all uses have d ≥ 3).
- Remaining NITs (amplitude phrased via abstract GR; `Cdq_upper` = BL premise; ε-form of limsup) are documented
  in the respective docstrings and left as is.

## Verification after fixes
- Clean rebuild into an empty olean root (old root moved aside on the box): build, 11 modules rc=0, 0 warnings, 0 errors.
- `AxTensorRanksII`: 59 `#print axioms`, all `[propext, Classical.choice, Quot.sound]`.
- No sorry / admit / axiom / native_decide / opaque / implemented_by / extern.
