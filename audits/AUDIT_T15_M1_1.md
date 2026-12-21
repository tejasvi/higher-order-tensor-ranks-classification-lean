> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T15 / Milestone 1: statement faithfulness of `TensorRanksII` (Theorem 1.2(1)–(2) over F_q, Lemma 2.1, Proposition 2.2)

Auditor: independent, read-only. Nothing was built or run.
Paper: `main.tex`, §1 (lines 81–230) and §2 (lines 228–330).
Lean: `work_tr2/TensorRanksII/{Defs, ArcTensor, ArcCount, OrderD, OrderDCount, Prop22, OrderDFF, Theorem12}.lean` and `work_tr2/TensorRanksIICheck/AxTensorRanksII.lean`. Every file had an mtime earlier than 21:00 UTC and none changed while I was reading.
Mathlib cross-check: `FiniteField.Extension` and `FiniteField.Extension.frob` were read in `pkg/lean/.lake/packages/mathlib/Mathlib/FieldTheory/Finite/Extension.lean:48,103-111`. `frob x = x ^ Nat.card k`, which is the q-Frobenius, and `Extension k p n` has `Nat.card = (Nat.card k)^n`.

Side note: `TensorRanksII/Weighted.lean` (Theorem 1.1, outside this scope) appeared in the directory at 21:10:50 UTC, while this audit was running. I did not audit it, and the Ax file does not import it.

## Summary verdict

**The Milestone 1 statements are faithful to the paper, with two SHOULD-FIX items and no MUST-FIX.**

- **Definitions.** Slice rank, base change, zero set, analytic rank (contracted mode, `log_q`), coefficient tensor, the cyclic-arc form and the monomial family `ℐ_A ⊔ ℐ_B ⊔ ℐ_C` all match `main.tex` exactly. That covers the caps `2n`, `L0 = dn`, the threshold `(d−2)n`, `t(i)` copies in Family (A), the `σ^{-s_r(μ)}` twist, dedicated auxiliary coordinates, the trace form, and the contracted mode `d` written as `⟨d-1,_⟩`. The ambient input dimension matches `dn(2(d−1)n + R_in)` (`OrderDFF.lean:329-346`). `K = F_{q^{dn}}` and σ is the q-Frobenius.
- **Unconditional results.** Lovett's inequality, Lemma 2.1(1)–(2) (the slice-rank parts), Proposition 2.2 with the exact constant `C_{d,n}` and exponent, `(eq:ord-d-AR)` for every coprime `m`, `SR_{F_q}(T_{n,d}) = dn(dn+1)`, `SR_{F̄_q} ≤ dn(2n+1)`, the limsup, and the lower-bound halves of the suprema are all proved with **no premises**.
- **Named premises.** There are three: `H_Derksen_descent`, `GeomRankD` and `H_BailyLampert`.
  - They are ordinary hypotheses, never axioms.
  - They are clearly documented and match the cited results.
  - They are jointly satisfiable for every `d ≥ 2`, assuming Derksen's published theorem. The instance `G.GR := SR_{F̄}` satisfies `GeomRankD`, and for that `G` the premise `H_BailyLampert` follows from Lovett (proved here) plus Derksen, since `d/2 ≤ d−1`. So no theorem is vacuous.
  - One defect: `H_Derksen_descent F d` is **literally false at `d = 1`**, and its docstring does not say it is restricted to `d ≥ 2`. No current theorem is affected, because every user assumes `2 ≤ d`.
- **Main scope gap.** The finite-field Theorem 1.2(1) is proved only for σ = q-Frobenius, with one particular `K` and one basis. The paper states 1.2(1) for **every** cyclic `(K/F_q, σ)` of degree `dn`, i.e. every one of the φ(dn) generators. The paper's own finite-field proof (line 305) also treats only σ = Frobenius.
- **Docstrings** are honest. The liminf = GR identification (Lang–Weil), the number-field parts and part (3) are explicitly flagged as not formalized. A few NIT-level imprecisions are listed below.
- **Hygiene.** No `axiom`, `sorry`, `opaque` or `native_decide` appears. The Ax file lists every headline theorem.

Verdict counts over the 27 headline theorems: **24 FAITHFUL, 3 WEAKER, 0 STRONGER, 0 MISMATCH, 0 VACUOUS.** Two of the WEAKER verdicts are the σ-scope gap; the third is disclosed in the docstring.

## Headline theorems

"cond." means the theorem is conditional on the named premise shown.

| # | Lean theorem (file:line) | Paper claim | Verdict | Reason |
|---|---|---|---|---|
| 1 | `analyticRank_le_sliceRank` (Defs:535) | `AR_{F_q}(T) ≤ SR_{F_q}(T)` [Lov19], line 89 | FAITHFUL | Every `d ≥ 2`, every contracted mode, every finite field; proved from scratch. |
| 2 | `arcTensor_sliceRank_le` (ArcTensor:247) | Lemma 2.1(2) in general form | FAITHFUL | `SR ≤ L0·(Σcap+1−L0)` under `idx ≤ cap`, `Σ_r i_r ≥ L0` and `L0 ≤ Σcap+1`, which is the greedy cover of line 274. |
| 3 | `arcTensor_baseChange_sliceRank_le` (ArcTensor:289) | Lemma 2.1(1), the cover 𝒮 | FAITHFUL | Hypotheses: `K/F` Galois, `finrank = L0`, σ generates `Gal`, `τ₀ : K →ₐ[F] E`. Conclusion: `SR_E ≤ Σ_r Σ_{i<cap r}(i+1)`. |
| 4 | `simplexD_sliceRank_le` (OrderD:106) | Lemma 2.1(2): `SR_F(T_{n,d}) ≤ dn(dn+1)` | FAITHFUL (more general) | Holds for any field, any σ, any `d ≥ 1`. |
| 5 | `simplexD_baseChange_sliceRank_le` (OrderD:129) | Lemma 2.1(1): `SR_{F̄} ≤ dn(2n+1)` | FAITHFUL | Proves only the slice-rank part of 2.1(1); the GR part is not covered for general `F` (finding N3). |
| 6 | `od_card_formZeroSet_le` (Prop22:118) | Proposition 2.2 in general form | FAITHFUL | Bound `(∏(M_s+1))·zmax^tmax·Q^{θ−1+R_in}`; its hypotheses are discharged in #7. |
| 7 | `prop_order_d_count` (Prop22:194) | Proposition 2.2, lines 277–281 | FAITHFUL (more general) | `#Z(E) ≤ C_{d,n}·Q^{(d−2)n−1+R_in}`. `Cdn` (Prop22:188) equals `(2n+1)^{d−1}⌊d/2⌋^{(d−2)n+1}`. The exponent equals `2(d−1)n+R_in−(dn+1)`; the ℕ-subtraction is safe because `(d−2)n ≥ 1`. The degree hypothesis `[L:E] = dn` is dropped, which the proof does not need. |
| 8 | `prop_order_d_count_tensor` (Prop22:248) | the same, for the coefficient tensor | FAITHFUL | Uses an `E`-basis of size `dn`, so the degree is forced. |
| 9 | `simplexDFF_baseChange` (OrderDFF:267) | `(T_{n,d})_{F_{q^m}} = T_{n,d;L,τ}`, line 305 | FAITHFUL | Statement: `∃ τ bL`, an equality of tensors. Any τ suffices because #7 holds for all τ. |
| 10 | `simplexDFF_AR_coprime` (OrderDFF:302) | (eq:ord-d-AR), lines 149–151 | FAITHFUL | `m ≥ 1`, `gcd(m,dn)=1`, bound `dn(dn+1) − log C_{d,n}/(m log q) ≤ AR_{F_{q^m}}`, contracted mode `d`. |
| 11 | `simplexDFF_sliceRank_exact` (OrderDFF:380) | 1.2(1): `SR_F(T_{n,d}) = dn(dn+1)` for every cyclic `(K/F_q, σ)` | **WEAKER** | Only σ = q-Frobenius on `FiniteField.Extension F p (dn)` with basis `extBasis` (S1). Unconditional. |
| 12 | `simplexDFF_AR_le` (OrderDFF:419) | `AR_{F_{q^m}} ≤ SR_{F_q} = dn(dn+1)`, line 315 | FAITHFUL | Every `m ≥ 1`. |
| 13 | `simplexDFF_AR_limsup` (OrderDFF:435) | `limsup_m AR_{F_{q^m}} = dn(dn+1)`, line 154 | FAITHFUL | ε-form along coprime `m`; together with #12 this is the limsup (N6). |
| 14 | `simplexDFF_sliceRank_algClosed_le` (OrderDFF:459) | `SR_{F̄_q}(T_{n,d}) ≤ dn(2n+1)` | FAITHFUL | Unconditional. |
| 15 | `simplexDFF_AR_ge_base` (Thm12:265) | (eq:ord-d-AR) at `m = 1`, line 315 | FAITHFUL | Over `F` itself. |
| 16 | `simplexDFF_sliceRank_algClosed_ge` (Thm12:294) | 1.2(1): `2n(dn+1) ≤ SR_{F̄}` | **WEAKER**, cond. Derksen | Same σ-scope gap as #11. |
| 17 | `simplexDFF_SR_ratio` (Thm12:328) | 1.2(1): the family ratio tends to `d/2` | FAITHFUL | ε-form, unconditional (docstring nit N5). |
| 18 | `cd_upper` (Thm12:347) | `c_d(F) ≤ d/2` | FAITHFUL, cond. Derksen | `d ≥ 2`; every nonzero `T`. |
| 19 | `cd_lower` (Thm12:379) | `c_d(F_q) ≥ d/2` | FAITHFUL | `d ≥ 2`, unconditional. The case `d = 2` is the trivial ratio `≥ 1`. The `Fact` instance is built locally, so there is no hidden hypothesis. |
| 20 | `cd_eq_half` (Thm12:406) | `c_d(F_q) = d/2` for all `d ≥ 2`, line 145 | FAITHFUL, cond. Derksen | Rendered as "≤ d/2 for every nonzero T" plus "> d/2 − ε for some nonzero T, for every ε". This pair is exactly `sup = d/2`. |
| 21 | `simplexDFF_AR_ratio` (Thm12:477) | `AR_{F_q}(T_{n,d})/SR_{F̄}` tends to `d/2` | FAITHFUL | Unconditional. |
| 22 | `ar_upper` (Thm12:490) | `AR/SR_{F̄} ≤ d/2` | FAITHFUL, cond. Derksen | `d ≥ 2`, every contracted mode. |
| 23 | `sup_AR_SR_eq_half` (Thm12:507) | `sup AR_{F_q}/SR_{F̄_q} = d/2`, line 160 | FAITHFUL, cond. Derksen | `d ≥ 3`; same honest sup rendering as #20. |
| 24 | `simplexDFF_GR_bounds` (Thm12:525) | `1 ≤ GR(T_{n,d}) ≤ dn(2n+1)`, line 149 | FAITHFUL, cond. `GeomRankD` | Holds for every `G` with the KMZ properties. |
| 25 | `simplexDFF_amplitude` (Thm12:536) | `(limsup − liminf)/GR ≥ (d−2)n/(2n+1)`, line 158 | **WEAKER** (disclosed) | `GR` stands in for `liminf` because Lang–Weil is not formalized. The statement is pure arithmetic on `G ∈ [1, dn(2n+1)]` (N1). |
| 26 | `Cdq_lower` (Thm12:555) | `d/2 ≤ C_d(q)`, line 160 | FAITHFUL, cond. `GeomRankD` | ε-attainment by `T_{n,d}`, for every admissible `G`. |
| 27 | `Cdq_upper` (Thm12:571) | `C_d(q) ≤ d − 1`, line 160 | FAITHFUL, cond. `H_BailyLampert` | A restatement of the premise divided by `GR ≥ 1`. The paper also only cites this (N2). |

## Definitions findings

- **`TensorD` (Defs:44) and `HasSliceDecomp`/`sliceRank` (Defs:50,57).** A slice in mode `r` is `v(i_r)·W(i)`, where `W` is constant in `i_r`. That is exactly "linear form in one mode × (d−1)-linear form in the others" (line 85). `sInf ∅ = 0` occurs only for `d = 0`, since `hasSliceDecomp_exists` needs `NeZero d`. FAITHFUL.
- **`baseChange` (Defs:116).** Applied coefficientwise. FAITHFUL.
- **`zeroSet` (Defs:262).** A point `x ∈ ∏_{s≠r0} F^{J s}` is in the set iff every extension `y` gives `evalD T y = 0`. Because `y r0` is free, this says `T(x,·) ≡ 0`. FAITHFUL.
- **`analyticRank` (Defs:267).** `Σ_{s≠r0}|J s| − log #Z / log q`, which is line 87 with an explicit contracted mode. All lower bounds use mode `⟨d−1,_⟩`, the paper's mode `d`. AR does not depend on the mode anyway (it equals `−log_q bias`). There is a junk value `log 0 = 0` when `Z = ∅`, which can only happen for `d ≤ 1`, so it does not matter here. FAITHFUL.
- **`coeffTensor`/`formZeroSet`/`card_zeroSet_coeffTensor` (Defs:565–628).** The coefficient array of a form, and a bijection between zero sets. This makes AR independent of the basis. FAITHFUL.
- **`Coord`, `facL`, `arcForm`, `arcTensor` (ArcTensor:44,125,145,160).**
  - Mode `r` has coordinates `Fin (cap r) ⊕ {μ // idx μ r = 0}`: the main coordinates `x_r^{(i)}` are stored as `i−1`, plus one dedicated auxiliary coordinate per monomial with `i_r(μ) = 0`.
  - The factor is `σ^{−pre μ r}` applied to `x_r^{(i_r)}`, with `pre μ r = Σ_{u<r} i_u(μ) = s_r(μ)`; in the auxiliary case it is `x_r^{(0,μ)}`.
  - The form is `Σ_μ Tr_{K/F}(∏_r f_{r,μ})`.
  - Each mode space has basis `Pi.basis bK`, so the mode dimension is `(2n+R_r)·dn`.
  - The `else 0` branch of `facL` (when `idx−1 ≥ cap`) is unreachable for the family, because `fidx_le` gives `idx ≤ cap`.
  - Verdict: FAITHFUL to lines 245–255.
- **`famValid`/`FamMon`/`fidx` (OrderD:51,63,72)**, with `M r = 2n`, `L0 = dn`, `rl = d−1`, `θ = L0 − M rl = (d−2)n`:
  - **(A).** Tag 0, `i_d = 0`, `S ≥ dn`. If `z = 0`, the copy index must be 0. If `z ≥ 1`, the copies are `ℓ ∈ {0,…,S−(d−2)n}`, i.e. exactly `t(i)` copies. `Fin (L0+2)` does not truncate, because `z ≥ 1` forces `S ≤ 2(d−2)n` and hence `t ≤ (d−2)n+1 < dn+2`. Matches line 240.
  - **(B).** Tag 1, every `i_r ≥ 1` (including `r = d`), `Σ_r i_r = dn`, upper bound `2n` from the type. Matches line 241.
  - **(C).** Tag 2, `(d−2)n ≤ S ≤ dn−1`, `z ≥ 1`, `dn ≤ S + i_d`, `i_d ≤ 2n` from the type, so there are exactly `t(i)` values of `i_d`. Matches line 242.
  - The three tags are disjoint, and Families (B) and (C) have their copy index fixed to 0, so there are no spurious duplicates.
  - Verdict: FAITHFUL.
- **`simplexD` (OrderD:99).** This is `arcTensor` for the family with an arbitrary σ and an `F`-basis `bK : Basis (Fin (dn)) F K`, so `[K:F] = dn` is forced.
- **`simplexDFF` (OrderDFF:259).**
  - `K = FiniteField.Extension F p (dn)`, which has `|K| = q^{dn}`.
  - σ = `Extension.frob`, i.e. `x ↦ x^q`, and it generates `Gal(K/F)` (`exists_frob_pow_eq`).
  - The basis is `extBasis`, a choice-made basis.
  - The ambient input dimension is `Σ_{s≠d}(2n+R_s)·dn = dn(dn+1) + ((d−2)n−1+R_in)·dn = dn(2(d−1)n+R_in)` (OrderDFF:329–346, `order_d_exponent_identity`). This matches line 305.
  - Verdict: FAITHFUL to the paper's T_{n,d} over F_q in the setting of line 305 and part (2). The only caveat is that 1.2(1) quantifies over all `(K, σ)` (S1).

## Named-premise findings (Theorem12.lean:62–95)

### `H_Derksen_descent F d` (Theorem12:68)

Statement: `∀ {J : Fin d → Type} [Fintype] [DecidableEq] (T : TensorD F J), 2·SR_F(T) ≤ d·SR_{F̄}(T)`, where `F̄` is `AlgebraicClosure F`.

- **(a) Faithful?** Yes, for `d ≥ 2`. It is the composite of Derksen's `SR_F ≤ (d/2)·rk_G^{(1,…,1)}` and `rk_{G,F} = rk_{G,F̄} ≤ SR_{F̄}` over perfect fields, as quoted at line 89 and line 313. The integer form `2·SR_F ≤ d·SR_{F̄}` is equivalent.
- **(b) Plausibly true?** Yes for `d ≥ 2` and finite (hence perfect) `F`. It is also consistent with everything proved unconditionally: applied to `T_{n,d}` it requires `2n(dn+1) ≤ SR_{F̄} ≤ dn(2n+1)`, which is possible exactly when `d ≥ 2`. **However, the `def` is false at `d = 1`.** Take `J 0 = Fin 1` and `T = 1`. Then `SR_F = SR_{F̄} = 1`, and `2 ≤ 1` fails. Every current user assumes `2 ≤ d` (`cd_upper` and `ar_upper` assume `2 ≤ d`; `algClosed_ge` and `sup_AR_SR_eq_half` assume `3 ≤ d`), so nothing is vacuous now. The docstring ("Derksen proves this over every perfect field") omits the `d ≥ 2` restriction (S2).
- **(c) No stronger than needed?** Yes. The sup statements need it for all formats. Restricting `J` to `Type` (universe 0) makes the premise weaker than a `Type*` version, which is good.
- **(d) Labelled as a hypothesis?** Yes. It is a `def … : Prop` passed as an explicit argument, and it is documented as a named premise.

### `GeomRankD F d` (Theorem12:77)

A structure with a field `GR : TensorD F J → ℕ` and two properties: `T ≠ 0 → 1 ≤ GR T`, and `GR T ≤ SR_{F̄}(T)`.

- **(a) Faithful?** Yes. These are exactly the two KMZ facts the paper uses: `Z_T` is proper when `T ≠ 0`, and GR ≤ SR over `F̄` [KMZ23, Theorem 4.1]. The true geometric rank, which is ℕ-valued and computed over `F̄`, satisfies both. Every theorem quantifies over all such `G`, so it applies to the true GR. The docstring states this explicitly.
- **(b) Plausibly true / inhabited?** It is inhabited for every `d ≥ 1`, by `G.GR := SR_{F̄}` and by the true GR. It is **empty for `d = 0`**, where `SR ≡ 0` but some `T ≠ 0` exists (N4). That case is harmless: theorems that use `G` assume `d ≥ 3`, except `Cdq_upper`, which is vacuous at `d = 0`.
- **(c) No stronger than needed?** Yes; it has exactly two minimal properties.
- **(d) Labelled as a hypothesis?** Yes. It is a structure argument and is documented as a named premise.

### `H_BailyLampert F d G` (Theorem12:90)

Statement: `∀ J r0 T, AR_{r0}(T) ≤ (d−1)·G.GR(T)`.

- **(a) Faithful?** It matches the paper's citation (line 89: "[BL25] proved `AR_{F_q}(T) ≤ (d−1)GR(T)` for all `d ≥ 2`"). The case `d = 2` (AR = GR = rank) and the case `d = 3` (`AR ≤ 2GR`, the remark after line 325) are consistent with it. I cannot independently confirm the BL25 theorem numbering.
- **(b) Plausibly true?** It is plausible for the true GR. More importantly, the premise set cannot be inconsistent. For `G.GR := SR_{F̄}`, `H_BailyLampert` follows from Lovett (`AR ≤ SR_F`, proved) plus Derksen (`SR_F ≤ (d/2)SR_{F̄}`), because `d/2 ≤ d−1` when `d ≥ 2`. At `d = 1` it holds because of the `log 0 = 0` junk value (AR = 0).
- **(c) No stronger than needed?** It is used only by `Cdq_upper`, which needs it for every `r0` and every `T`. It is tied to the abstract `G` rather than the true GR, and the docstring says so.
- **(d) Labelled as a hypothesis?** Yes.

### Sup renderings

- `cd_eq_half` and `sup_AR_SR_eq_half` each pair "∀ nonzero T, ratio ≤ d/2" with "∀ ε > 0, ∃ nonzero T, ratio > d/2 − ε". Together these say exactly `sup = d/2`, and the set of tensors is nonempty because the witness exists.
- `Cdq_lower` and `Cdq_upper` render `d/2 ≤ C_d(q) ≤ d−1` the same way.
- The quantification is over index types in `Type` (universe 0). Every finite type is equivalent to one in `Type 0`, and SR and AR are invariant under reindexing, so nothing is lost (N8).

## Numbered findings

**S1. SHOULD-FIX: σ-scope of Theorem 1.2(1) over F_q.** Locations: `OrderDFF.lean:378-381` (`simplexDFF_sliceRank_exact`), `Theorem12.lean:292-297` (`simplexDFF_sliceRank_algClosed_ge`), and the derived ratio statements.
- Paper 1.2(1) (lines 139–142) asserts `SR_F(T_{n,d}) = dn(dn+1)` and `2n(dn+1) ≤ SR_{F̄}` for **any** cyclic `(K/F_q, σ)` of degree `dn`. Different generators `σ = Frob^k` with `gcd(k,dn) = 1` give genuinely different tensors.
- The Lean proves this only for `σ = Extension.frob`, `K = FiniteField.Extension F p (dn)` and `bK = extBasis`. The module header (OrderDFF:13–14) says so, but the theorem docstrings just say "Theorem 1.2(1) over F_q".
- The paper's own finite-field proof (line 305, "Take … σ(a) = a^q") has the same gap. The general case follows by the same argument, because Prop 2.2 holds for every τ.
- The upper bounds (`simplexD_sliceRank_le`, `simplexD_baseChange_sliceRank_le`) and the count (`prop_order_d_count_tensor`, any basis) are already general.
- *Fix (either option):*
  - (a) Generalize: prove `sliceRank (simplexD d n σ bK) = dn(dn+1)` for every finite `K/F` with `finrank = dn`, every generator σ and every basis `bK`. In `coprime_setup`, take `τ := φ_E^{r·k}` when `σ = frob^k`, or more generally build ι from the generator, and use any basis for `bL = ι ∘ bK`.
  - (b) Or add "(for σ = q-Frobenius)" to both docstrings, and record the gap against the paper's statement.

**S2. SHOULD-FIX: `H_Derksen_descent` is false at `d = 1`, and its docstring overstates its scope.** Location: `Theorem12.lean:64-70`.
- For `d = 1`, `J 0 = Fin 1` and `T = 1` give `SR_F = SR_{F̄} = 1`, so `2·1 ≤ 1·1` fails.
- No current theorem is affected, because all users have `2 ≤ d`.
- But the docstring says "Derksen proves this over every perfect field" without the `d ≥ 2` restriction. A downstream theorem that assumed `H_Derksen_descent F d` with only `1 ≤ d` would be silently vacuous at `d = 1`.
- *Fix:* define it as `2 ≤ d → ∀ …` (or add a `(hd : 2 ≤ d)` argument), or at least state in the docstring "for `d ≥ 2`; false for `d = 1`". Apply the same guard to `H_BailyLampert` for uniformity.

**N1. NIT: `simplexDFF_amplitude` contains no analytic rank.** Location: `Theorem12.lean:531-550`.
- The statement is `(d−2)n/(2n+1) ≤ (dn(dn+1) − G)/G`, pure arithmetic from `1 ≤ G ≤ dn(2n+1)`.
- The paper's quantity is `(limsup − liminf)/GR`. The identification `liminf = GR` (Lang–Weil) is not formalized; this is disclosed in the docstring and in the header (Theorem12:41–46). The limit `→ (d−2)/2` is also not stated.
- *Fix:* add an AR-level version: `∀ ε > 0, ∃ M, ∀ m ≥ M coprime, (AR_{F_{q^m}}(T) − G)/G > (d−2)n/(2n+1) − ε`, which is provable from `simplexDFF_AR_limsup`. Or retitle the docstring "arithmetic core of the amplitude bound".

**N2. NIT: `Cdq_upper` is the premise restated.** Location: `Theorem12.lean:569-578`. It is `H_BailyLampert` divided by `GR ≥ 1`, which the docstring discloses. The paper also only cites this bound. Keep it, but list it in the header as "restatement of the premise", not as a result.

**N3. NIT: the "Lemma 2.1(1)" labels cover only the slice-rank part.** Locations: `OrderD.lean:23-24,126-128` and `ArcTensor.lean:25-27,285-288`. The paper's 2.1(1) also asserts `1 ≤ GR_F(T_{n,d}) ≤ SR_{F̄}` for every field `F`. That part is available only over F_q and only through `GeomRankD` (`simplexDFF_GR_bounds`). *Fix:* write "the `SR_{F̄}` bound of Lemma 2.1(1)".

**N4. NIT: `GeomRankD F 0` is uninhabited.** Location: `Theorem12.lean:77-85`. For `d = 0`, `sliceRank ≡ 0` (because `sInf ∅ = 0`) while nonzero `T` exist. It is harmless, but `Cdq_upper` (no `d` bound) is then vacuous at `d = 0`. *Fix:* document it, or add `1 ≤ d` to `Cdq_upper`.

**N5. NIT: the `simplexDFF_SR_ratio` docstring claims an explicit inequality the Lean does not state.** Location: `Theorem12.lean:326-327`. The docstring says the ratio is `≥ (dn+1)/(2n+1) → d/2`, but the Lean states only the ε-limit. *Fix:* add a one-line lemma `(dn+1)/(2n+1) ≤ SR_F/SR_{F̄}` (immediate from #11 and #14), or reword the docstring.

**N6. NIT: `simplexDFF_AR_limsup` is not phrased as a `limsup`.** Location: `OrderDFF.lean:431-440`. It is an ε-statement along coprime `m`. Combined with `simplexDFF_AR_le`, it gives `limsup = dn(dn+1)` only after observing that coprime `m` are unbounded (`m ≡ 1 mod dn`), which is trivial but left implicit. *Fix:* optionally state it with `Filter.limsup … atTop`, or add `∀ M, ∃ m ≥ M, Nat.Coprime m (d*n)`.

**N7. NIT: T_{n,d} is a coefficient array in one choice-made basis (`extBasis`).** Locations: `OrderDFF.lean:38-41,263`. The paper's `T_{n,d}` is a form, and SR of a form does not depend on the basis. The Lean does not prove basis-invariance of `sliceRank` (AR is basis-free by `card_zeroSet_coeffTensor`). This is mathematically harmless and is subsumed by fix S1(a).

**N8. NIT: universe of the quantified index types.** Locations: `Theorem12.lean:69,79,92` and the sup statements. Index types are `J : Fin d → Type`. This is harmless, since every finite format is equivalent to one in `Type 0`, and it makes the premises weaker. A one-line remark in the header would pre-empt reader doubt.

**N9. NIT: analytic-rank junk value at `d ≤ 1`.** Location: `Defs.lean:267-269`. When `Z = ∅`, `log 0 = 0` gives `AR = Σ|J s|`, which is 0 for `d = 1`. This makes `H_BailyLampert F 1 G` true by convention. There is no effect on Milestone 1, since every AR statement has `d ≥ 2`. Optionally note it in the docstring.

No MUST-FIX items.
