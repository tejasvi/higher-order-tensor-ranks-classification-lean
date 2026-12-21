> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T15 / Milestone 2b / round 1: statement faithfulness of Corollary 1.3(2) over finite fields

**Scope.** Corollary 1.3(2) (`cor:asymmetric-descent`) over finite fields only. The number-field half is out of scope.
**Files in scope.** `work_tr2/TensorRanksII/{DSum,Cor13bInfra,Cor13b}.lean`.
**Definitions also read.** `Defs.lean` (`HasSliceDecomp`, `sliceRank`, `baseChange`, `zeroSet`, `analyticRank`), `Cor13.lean` (`HasSliceDecompCounts`, `PhiD`), `Asym.lean` (`asymD`, `asym_sliceRank_exact`), `OrderD.lean` (the monomial family), `Thm11Sharp.lean` (`approxCaps`, `approxCaps_props`), and the signatures of `sliceRank_pos` / `ne_zero_of_sliceRank_pos` (`Theorem12.lean:123,139`) and `arcTensor_baseChange_decomp` (`ArcCover.lean:88`).
**Paper locations (`main.tex`).**
- Cor 1.3: l.118–131. Φ_d: l.119–126. Part (2): l.129.
- The asymmetric family T^{(p,q0)}_{n,d}: l.359–367. Its F̄-cover: l.371. Its F-cover: l.375. Its count: l.376–380.
- Proof of Cor 1.3(2): l.392–401. The d = 2 case is at l.392, the d ≥ 3 setup and single support at l.393, Case 1 at l.396, and Case 2 at l.397–401.

**Method.** I only read the files. I checked no proofs and built nothing. I took the clean compile and the standard axiom set as given.

## Summary verdict

**I found no MUST-FIX and no SHOULD-FIX issue.**

`cor13_part2` together with `Cor13bWitness` states Corollary 1.3(2) for every finite field. The statement is exact: the hypotheses, quantifiers, constants and the Φ_d function all match the paper. It uses no named premises.

I looked for junk-value and degenerate witnesses and found none:
- `∑ s = 0` cannot happen: it forces `T = 0`, and `T ≠ 0` is required.
- `∑ v` is positive by the hypotheses.
- Padding the decomposition with zero slices only increases Φ_d.
- The `Type 0` restriction on the index types, and the existentially chosen `Fintype`/`DecidableEq` instances, are harmless.

Every infrastructure lemma is mathematically correct. Three of them generalize the paper harmlessly: an arbitrary split of `I_N`, arbitrary caps `M`, and weaker constraints on the caps.

The four-way case split (d = 2 / single support / Case 1 / Case 2) produces legitimate witnesses. The Lean deviates from the paper in two ways:
- It takes n = 1 and lets q0 = K → ∞, where the paper fixes (p, q0) and lets n → ∞.
- The threshold mode is fixed at index d−1.

Both choices give members of the paper's family, up to a relabelling of modes, so they do not matter for an existential statement. The docstrings do not disclose them, though.

All findings are NITs: stale or wrong line citations, two docstrings that state more than their lemma proves, and some documentation gaps.

**Verdict counts (15 declarations): FAITHFUL 12, STRONGER (harmless generalization) 3, WEAKER 0, MISMATCH 0, VACUOUS 0.** The 6 definitions that enter the headline statement are all FAITHFUL.

## 1. Headline: `Cor13bWitness` and `cor13_part2`

`Cor13bWitness F d v ε` (Cor13b.lean:31) is:
```
∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r)) (_ : ∀ r, DecidableEq (J r)) (T : TensorD F J) (s : Fin d → ℕ),
  T ≠ 0 ∧ HasSliceDecompCounts (baseChange (algebraMap F (AlgebraicClosure F)) T) s ∧
  (∀ r, |(s r : ℝ) / ∑ r', (s r' : ℝ) - v r / ∑ r', v r'| < ε) ∧
  (1 - ε) * PhiD (fun r => (s r : ℝ)) < sliceRank T
```
`cor13_part2` (Cor13b.lean:836) is:
`(F) [Field F] [Fintype F] [DecidableEq F] {d} (hd : 2 ≤ d) (v) (hv : ∀ r, 0 ≤ v r) (hv1 : ∃ r, v r ≠ 0) (ε) (hε : 0 < ε) : Cor13bWitness F d v ε`.

| Paper ingredient (l.129) | Lean encoding | Assessment |
|---|---|---|
| F any finite field | `[Field F] [Fintype F]`, universe-polymorphic `F` | Exact. The extra `[DecidableEq F]` is harmless: every type has one classically, and the conclusion does not mention it. |
| d ≥ 2 (l.119) | `hd : 2 ≤ d` | Exact. |
| v ∈ ℝ≥0^d \ {0} | `hv`, `hv1` | Exact. Together they give `0 < ∑ v` (proved inline at Cor13b.lean:839). |
| ε > 0 | `hε` | Exact. |
| nonzero order-d tensor over F | `T : TensorD F J`, `J r` finite, `T ≠ 0` | Exact. `T ≠ 0` also forces every `J r` to be nonempty. |
| F̄-slice decomposition with mode counts s | `HasSliceDecompCounts (T_{F̄}) s` (Cor13.lean:118): exactly `s r` terms `v_{r,l}(i_r)·W_{r,l}(i)`, with `W_{r,l}` independent of `i_r` | Exact. These are genuine slices over `AlgebraicClosure F`. Zero slices are allowed, so the predicate is monotone in s and means "using s_r slices", as in the paper. The predicate is not too permissive: each term is a true slice, so Φ_d(s) is not under-counted. |
| max_r \|s_r/‖s‖₁ − v_r/‖v‖₁\| < ε | `∀ r, \|s_r/∑s − v_r/∑v\| < ε` | Exact. `∀ r` over a nonempty finite index is the same as `max_r`. `∑ s = ‖s‖₁` because s is ℕ-valued, and `∑ v = ‖v‖₁` under `hv`. |
| SR_F(T) > (1−ε)Φ_d(s) | `(1 - ε) * PhiD s < sliceRank T` | Exact. `sliceRank` (Defs.lean:57) is the infimum of genuine F-slice decomposition lengths (Defs.lean:50), and it is attained for d ≥ 1. It is not inflated, so the inequality is not made easier. `PhiD` (Cor13.lean:171) equals Φ_d (l.119–126): m = max√s_r = √s_d and R = Σ − m = ∑_{r≠d}√s_r. Ties for the maximum are handled. I checked Φ_2 = s_1 + s_2, Φ_3(1,1,4) = 8 and Φ_3(1,1,9) = 13. |

**Degeneracy checks.**
- *`∑ s = 0` (junk division).* If `∑ s = 0` then `s = 0`. The decomposition is then an empty sum, so `T_{F̄} = 0`, and `T = 0` because `algebraMap F F̄` is injective. This contradicts `T ≠ 0`. So the junk value `x/0 = 0` is never available. Without `T ≠ 0` and with ε > 1, `s = 0` would satisfy the direction clause; the `T ≠ 0` conjunct blocks this.
- *Individual `s r = 0`* is allowed, as in the paper (the single-support witness has s = e_{r0}).
- *Padding.* Padding with zero slices raises Φ_d, which is monotone in each coordinate. Part (1) (SR ≤ Φ_d(s) for every valid s) shows that the inequality is a real constraint. Padding is equally available in the paper's formulation.
- *Universe and instances.* An existential over `J : Fin d → Type` is at least as strong as one over any universe. The existentially chosen `Fintype` and `DecidableEq` instances are subsingletons. Neither `T ≠ 0`, nor `HasSliceDecompCounts`, nor `HasSliceDecomp` uses them: all sums run over `Fin d` and `Fin (s r)`. No exploit exists.
- *Analytic rank* does not appear in the statement. Any quirk in its definition (for example, its dependence on the contracted mode) can only affect the proof, and the proof is checked.

**Verdict: FAITHFUL.**

## 2. Verdict table

| # | Declaration (file:line) | Statement (core) | Paper / standard math | Verdict |
|---|---|---|---|---|
| 1 | `Cor13bWitness` (Cor13b.lean:31) | see §1 | Conclusion of Cor 1.3(2), l.129 | FAITHFUL |
| 2 | `cor13_part2` (Cor13b.lean:836) | see §1 | Cor 1.3(2), finite F | FAITHFUL |
| 3 | `cor13b_two` (Cor13b.lean:343) | `v ≥ 0, ∑v > 0, ε > 0 ⊢ Cor13bWitness F 2 v ε` | l.392 | FAITHFUL. The witness is `idD F 2 N` with `s_r = ⌊K v_r/‖v‖⌋` and `N = ∑ s`, as in the paper. |
| 4 | `cor13b_single` (Cor13b.lean:431) | `[NeZero d]`, `v r0 > 0`, `v r = 0` for `r ≠ r0` ⊢ witness | l.393 | FAITHFUL. The witness is `I_1` with s = e_{r0}, as in the paper. This lemma also holds for d = 1 and for any field. |
| 5 | `cor13b_case1` (Cor13b.lean:481) | `d ≥ 3`, `2·max√v ≤ ∑√v` ⊢ witness | l.396 | FAITHFUL. This is a legitimate instance (§4). |
| 6 | `cor13b_case2` (Cor13b.lean:610) | `d ≥ 3`, `0 < R := ∑_{r≠r*}√v_r < √v_{r*}` ⊢ witness | l.397–401 | FAITHFUL. `hcase` forces r* to be the unique maximizer, so the docstring's "r* a maximizing mode" is implied. |
| 7 | `hasSliceDecompCounts_dsum` (DSum.lean:180) | counts `s` for T1 and `t` for T2 ⊢ `s + t` for `dsum T1 T2` | standard | FAITHFUL. `dsum` (DSum.lean:148) is the block-diagonal sum: entries with all modes `inl` give T1, all `inr` give T2, and mixed entries give 0. The proof goes through `matAct` (DSum.lean:77, `(g·T)(i) = ∑_a ∏_r g_r(i_r,a_r) T(a)`), which preserves counts (DSum.lean:108), including when some index type is empty. |
| 8 | `analyticRank_dsum` (DSum.lean:298) | `2 ≤ d`, same contracted mode `r0` ⊢ `AR(T1⊕T2) = AR(T1) + AR(T2)` | additivity under direct sums, used at l.398 | FAITHFUL. It rests on `card_zeroSet_dsum` (DSum.lean:281), Z(T1⊕T2) ≅ Z(T1) × Z(T2), which is correct: set the other block's mode-r0 argument to 0. Dimensions add because `J1 s ⊕ J2 s` has card `|J1 s| + |J2 s|`. `d ≥ 2` ensures `#Z ≥ 1`, so the logarithms are defined. |
| 9 | `analyticRank_idD_ge` (DSum.lean:444) | `2 ≤ d` ⊢ `N − N·log(d−1)/log|E| ≤ AR_{r0}(I_N)` | l.397 | FAITHFUL. Matches the paper's bound. At d = 2 it gives AR ≥ N. |
| 10 | `card_zeroSet_idD_le` (DSum.lean:418) | `2 ≤ d` ⊢ `#Z_{I_N}(E) ≤ ((d−1)|E|^{d−2})^N` | l.397: #Z_{I_1} = q^{d−1} − (q−1)^{d−1} ≤ (d−1)q^{d−2} | FAITHFUL. This is the union bound applied to each of the N coordinates. |
| 11 | `hasSliceDecompCounts_idD` (DSum.lean:324) | any `c` with `∑ c = N` ⊢ `HasSliceDecompCounts (I_N) c` | l.397 uses (0,…,0,N) | STRONGER (harmless). Each term e_j^{⊗d} is a slice in any mode. |
| 12 | `hasSliceDecompCounts_asym` (Cor13bInfra.lean:31) | `d ≥ 3`, any `M`, `L0 ≠ 0` ⊢ `asymD` over F̄ has counts `∑_{i<M_r}(i+1)` | l.371: s_r = ∑_{i=1}^{M_r} i | STRONGER (harmless). There are no constraints on M or L0. It is specialized to K = `Extension F p L0`, σ = Frobenius and `extBasis`, which are exactly the witness's data. |
| 13 | `sliceRank_dsum_asym_ge` (Cor13bInfra.lean:57) | `d ≥ 3`, `M_{d−1}+1 ≤ L0`, `∑M = 2L0`, `L0 ≥ 2` ⊢ `L0(L0+1) + N ≤ SR_F(asymD ⊕ I_N)` | l.397–401 (F = F_q) | STRONGER (harmless). It needs only the last-mode cap and the sum, while the paper also asks p_r ∈ [1, q0−1] for every r. The proof route matches the paper: a coprime extension, AR additivity, then Lovett. |
| 14 | `PhiD_le` (Cor13bInfra.lean:138) | `∑√s ≤ A`, `∀r, 2√s_r − ∑√s ≤ B` ⊢ `Φ_d(s) ≤ A²/2 + B²/2` | — | FAITHFUL (correct). It is sharp: Φ_d = Σ²/2 + max(0, 2m−Σ)²/2, using m² + (Σ−m)² = Σ²/2 + (2m−Σ)²/2. `[NeZero d]` is needed for the maximum to exist. |
| 15 | `dir_close` (Cor13bInfra.lean:170) | `\|x_r − y_r\| ≤ η`, `y ≥ 0`, `Y > 0`, `dη ≤ Y/2` ⊢ `∑x > 0` and `\|x_r/X − y_r/Y\| ≤ 2(d+1)η/Y` | — | FAITHFUL (correct). X ≥ Y/2, and the numerator is at most ηY + Y·dη. |

Other lemmas I read, all correct: `hasSliceDecompCounts_of_finset`, `_baseChange` and `_add` (DSum.lean:30–66); `baseChange_dsum` and `baseChange_idD`; `sliceRank_idD_two_ge` (Cor13bInfra.lean:122); `approxCaps_ge` (Cor13bInfra.lean:216); `phi_caps_bound`, `case2_phi`, `mix_props`, `sq_close` and `dir_of_close` in Cor13b.lean.

**Definitions entering the headline**, all FAITHFUL:
- `HasSliceDecomp` and `sliceRank` (Defs.lean:50,57);
- `baseChange` (Defs.lean:116);
- `HasSliceDecompCounts` (Cor13.lean:118);
- `PhiD` (Cor13.lean:171).

The definitions `dsum`, `idD` (`∑_j e_j^{⊗d}`, DSum.lean:313) and `matAct` are standard and correct.

## 3. Construction (as far as the existential statement is concerned)

Because `cor13_part2` is existential, its faithfulness rests on its statement alone. For completeness:

- **d = 2** (`cor13b_two`). This is the paper's l.392 construction (I_N with s ≈ N·v/‖v‖₁). The lower bound SR_F(I_N) ≥ N comes from AR ≥ N plus Lovett.
- **Single support** (`cor13b_single`). This is the paper's l.393 construction (I_1, s = e_{r0}). The dispatch (`R = 0`) matches "v_1 = … = v_{d−1} = 0".
- **Case 1** (`cor13b_case1`).
  - The profile a_r = 2√v_r/∑√v is the paper's a_r = 2√v_r/(R_v + √v_d).
  - The mixing a' = (1−δ)a + δ(2/d) is the paper's a(δ).
  - The paper approximates a(δ) by p/q0 at fixed (p, q0) and lets n → ∞. The Lean takes **n = 1, q0 = K → ∞**, with p = `approxCaps a' K`, so that p_r ∈ [K a'_r − 1, K a'_r + d] and ∑p = 2K.
  - T^{(p,K)}_{1,d} is a member of the paper's family: p_r ≥ 1 because K a'_r > 6, the last cap is below K by `approxCaps_props`, and the caps sum to 2K. `asymD` with (M, L0) = (p, K) matches families (A)/(B)/(C) of l.362–366 (I checked `famValid` in OrderD.lean:45–53).
  - The Lean bounds Φ_d through `PhiD_le` and does not use the paper's branch argument √s_d < ∑_{r<d}√s_r. This is more robust, not weaker.
- **Case 2** (`cor13b_case2`).
  - The boundary profile is a_{r*} = 1 and a_r = √v_r/R. This is exactly the paper's Case-1 profile for v' with v'_{r*} = R², since 2√v'_r/(R + √v'_{r*}) = √v'_r/R.
  - The Lean then mixes, approximates and forms `asymD ⊕ I_N`, with N = ⌊K²Δ/(2R²)⌋. The paper's N is ⌊(Δ/v'_d)s'_d⌋. The two agree asymptotically, since s'_{r*} = p_{r*}(p_{r*}+1)/2 ≈ K²/2.
  - The slices of `I_N` are placed in mode r*, matching "N slices in mode d".
- **Threshold mode.** `asymD` always uses index d−1 as the threshold/contracted mode, whatever the maximizing mode is. The paper sorts v so that the threshold mode d carries the largest cap. The paper's family itself, however, does not require that: Thm 1.1(2) uses an arbitrary p ∈ [1, q0−1]^d. The Lean tensor is therefore a family member up to relabelling the modes. The hypothesis needed, M_{d−1} + 1 ≤ L0, holds because every a'_r < 1 − δ/3.

**Verdict: legitimate instances and harmless deviations.** The docstrings describe the witnesses correctly but do not mention the deviations (N5).

## 4. Premise check

- The signature of `cor13_part2` has no premise parameters: no `DerksenGStableRankD`, `H_Derksen_BaseChangeD`, `H_WW16_jointMix`, `H_Derksen_descent` or `H_BailyLampert`.
- `Cor13b.lean`, `Cor13bInfra.lean`, `DSum.lean` and `Asym.lean` contain no `H_`, `Derksen`, `axiom`, `sorry` or `opaque` token.
- The external lemmas it calls carry no premise parameters: `approxCaps`/`approxCaps_props` (Thm11Sharp.lean:96,101), `asym_sliceRank_exact`/`asymExt_baseChange`/`asym_AR_ge` (Asym.lean), `arcTensor_baseChange_decomp` (ArcCover.lean:88), `sliceRank_pos`/`ne_zero_of_sliceRank_pos` (Theorem12.lean:123,139), `analyticRank_le_sliceRank` (Defs.lean:535) and `sliceRank_baseChange_le`.
- Premise-taking theorems do exist in the imported files (ArcCover.lean:348–355, Thm11Sharp.lean:191, Theorem12.lean:298ff), but nothing on this path references them.
- With the reported axiom set `[propext, Classical.choice, Quot.sound]`, **`cor13_part2` is premise-free**, and the docstring's "No named premises" (Cor13b.lean:22, 835) is accurate.

## 5. Findings

1. **NIT. Wrong or stale paper line citations.**
   - Cor13b.lean:74 (`mix_props`) and Cor13b.lean:480 (`cor13b_case1`) cite `main.tex` line 393. Case 1 and the mixing a(δ) are at **l.396**; l.393 is the d ≥ 3 setup and the single-support case.
   - `cor13b_single` (Cor13b.lean:430) cites no line.
   - Cor13b.lean:8, 14, 832 and Cor13bInfra.lean:8 give the proof range as "392–397", and Cor13bInfra.lean:56 cites "line 397" for the SR lower bound. The Case 2 inequality and its conclusion are at l.398–401.
   - *Fix:* cite l.396 at :74 and :480, add "l.393" to the `cor13b_single` docstring, and use "392–401" (and "397–401" for `sliceRank_dsum_asym_ge`).

2. **NIT. A docstring states more than its lemma proves.** Cor13bInfra.lean:121 (`sliceRank_idD_two_ge`) says "`AR_F(I_N) = N` exactly". The Lean only proves `AR ≥ N`, via `analyticRank_idD_ge` with log 1 = 0, and then `N ≤ SR`. The equality is true mathematically but is not stated or proved. *Fix:* "since `AR_F(I_N) ≥ N` (`analyticRank_idD_ge`, `log(d−1) = 0`)".

3. **NIT. A docstring omits hypotheses, and its stated claim is false without them.** Cor13b.lean:168 (`ratio_lt`) reads "If Φ ≤ X + Q, 0 ≤ Q < εX and X ≤ S, then (1−ε)Φ < S". It omits `0 ≤ Φ` and `0 < ε`. Without `0 ≤ Φ` the claim fails: ε = 3, Φ = −10, X = 1, Q = 0, S = 1 gives (1−ε)Φ = 20 > S. The Lean statement does carry both hypotheses. *Fix:* add "`0 ≤ Φ`, `0 < ε`" to the docstring.

4. **NIT. Variable mismatch in a docstring.** Cor13b.lean:44 (`sq_close`) writes `(d + 2)²/K` and `K a + d`, but the statement uses `D`, with `1 ≤ D`. *Fix:* write `D` and mention `1 ≤ D`.

5. **NIT. Construction deviations are not disclosed.** The header (Cor13b.lean:14–20) says "Following `main.tex` lines 392–397", and the docstrings of `cor13b_case1` and `cor13b_case2` (Cor13b.lean:479, 608) describe the witnesses correctly. None of them says that:
   - (a) n = 1 and q0 = K → ∞, where the paper fixes (p, q0) and lets n → ∞;
   - (b) the threshold mode of `asymD` is always index d−1, not the maximizing mode, so in Case 2 the slices of `I_N` sit in mode r*, which may differ from d−1;
   - (c) N uses K² in place of s'_d.

   None of these affects the existential statement. *Fix:* add one sentence to the header listing (a)–(c), and note that T^{(p,K)}_{1,d} belongs to the paper's family after relabelling the modes.

6. **NIT. A header sentence is slightly too broad.** Cor13b.lean:22 says "`SR_F` is bounded below through analytic rank". In the single-support case the bound comes from `sliceRank_pos` (T ≠ 0 implies SR ≥ 1), not from analytic rank. *Fix:* "…through analytic rank (Lovett, proved) or, for `I_1`, positivity".

7. **NIT. Readability of the witness predicate, and small hypothesis omissions in docstrings.**
   - `Cor13bWitness` (Cor13b.lean:30–36) writes `∑ r', v r'` for ‖v‖₁, which is valid only when v ≥ 0. That hypothesis lives in `cor13_part2`, not in the definition. *Fix (optional):* note in the docstring that `∑ v = ‖v‖₁` assumes v ≥ 0. Optionally also add the derivable conjunct `0 < ∑ r, s r`, so readers can see that the direction clause never divides by zero. It currently follows from `T ≠ 0` only through injectivity of `F → F̄`.
   - DSum.lean:17 (header) and DSum.lean:443 (`analyticRank_idD_ge`) omit the hypothesis `d ≥ 2`. *Fix:* add "(d ≥ 2)".
