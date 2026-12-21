> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T15 / Milestone 2 / round 1: statement faithfulness

**Scope.** Theorem 1.1(1) over perfect `F`, Theorem 1.1(2) over finite fields, Corollary 1.3(1).
**Files.** `work_tr2/TensorRanksII/{Weighted,ArcCover,Asym,Thm11Sharp,Cor13}.lean`. For definitions I also read
`Defs.lean`, `ArcTensor.lean` and `OrderD.lean`.
**Paper.** `main.tex`. Thm 1.1 is at lines 99–114, with C(α) at 102. Cor 1.3 is at 118–131, with Φ_d at 121–126 and (1) at 128. LP_α is at 332–336.
The proof of Thm 1.1 is at 338–387: Case 1 at 343, Case 2 at 348, part (2) at 357, the asymmetric family at 359–367, its cover at 371 and its count at 376.
The proof of Cor 1.3 is at 389–403.
**Method.** I only read the files. I checked no proofs and built nothing.

## Summary verdict

**I found no MUST-FIX issue.** All 12 headline statements say what the paper says. Some are harmless generalizations:
d ≥ 1 instead of d ≥ 2; an arbitrary `σ ∈ Gal` instead of a generator; weaker constraints on the caps; the case boundary included.
None is weaker, vacuous or mismatched. The three named premises are labelled as `def`/`structure` and never as `axiom`.
They are mutually consistent:

* `H_WW16_jointMix` is the "if" direction of Wang–Wang 2016, Thm 3.1, which covers uniform distributions. I checked it at d = 0, 1, 2 and at the boundary of the mean condition, and it is true.
* `DerksenGStableRankD F d` is inhabited for every d ≥ 1, over any field, by the LP-infimum.
* `H_Derksen_BaseChangeD` is then a single mathematical proposition: Derksen's base-field invariance for perfect `F`.

There is one SHOULD-FIX item. `DerksenGStableRankD` is presented as a "named premise / cited classical result", but in fact it is a definition by the LP formula with no Derksen content.
Lean never constructs an inhabitant of it, so non-vacuity is not machine-checked. Non-vacuity is not automatic either: `DerksenGStableRankD F 0` is empty.
The remaining items are NITs: stale line references, small docstring inaccuracies, and premise-minimality remarks.

Verdict counts: **FAITHFUL 9, STRONGER (harmless generalization) 3, WEAKER 0, MISMATCH 0, VACUOUS 0.**

## Headline theorems

| Declaration (file:line) | Lean statement (core) | Paper claim | Verdict | Reason |
|---|---|---|---|---|
| `thm11_part1` (Weighted.lean:485) | `[NeZero d] (DF : DerksenGStableRankD F d) (hWW : H_WW16_jointMix d) (hα : ∀ r, 0 < α r) (T : TensorD F J) : (sliceRank T : ℝ) ≤ Calpha α * DF.rkG α T`, with `F` perfect | Thm 1.1(1), l.105–108: SR_F(T) ≤ C(α) rk^α_{G,F}(T) for d ≥ 2, F perfect, α > 0 | FAITHFUL | Here rk_G is the LP-infimum over G(F), as in l.332–336. Allowing d ≥ 1 is a harmless generalization. Includes T = 0. |
| `thm11_part2` (Thm11Sharp.lean:188) | `[Fintype F] [NeZero d] DF Dbar hBC hWW hα : (∀ J … T, T ≠ 0 → SR T / DF.rkG α T ≤ Calpha α) ∧ (∀ ε > 0, ∃ J … T, T ≠ 0 ∧ Calpha α - ε < SR T / DF.rkG α T)` | Thm 1.1(2), l.109–112: sup_{T≠0} SR_F/rk^α_{G,F} = C(α) over F_q (number fields are out of scope) | FAITHFUL | This is exactly the ε-characterization of the sup. There is no division by zero: `rkG_pos` gives rk > 0 for T ≠ 0. If rk were 0 the second conjunct would fail, so it cannot be satisfied degenerately. Quantifying over `J : Fin d → Type` with `Fintype` covers every format F^{a_1×…×a_d}. |
| `cor13_part1` (Cor13.lean:314) | `[NeZero d] (hd : 2 ≤ d) DF Dbar hBC hWW (T : TensorD F J) (s : Fin d → ℕ) (hT : HasSliceDecompCounts (baseChange (algebraMap F F̄) T) s) : sliceRank T ≤ ⌊PhiD (s ·)⌋₊` | Cor 1.3(1), l.128 | FAITHFUL | `PhiD` equals Φ_d, including ties (see below). "Exactly s_r slices" is equivalent to "using s_r slices" because zero slices are allowed. `⌊·⌋₊` is the ordinary floor on ℝ≥0. |
| `sliceRank_le_case1` (Weighted.lean:337) | `hWW, hα, 2 * Malpha α ≤ Salpha α, IsFracCoverD (suppD T) w ⊢ SR T ≤ Salpha α / 2 * lpObjD α w` | Case 1, l.343–346 (M_α ≤ S_α/2) | FAITHFUL | It is stated per cover with g = 1; combined with `sliceRank_glActD_eq` it gives the paper's bound. It holds over any `CommRing`. |
| `sliceRank_le_case2` (Weighted.lean:379) | `hα, Salpha α ≤ 2 * Malpha α, cover ⊢ SR T ≤ Malpha α * lpObjD α w`, with no premise | Case 2, l.348–354 (strict M_α > S_α/2) | STRONGER | Lean includes the boundary. The random point differs from the paper's (α_r⁻¹/M instead of α_r⁻¹/∑_{j≥2}α_j⁻¹), but the conclusion is the same. |
| `sliceRank_le_Calpha_lp` (Weighted.lean:444) | `hWW, hα, cover ⊢ SR T ≤ Calpha α * lpObjD α w` | Combines both cases | FAITHFUL | — |
| `sliceRank_glActD_eq` (Weighted.lean:145) | `(hg : ∀ r, IsUnit (g r)) : sliceRank (glActD g T) = sliceRank T` | Implicit at l.343 ("cover g·T over F") | FAITHFUL | G = ∏ GL acts by `glActD`, which is a left action (`glActD_glActD`, `glActD_one`). |
| `rkG_arcTensor_le` (ArcCover.lean:348) | `K/F` Galois with `finrank = L0` and `σ` generating Gal; `∑ idx ≥ L0`, `idx ≤ cap ≤ L0`; `DF Dbar hBC hα ⊢ DF.rkG α (arcTensor idx cap σ bK) ≤ ∑ r, α r * ∑_{i<cap r} (i+1)` | l.371: rk^α_{G,F} ≤ ∑ α_r s_r with s_r = ∑_{i=1}^{M_r} i | FAITHFUL | ∑_{i<M}(i+1) = ∑_{i=1}^{M} i. It uses the nontrivial direction of base change (F ≤ F̄). |
| `rkG_le_of_decompCounts` (Cor13.lean:125) | `DF Dbar hBC (hT : HasSliceDecompCounts (T_{F̄}) s) hα ⊢ DF.rkG α T ≤ ∑ α r * s r` | l.390 | FAITHFUL | — |
| `asym_sliceRank_exact` (Asym.lean:181) | `d ≥ 3`, `M_{d-1}+1 ≤ L0`, `∑ M = 2L0`, `L0 ≥ 2`, any `σ ∈ Gal(F_{q^{L0}}/F_q)`, any basis `⊢ sliceRank (asymD M L0 σ bK) = L0(L0+1)` | l.375–380: SR_F(T^{(p,q0)}) = L0(L0+1) | STRONGER | The paper requires σ to be a generator and p_r ∈ {1..q0−1} for all r. Lean allows any σ and constrains only the last cap. No premises are used. |
| `asym_count` (Asym.lean:66) | `#zeroSet_{d-1}(asymD M L0 τ bL) ≤ Casym · |L|^{L0 − M_{d-1} − 1 + R_in}` with `Casym = ∏_{s≠d-1}(M_s+1)·(d−2)^{L0+1}`, for any `τ` and a basis of size `L0` | l.376–378: #Z(E) ≤ C′ Q^{(2L0−M_d)+R_in−(L0+1)} with the same C′ | STRONGER | The exponents agree because M_d ≤ L0−1. `odRin` = ∑_{s≠rl} #{μ : i_s(μ)=0} = R_in. Lean needs weaker cap hypotheses. |
| `exists_glAct_cover` (Cor13.lean:38) | `∀ v : Fin k → J → K, ∃ g C, IsUnit g ∧ C.card ≤ k ∧ ∀ l a, a ∉ C → ∑ b, g a b * v l b = 0` | Implicit at l.390 | FAITHFUL | This is standard linear algebra: extend a basis of the span. |

## Definitions

* **`Malpha`/`Salpha`/`Calpha`** (Weighted.lean:287–293). `Calpha = max (⨆ r, α_r⁻¹) (∑ α_r⁻¹ / 2)`. For d ≥ 1 the `⨆` over the finite type `Fin d` is the maximum. This matches C(α) at l.102. **OK.**
* **`glActD`** (Weighted.lean:57). `(g·T)(i) = ∑_j ∏_r g_r(i_r,j_r) T(j)` is the action of g_1⊗…⊗g_d on coefficient arrays. Whether the action is co- or contravariant does not matter, because the infimum runs over the whole group. **OK.**
* **`suppD`, `IsFracCoverD`, `lpObjD`** (Weighted.lean:165–173). `{i | T i ≠ 0}`; `w ≥ 0` with `∑_r w_r(i_r) ≥ 1` on S; `∑_r α_r ∑_j w_r(j)`. Weights are real. The paper's "min over w" is folded into the joint infimum in `DerksenGStableRankD`, which is equivalent. **OK** against l.336.
* **`PhiD`** (Cor13.lean:170). With t_r = √s_r, T = ∑ t_r, m = ⨆ t_r, Lean defines PhiD as `T²/2` if `m ≤ T − m` and `m² + (T−m)²` otherwise.
  * After the paper's permutation (s_d = max s_r), √ is monotone, so √s_d = max_r √s_r = m and ∑_{r<d} √s_r = T − m.
  * Ties: T − m is "sum minus the maximal value". It does not depend on which maximizer is put in position d.
  * Boundary: equality goes to the first branch in both definitions, and both formulas give 2m² there.
  * Values: m² = s_d.

  So PhiD equals Φ_d exactly on ℝ≥0^d. On negative inputs √ is clamped, which is irrelevant here. **OK.**
* **`HasSliceDecompCounts`** (Cor13.lean:117). Exactly `s r` slices `v r l (i r) * W r l i` in mode r, with `W r l` independent of `i r`. "Exactly" is equivalent to "at most" because v = 0 is allowed. **OK** against l.128.
* **`asymD` / family** (Asym.lean:32; OrderD.lean:51). Taking `rl = d−1` (paper mode d) and θ = `L0 − M rl`, I checked `famValid` against l.363–365:
  * (A): `i_rl = 0`, `S ≥ L0`; one copy if z = 0, otherwise copies ℓ with ℓ + θ ≤ S, i.e. t(i) copies.
  * (B): all `i_r ≥ 1` and `∑ i_r = L0`; the caps are enforced by `Fin (M r + 1)`.
  * (C): `θ ≤ S ≤ L0−1`, `z ≥ 1`, `L0 − S ≤ i_rl ≤ M rl`.

  The copy index `Fin (L0+2)` is large enough: S ≤ 2L0 − M_rl gives t ≤ L0+1. z is computed on the modes r ≠ rl, as in the paper. Prefix sums and factors in `ArcTensor.facL` match l.244–252. **OK.**
* **Sharpness with n = 1 and q0 = N → ∞.** The paper's tensor depends on (p, q0, n) only through M_r = p_r n and L0 = q0 n. Taking n = 1 and (p, q0) = (⌊N a⌋-adjusted, N) is a member of the same family, and the two-step limit (n→∞, then η→0) is replaced by a single limit N→∞ with p/N → a. Because `thm11_part2` is existential, the choice of witness cannot affect faithfulness. This is **legitimate**. See finding 5 for one edge case, where p_r = 0 for a non-last mode lies outside the paper's stated parameter range but inside the range Lean proves.

## Named premises

### `H_WW16_jointMix d` (Weighted.lean:323)
`∀ a, (∀ r, 0 < a r) → (∀ r, 2 a_r ≤ ∑ a) → ∃ μ prob. on ℝ^d, (∀ r, μ.map (·r) = cond volume (Icc 0 (a r))) ∧ ∀ᵐ x ∂μ, ∑ x_r = (∑ a)/2`.

* **(a) Faithful.** WW16, Thm 3.1 says that uniform distributions on intervals of lengths a_i are jointly mixable iff ∑ a_i ≥ 2 max a_i. The Lean premise is the "if" direction for [0, a_r]. The centre (∑ a)/2 is forced, since it is the sum of the means.
* **(b) True as stated.**
  * d = 0: Dirac measure on the one-point space.
  * d = 1: the hypothesis 2a ≤ a is impossible, so the statement is vacuous.
  * d = 2: the hypothesis forces a_1 = a_2 = a, and the law of (U, a−U) works because `cond volume (Icc 0 a)` is symmetric.
  * Boundary 2a_r = ∑a, e.g. (1, ½, ½): take U_2 = U_3 = (1−U_1)/2.
  * `cond volume (Icc 0 a)` = (ofReal a)⁻¹ • volume|_{[0,a]} is the uniform probability for a > 0. `x ↦ x r` is measurable.
* **(c)** The premise is used only with ∑a = 2 and a ≤ 1. Stating the general form costs nothing.
* **(d)** It is a `def … : Prop` and is labelled a named premise.
* **(e)** It is a theorem, so it is consistent with everything else.

### `DerksenGStableRankD F d` (Weighted.lean:462)
The structure is `rkG` plus two fields:
* `rkG_lp_approx`: ∀ ε>0 ∃ g ∈ ∏GL(F), ∃ w covering supp(g·T), LP < rkG + ε;
* `rkG_le_lp`: rkG ≤ LP for every such (g, w).

* **(a)** For α > 0 the two fields force `rkG α T = inf_{g∈G(F), w} LP_α(w)`, which is exactly the formula at l.334–336. So the structure is a faithful *definition* of the quantity the paper calls rk^α_{G,F}.
  The identification with Derksen's own definition (via one-parameter subgroups over F) is the paper's citation and is not formalized. That is unavoidable, but the docstrings do not say so (finding 1).
* **(b, e) Inhabited, so the premise is consistent, for every d ≥ 1 over any field.** Take `rkG := sInf {lpObjD α w | g units, w covers supp(g·T)}`.
  * The set is nonempty: g = 1 and w ≡ 1 give ∑_r w_r(i_r) = d ≥ 1.
  * For α > 0 the set is bounded below by 0, so `csInf_le` and `exists_lt_of_csInf_lt` give the two fields.
  * Edge cases: T = 0 gives 0; an empty `J r` gives 0.
  * **For d = 0 the structure is empty.** A nonzero order-0 tensor has a nonempty support, and the empty sum 0 is never ≥ 1, so `rkG_lp_approx` fails. Every theorem that consumes it has `[NeZero d]`, so nothing in scope is vacuous for this reason (`rkG_rankOne_le` lacks `NeZero` but is only used under it).
  * `[PerfectField F]` is never used by the fields.
* **(c)** For `Dbar` only `rkG_le_lp` is used. Asking for the full structure is harmless because it is inhabited.
* **(d)** It is a `structure`, labelled as a "named interface", and is not an axiom.

### `H_Derksen_BaseChangeD DF Dbar` (ArcCover.lean:337)
`∀ α J T, (∀ r, 0 < α r) → DF.rkG α T = Dbar.rkG α (baseChange (algebraMap F (AlgebraicClosure F)) T)`.

* **(a)** By uniqueness, this says inf_{G(F)} LP_α(supp(g·T)) = inf_{G(F̄)} LP_α(supp(g·T_{F̄})) for perfect F. That is Derksen's base-field invariance combined with the LP characterization over F and over F̄, which is what the paper cites at l.89 and l.332.
* **(b)** I believe it is true. It is Der22's invariance theorem for perfect fields. Edge cases: T = 0 and an empty `J r` give 0 = 0; the d = 0 instances are vacuous.
* **(c)** Only `≤` (F ≤ F̄) is used, and that is the nontrivial direction. The `≥` direction holds trivially, because G(F) ⊆ G(F̄) and supports are preserved under injective base change. So stating equality adds no strength.
* **(d)** It is a `def … : Prop`.
* **(e)** It is jointly satisfiable with the other two premises (see above).

## Findings

1. **SHOULD-FIX: Weighted.lean:458–477, together with the header at Weighted.lean:33–42 and the docstrings at ArcCover.lean:343–347, Thm11Sharp.lean:23, Cor13.lean:24.**
   **Problem.** `DerksenGStableRankD` is introduced as "Derksen's weighted G-stable rank … (named premise, cited classical result)". But it carries no Derksen content: its fields pin `rkG` to the LP-infimum, which exists over every field. No inhabitant is constructed, so the consistency of the premise set is argued only informally. This matters because `DerksenGStableRankD F 0` is in fact empty.
   **Fix.**
   * Add `noncomputable def DerksenGStableRankD.lp (F) [Field F] [PerfectField F] (d) [NeZero d] : DerksenGStableRankD F d`, with `rkG := sInf {…}` and the two fields proved by `csInf_le` and `exists_lt_of_csInf_lt`. Preferably, replace the parameters `DF`/`Dbar` everywhere by `.lp`, so that the only premises are `H_WW16_jointMix` and `H_Derksen_BaseChangeD (.lp F) (.lp F̄)`.
   * Reword the docstrings: "rkG is *defined* by the LP formula of main.tex l.334–336; by [Der22] it coincides with Derksen's rk^α_{G,F}. This identification is not formalized."
2. **NIT: Weighted.lean:442–443.** The docstring of `sliceRank_le_Calpha_lp` says joint mixability is "used only when max_r 1/α_r < ½∑". The proof splits on `le_total (2*M) S`, so at equality Case 1 (and the premise) may be used. The premise is required unconditionally anyway. **Fix:** say "used in the case 2M_α ≤ S_α".
3. **NIT: Thm11Sharp.lean:23–24.** The header says `H_WW16_jointMix` is used "for rk^α_G(T) > 0". It is also used for the upper-bound conjunct, via `thm11_part1`. Moreover, positivity follows from the LP fields alone: for T ≠ 0 every cover has LP ≥ min_r α_r. **Fix:** reword. Optionally prove `rkG_pos` from `rkG_lp_approx`, so the lower-bound conjunct does not depend on WW16.
4. **NIT: ArcCover.lean:334–336 versus Weighted.lean:42, ArcCover.lean:21, Cor13.lean:123.** The Der22 citations are inconsistent: "Thm 2.5" in one place; "Thms 2.4, 2.5, 4.4, Cor 4.2" in another; "Thm 2.5, §3.1, Prop 3.6" in a third. **Fix:** harmonize them with the paper. Optionally weaken `H_Derksen_BaseChangeD` to the `≤` actually used and prove `≥`. This is not needed for soundness.
5. **NIT: Thm11Sharp.lean:17–21, 91–96.** `approxCaps` takes p_r = ⌊N a_r⌋ for r ≠ d−1. This can be 0 when N a_r < 1, which can happen for large ε because N's lower bound does not involve 1/min a_r. The witness is then outside the paper's parameter range p_r ∈ {1..q0−1}. The theorem is unaffected, since `asym_sliceRank_exact` and `rkG_arcTensor_le` hold for such caps. **Fix:** note this in the header, or add `1/min_r a_r` to the choice of N at Thm11Sharp.lean:257.
6. **NIT: stale `main.tex` line references.** The actual lines are:

   | Item | Lean cites | Actual |
   |---|---|---|
   | C(α) (Weighted.lean:292) | 101 | 102 |
   | M_α/S_α (Weighted.lean:286,289) | 338 | 341 |
   | Case 1 (Weighted.lean:26,319,334) | 341 | 343 |
   | `thm11_part1` (Weighted.lean:481) | 104–107 | 105–108 |
   | `thm11_part2` (Thm11Sharp.lean:9,183) | 108–110, 356–393 | 109–112, 357–387 |
   | Cor 1.3 (Cor13.lean:8,309) | 114–128 / 127–128, 395–397 | 118–131 / 128, 389–391 |
   | rk_G cover (ArcCover.lean:12,21,345) | 391 | 371 |
   | Cor13.lean:19,22,123,187 | 396 | 390 |
   | Asym.lean:15,65,98 | 387 | 376–378 |
   | Asym.lean:19,180 | 387–389 | 375–380 |
   | Asym.lean:8 | 359–390 | 359–387 |

   **Fix:** update the references.
7. **NIT: Weighted.lean:462.** The `[PerfectField F]` parameter of `DerksenGStableRankD` is not used by any field. In effect the Lean `thm11_part1` holds over any field, for the LP-infimum quantity. **Fix:** add a docstring remark that perfectness enters only through the informal identification with Derksen's rank and through `H_Derksen_BaseChangeD`.
8. **NIT: Cor13.lean:12–14 and 168–169.** The `PhiD` docstrings use `T` for ∑√s_r, which shadows the tensor `T` in the same file. **Fix:** rename it, e.g. to `Σ`.
9. **NIT: Thm11Sharp.lean:75.** `rkG_rankOne_le` has no `[NeZero d]`. It is vacuous for d = 0, where `DerksenGStableRankD` is empty. This is harmless; mention it in the docstring or add the instance.

No header or docstring in scope claims number-field sharpness or Cor 1.3(2).
