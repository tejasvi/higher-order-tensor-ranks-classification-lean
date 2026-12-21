> Release copy: absolute paths were made package-relative and internal build identifiers were removed; the content is otherwise unchanged.

# AUDIT T16 / Milestone 3: statement faithfulness of Lemma 4.2 (`lem:ncrk-descent`), Theorem 1.4(3), and the re-check of `ncrk_tight_scalarExt`

Auditor: independent and read-only. Nothing was built, run or modified. This report is the only file written.

**Paper:** `main.tex`, 689 lines.
- Slice rank: line 85. `crk`, compressions and `ncrk` over `F̄`: line 174. Theorem 1.4(2) tightness: line 184. Theorem 1.4(3): line 185. `M(x)y = B(x,y)` with `M(x) ∈ Mat_{c×b}`: line 191.
- Lemma 4.2: lines 452–458. The statement is at 453. The whole proof is one physical line, **457**; line 456 is `\begin{proof}` and line 458 is `\end{proof}`.
- Tightness witnesses: line 486. The proof of (3) is at line **488**, not 490 as the brief says. No Lean file cites either line.

**Lean** (`lean/TensorRanksII/`, read at 02:17Z; SHA-256 prefixes):
- in scope: `Defs` `8cad5f2a`, `NcrkDescent` `be27a521`, `NcrkLem42` `4c82183d`, `NcrkSlice` `0b67a864`, `NcrkTight` `edd66541` (`TightScalarExt` section, module and `ncrk_tight` docstrings);
- context: `NcrkDefs`, `NcrkPopcount` (`scalarExt`), `NcrkG`, `NcrkGBound`, the audits M1, M2 and M2b, and the M1/M2 responses (there is no M2b response file).

**Method:** I read every in-scope declaration line by line and compared it with the paper by hand. I re-derived:
- the `sz ↔ f` dictionary;
- the equivalence between an `F`-compression of `L` and an `F`-defined compression of `L_{F̄}`;
- "dimension equality ⇔ defined over `F`";
- the index conventions of `sliceMat`.

## Summary verdict

**PASS. The statements are faithful. There are 0 MUST-FIX, 1 SHOULD-FIX and 4 NIT findings.**

- **Slice rank.** `sliceRank` (Defs, unchanged since T15) is line 85 for `d = 3`.
- **Slice matrices.** `idx3`, `sliceMat`, `sliceL` and `sliceSp` give `M_a = (T(a,j,k))_{k,j} ∈ Mat_{c×b}`, `M(x) = ∑ x_a M_a` and `L = M(F^a)`, consistent with lines 174 and 191.
- **Lemma 4.2.** `lem_ncrk_descent` is Lemma 4.2, in an equivalent `F`-rational form: an `F`-compression of `L` of size `ncrk(L_{F̄})`.
- **"In particular" clause.** `sliceRank_le_ncrk` is the clause verbatim.
- **Theorem 1.4(3).** `sliceRank_le_gfun` and `sliceRank_le_gfun_le` are Theorem 1.4(3). Their hypothesis `∀ x ∈ F̄^a, rank M(x) ≤ r` is at least as strong as the paper's (it is equivalent via `gfun_mono`) and is not vacuous. `[PerfectField F]` is the only hypothesis beyond `[Field F]` and finiteness.
- **Tightness.** `ncrk_tight_scalarExt` now states the tightness at line 184 for `r = 0..4` over every field `F`, with `crk`/`ncrk` over `F̄`. The four `scalarExt_*` lemmas are correct over any extension `E/F`.
- **Previous round.** The M2b findings S1, S2, N1 and N3 are resolved.
- **Remaining issues.** Only documentation: six line references for the proof of Lemma 4.2 land on the `\begin{proof}`/`\end{proof}` lines instead of line 457 (S1), plus minor docstring points.

## Findings

### S1. SHOULD-FIX: six line references to the proof of Lemma 4.2 point at the LaTeX delimiters, not the text
**Where:**
- "`main.tex` line 456": `NcrkDescent.lean:16`, `NcrkDescent.lean:139`, `NcrkLem42.lean:80`, `NcrkLem42.lean:95`;
- "`main.tex` line 458": `NcrkSlice.lean:18`, `NcrkSlice.lean:61`.

**The problem.** In the final `main.tex`, line 456 is `\begin{proof}` and line 458 is `\end{proof}`. All the cited content is on line 457: submodularity of `f`, the maximal maximizer `U*`, "Galois descent shows `U*` and `W_{U*}` are defined over `F`", and "Adapted `F`-bases cover `T`". Earlier rounds (M1 S1, M2 S1, M2b S2) required final line references to be exact, so this is graded the same way. The miss is harmless for a reader, because it is off by one.

**Fix:** replace "line 456" and "line 458" with "line 457" at all six places. The module and theorem headers "lines 452–458" (`NcrkLem42.lean:8`, `:255`) are correct and stay as they are.

### N1. NIT: two more line references are imprecise
**Where:** `NcrkSlice.lean:43` and `NcrkSlice.lean:52`.

- **`sliceMat`, "(`main.tex` line 174)".** Line 174 only fixes the ambient `Mat_{c×b}`. The slice matrices `M(x)y = B(x,y)` are introduced at line 191; line 185 uses `M(x)` before that definition.
- **`sliceSp`, "(`main.tex` line 452)".** Line 452 is `\begin{lemma}\label{…}`; the phrase "slice-matrix space `L = M(F^a)`" is on line 453.

**Fix:** use "(`main.tex` lines 174, 191)" for `sliceMat` and "line 453" for `sliceSp`.

### N2. NIT: the `NcrkSlice` module docstring has two small inaccuracies
**Where:** `NcrkSlice.lean:12` and `NcrkSlice.lean:20-21`.

- **Universe.** It says "`J : Fin 3 → Type`", but the code is `{J : Fin 3 → Type*}` (`:31`), which is more general.
- **Attribution.** "`sliceRank_le_gfun`: … then `SR_F(T) ≤ g(r)`, and `g(r) ≤ 2r − s₂(r)`" assigns the second inequality to `sliceRank_le_gfun`. It is actually `sliceRank_le_gfun_le` (`:195`).

**Fix:** write "`J : Fin 3 → Type*`" and "`sliceRank_le_gfun` / `sliceRank_le_gfun_le`: …".

### N3. NIT: the Theorem 1.4(3) docstrings should record how `≤ r` relates to the paper's `max = r`
**Where:** `NcrkSlice.lean:181-182` and `:194`.

**The statement is fine.** The paper assumes `max_{x∈F̄^a} rank M(x) = r`; Lean assumes `rank M(x) ≤ r` for all `x ∈ F̄^a`.
- The paper's hypothesis implies Lean's for the same `r`, with the same conclusion. So the Lean theorem is at least as strong.
- Conversely, Lean's form follows from the paper's by monotonicity of `g`, so the two are equivalent.
- The hypothesis is never vacuous: `r = |J 1|` always satisfies it.

**Fix (optional):** add "(the paper assumes `max = r`; the `≤ r` form is equivalent because `g` is monotone, `gfun_mono`). Proof: `main.tex` line 488 (Lemma 4.2 + Part (2))".

### N4. NIT: the `lem_ncrk_descent` docstring could spell out the dictionary with the paper's `(p*, q*)`
**Where:** `NcrkLem42.lean:10-11` and `:255-256`.

**The statement is equivalent to the paper's.** Lean produces `F`-subspaces `U ≤ F^n` and `Y ≤ F^m` with `B(U) ⊆ Y` for `B ∈ L`. The paper produces an `F`-defined `(p*, q*)`-compression of `L_{F̄}`. The correspondence:
- **Lean to paper.** `(U ⊗ F̄, (Y ⊗ F̄)^⊥)` is an `F`-defined compression of `L_{F̄}`, with `p* = dim Y` (the codimension of `W`) and `q* = codim U`.
- **Paper to Lean.** `(U ∩ F^n, W^⊥ ∩ F^m)` recovers the Lean pair, with the same dimensions (`finrank_Fpts`).

This passage is immediate by linearity but not formalized. Only the `F`-rational form is used downstream (`sliceRank_le_ncrk`), and that is exactly what "adapted `F`-bases" needs.

**Fix:**
- Append to the docstring: "(`(U, Y)` is an `F`-compression of `L`; the paper's `F`-defined `(p*, q*)`-compression of `L ⊗ F̄` is `(U ⊗ F̄, (Y ⊗ F̄)^⊥)` with `p* = dim Y`, `q* = codim U`)".
- Optional: the lead-in at line 450 ("field-invariance of the minimal compression size") is not stated as an equation. The half `ncrk_F L ≤ ncrk(L_{F̄})` is a one-line corollary of `lem_ncrk_descent` and `ncrk_le_of_compression`. The other half is the unformalized `ncrk_{K̄} ≤ ncrk_K` already noted in `NcrkGBound`/`NcrkPopcount`, so nothing there is stale.

## Checks with no finding

**Lemma 4.2 machinery**
- **`exists_pivots`** (`NcrkDescent:30`) is reduced echelon form, as stated. Injectivity of `p` follows from the `δ` condition.
- **`inclF`, `Fpts`** (`:112`, `:127`) are `ι∘y` and `V ∩ F^m`, as `F`-subspaces.
- **`GalStable`** (`:136`) is `σ(V) ⊆ V` for all `σ ∈ Aut_F(F̄)`. This is equivalent to `σ(V) = V`, because the group is closed under inverses.
- **`finrank_Fpts`** (`:141`) states `dim_F(V ∩ F^m) = dim_{F̄} V`.
  - This is equivalent to "`V` is defined over `F`". An `F`-basis of `V ∩ F^m` stays `F̄`-independent, so `span_{F̄}(V ∩ F^m) ⊆ V` has full dimension.
  - `[PerfectField F]` is necessary. Without it, `V = F̄·(1, a)` with `a ∉ F`, `a^p ∈ F` is fixed by `Aut` but has `V ∩ F² = 0`.
  - `AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F` is `Gal(F̄/F)`; for perfect `F` the extension is Galois.
- **`imgSp`, `sz`** (`NcrkLem42:31`, `:62`). `imgSp L U` is the paper's `L(U)` and the least `Y` with `IsCompression L U Y`. `sz(U) = dim L(U) + (b − dim U)` and `f(U) = dim U + c − dim L(U)`, so `sz = b + c − f`.
  - Hence `min sz = ncrk ⇔ max f = b + c − ncrk`.
  - Submodularity of `sz` (`:81`) is supermodularity of `f`.
  - The greatest minimizer (`exists_greatest_minimizer`, `:96`) is the paper's "unique maximal maximizer" `U*`.
  - The module docstring (`:13-18`) describes this correctly.
- **`conjSub`, `sz_conjSub`** (`:127`, `:244`). `conjSub σ V = σ(V)`, and `sz(L_{F̄}, σU) = sz(L_{F̄}, U)` is "every `σ` preserves `f`".
- **`lem_ncrk_descent`** (`:257`).
  - `Fpts U*` and `Fpts L(U*)` have `F`-dimensions equal to the `F̄`-dimensions of `U*` and `L(U*)`.
  - `L(U*)` defined over `F` is the same as `W_{U*} = L(U*)^⊥` defined over `F`.
  - The size equals `ncrk(scalarExt F̄ L)`, which is the paper's `ncrk(L)` (line 174).
  - The boundary cases `p* = 0` or `q* = 0` are included.

**Slices and Theorem 1.4(3)**
- **`sliceRank`** (Defs `:50`, `:57`). A sum of `n` slices `v(i_r)·W(i)`, with `W` independent of `i_r`. On finite coordinate arrays every function is multilinear in coordinates, so this is line 85.
  - The `sInf` junk value 0 never fires for `d = 3` (`hasSliceDecomp_exists`).
  - All upper bounds here are proved by explicit decompositions.
- **`idx3`** (`:34`) is `(a,b,c) ↦ Fin.cons a (Fin.cons b (Fin.cons c _))`; `idx3_eta` confirms it.
- **`sliceMat T a k j = T(a,j,k)`** (`:44`): rows are mode `c` (`J 2`) and columns are mode `b` (`J 1`). Hence `M(x)_{kj} = ∑_a x_a T(a,j,k)`, which is `M(x)y = B(x,y)` (line 191) with `M(x) ∈ Mat_{c×b}` (line 174). Rank and slice rank are invariant under transposition and mode permutation, so no convention issue can arise.
- **`sliceL`, `sliceSp`** (`:47`, `:53`) are `x ↦ ∑ x_a M_a` and `M(F^a)`.
- **`sliceRank_le_of_compression`** (`:63`). Any `F`-compression `(U, Y)` of `M(F^a)` gives `SR_F(T) ≤ dim Y + codim U`, using `codim U` slices in mode `b` and `dim Y` slices in mode `c`, as the docstring says. No perfectness is assumed, correctly.
- **`mem_scalarExt_sliceSp`** (`:153`). Every element of `M(F^a) ⊗ F̄` is `M(x)` for some `x ∈ F̄^a`. This is the direction needed for `crk(L_{F̄}) ≤ r`.
- **`sliceRank_le_ncrk`** (`:175`): `SR_F(T) ≤ ncrk(scalarExt F̄ (sliceSp T))`. This is line 453's "in particular", verbatim.
- **`sliceRank_le_gfun_le`** (`:195`). It gives `gfun r ≤ 2r − (Nat.digits 2 r).sum = 2r − s₂(r)`; the natural-number subtraction never truncates. `gfun` was audited in M2.
- **`F̄`.** It is modelled as `AlgebraicClosure F`. The hypothesis of 1.4(3) is invariant under `F`-isomorphism of closures, and descent needs a Galois closure, so no generalisation is needed. This is consistent with M1 N2.

**Tightness re-check**
- **`scalarExt_bot`, `scalarExt_top_one`, `scalarExt_Alt3`, `scalarExt_dsumSp`** (`NcrkTight:428`, `:436`, `:443`, `:499`) are true as stated for every extension `E/F`. `scalarExt_dsumSp` holds even without finiteness. `Alt3` over `F` spans `Alt3` over `E`, because `alt3` is linear in `(u, s, t)` with entries in the prime field.
- **`ncrk_tight_scalarExt`** (`:522`): `∀ F, ∀ r ∈ {0,…,4}, ∃ m n : Type, Fintype, L ⊆ Mat(F)` with `crk(L_{F̄}) = r` and `ncrk(L_{F̄}) = g(r)`.
  - The witnesses `⊥`, `⊤ = F·E₁₁ ⊆ Mat_{1×1}`, `Alt₃`, `Alt₃ ⊕ E₁₁` and `Alt₃ ⊕ Alt₃` are line 486's.
  - The statement holds for every field, which is stronger than "every characteristic".
  - Together with `ncrk_scalarExt_algClosure_le_gfun`, it is the tightness at line 184 for `r ≤ 4`.
  - The bundled `Fintype` binders cannot produce junk, because `Fintype` is a subsingleton.
- **Docstrings.**
  - The module (`:7-21`), `ncrk_tight` (`:405-410`) and `ncrk_tight_scalarExt` (`:519-521`) docstrings are accurate.
  - `K`-rational and paper forms are clearly separated, and `r = 6` is marked as not formalized.
  - M2b S2 is fixed (`Alt₃` cites lines 415–419; the display is at 417). M2b N1 is fixed (`NcrkG:136-137`), and so is M2b N3 (`:280`, `:293`).

**Hygiene**
- Every use of `ncrk` has `[Fintype m]`. This covers `lem_ncrk_descent`, `exists_greatest_minimizer`, `sliceRank_le_ncrk` (`J r` finite) and `ncrk_tight_scalarExt`, so the M1 N1 junk value of `ncrk` is avoided.
- The `DecidableEq` instances are subsingletons and unused in statements, so they are harmless.
- `F`, `J` and `m n` are universe-polymorphic, except for `m n : Type` in existentials, where that costs nothing.
- There is no overclaim anywhere.

## Paper item → Lean declaration

| Paper item (`main.tex` line) | Lean declaration (file:line) | Verdict |
|---|---|---|
| Slice rank `SR_F` (85), `d = 3` | `HasSliceDecomp`, `sliceRank` (Defs:50, :57) | FAITHFUL |
| `F̄`; `L ⊗_F F̄` (83, 174, 461) | `AlgebraicClosure F`; `scalarExt` (NcrkPopcount) | FAITHFUL (context) |
| Index `(a,b,c)` | `idx3` (NcrkSlice:34) | FAITHFUL |
| Slice matrices `M_a`, `M(x) = ∑ x_a M_a ∈ Mat_{c×b}` (174, 185, 191) | `sliceMat`, `sliceL` (:44, :47) | FAITHFUL; ref imprecise (N1) |
| `L = M(F^a)` (453) | `sliceSp` (:53) | FAITHFUL; ref (N1) |
| Galois descent: `U*`, `W_{U*}` defined over `F` (457) | `GalStable`, `Fpts`, `inclF`, `finrank_Fpts`, `exists_pivots` (NcrkDescent:136, :127, :112, :141, :30) | FAITHFUL; refs 456→457 (S1) |
| `L(U)`, `f(U)`, supermodularity (457) | `imgSp`, `sz = b+c−f`, `sz_sup_add_sz_inf_le` (NcrkLem42:31, :62, :81) | FAITHFUL; ref (S1) |
| Unique maximal maximizer `U*` (457) | `exists_greatest_minimizer` (:96) | FAITHFUL; ref (S1) |
| `σ` preserves `f` (457) | `conjSub`, `sz_conjSub` (:127, :244) | FAITHFUL |
| Lemma 4.2: `F`-defined `(p*,q*)`-compression, `p*+q* = ncrk(L)` (453) | `lem_ncrk_descent` (:257) | FAITHFUL (equivalent `F`-rational form; N4) |
| "Adapted `F`-bases cover `T`" (457) | `sliceRank_le_of_compression` (NcrkSlice:63) | FAITHFUL; ref 458→457 (S1) |
| Lemma 4.2 "in particular": `SR_F(T) ≤ ncrk(L)` (453) | `sliceRank_le_ncrk` (:175), with `mem_scalarExt_sliceSp` (:153) | FAITHFUL |
| Thm 1.4(3): `SR_F(T) ≤ g(r)` (185; proof 488) | `sliceRank_le_gfun` (:183) | FAITHFUL (`≤ r` hypothesis, at least as strong; N3) |
| Thm 1.4(3): `g(r) ≤ 2r − s₂(r)` (185) | `sliceRank_le_gfun_le` (:195) | FAITHFUL; module doc attribution (N2) |
| Tightness for `r = 0..4`, every characteristic (184, 486) | `ncrk_tight_scalarExt` (NcrkTight:522), `scalarExt_bot`/`_top_one`/`_Alt3`/`_dsumSp` (:428, :436, :443, :499) | FAITHFUL (every field `F`) |
| `K`-rational tightness witnesses | `ncrk_tight` (:411) and module docstring | FAITHFUL; docstrings accurate after M2b |
| Tightness at `r = 6` (`X(2,5)`) (184, 486) | none | NOT FORMALIZED; correctly disclosed |
