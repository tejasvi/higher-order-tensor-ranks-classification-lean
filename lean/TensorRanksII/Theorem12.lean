/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.OrderDFF

/-!
# Theorem 1.2(1)–(2) over finite fields: the consequences (`main.tex` lines 137–160, 309–315)

`TensorRanksII.OrderDFF` proves, with **no named premises**, `SR_{F_q}(T_{n,d}) = dn(dn + 1)`,
`SR_{F̄_q}(T_{n,d}) ≤ dn(2n + 1)` and the analytic-rank bound `(eq:ord-d-AR)` over every `F_{q^m}`
with `gcd(m, dn) = 1`. This file derives the remaining finite-field assertions of Theorem 1.2(1)–(2).

## Named premises (cited classical results, never axioms)

Every result that is cited in `main.tex` and not formalized here enters as an explicit hypothesis
of the theorems that use it:

* `H_Derksen_descent F d` — Derksen's descent inequality `SR_F(T) ≤ (d/2) SR_{F̄}(T)` for order-`d`
  tensors over the perfect field `F` ([Der22, Theorem 2.5, Corollary 3.7, Proposition 4.9];
  `main.tex` lines 89 and 313).
* `GeomRankD F d` — a function `GR` on order-`d` tensors over `F` with the two properties of the
  geometric rank of Kopparty–Moshkovitz–Zuiddam that the paper uses: `GR(T) ≥ 1` for `T ≠ 0`, and
  `GR(T) ≤ SR_{F̄}(T)` ([KMZ23, Theorem 4.1]; `main.tex` lines 86 and 89). Every statement about `GR`
  below holds for every such function, in particular for the geometric rank.
* `H_BailyLampert F d G` — `AR_{F_q}(T) ≤ (d - 1) GR(T)` ([BL25, Theorem 2.5(2)]; `main.tex`
  lines 89 and 315). It is used only for the upper bound `C_d(q) ≤ d - 1`, which is exactly this
  premise.

## Results

* `simplexDFF_AR_ge_base`: `(eq:ord-d-AR)` at `m = 1`, i.e. over `F_q` itself (no premises).
* `simplexDFF_sliceRank_algClosed_ge` (Derksen): `2n(dn + 1) ≤ SR_{F̄_q}(T_{n,d})`.
* `cd_upper` (Derksen), `cd_lower` (no premises), `cd_eq_half` (Derksen):
  `c_d(F_q) = sup_{T ≠ 0} SR_{F_q}(T) / SR_{F̄_q}(T) = d/2` for every `d ≥ 2`, stated as
  "`≤ d/2` for every nonzero `T`" plus "`> d/2 - ε` for some nonzero `T`, for every `ε > 0`".
  `simplexDFF_SR_ratio` (no premises) shows the family `T_{n,d}` approaches `d/2`.
* `ar_upper` (Derksen), `simplexDFF_AR_ratio` (no premises), `sup_AR_SR_eq_half` (Derksen):
  `sup_{T ≠ 0} AR_{F_q}(T) / SR_{F̄_q}(T) = d/2` for `d ≥ 3`.
* `simplexDFF_GR_bounds` (`GeomRankD`): `1 ≤ GR(T_{n,d}) ≤ dn(2n + 1)`.
* `simplexDFF_amplitude` (`GeomRankD`): `(dn(dn + 1) - GR(T_{n,d})) / GR(T_{n,d}) ≥ (d - 2)n / (2n + 1)`.
  Here `dn(dn + 1) = limsup_m AR_{F_{q^m}}(T_{n,d})` is proved in `OrderDFF`
  (`simplexDFF_AR_le`, `simplexDFF_AR_limsup`); the identification
  `liminf_m AR_{F_{q^m}}(T) = GR(T)` is the Lang–Weil argument of `main.tex` line 315 and is **not**
  formalized, so the amplitude statement of the paper follows from this theorem only together with
  that cited fact.
* `Cdq_lower` (`GeomRankD`, otherwise no premises): `d/2 ≤ C_d(q) = sup_{T ≠ 0} AR_{F_q}(T) / GR(T)`;
  `Cdq_upper` (`H_BailyLampert`): `C_d(q) ≤ d - 1`.

## Scope

Only the finite-field parts of Theorem 1.2 are formalized. The number-field assertions of part (1),
part (3) (integral tensors and prime reductions), the Lang–Weil identification of the limit
inferior, and the Baily–Lampert bound are not formalized. Analytic rank contracts the last mode
`⟨d - 1, _⟩` in the lower bounds; the upper bounds `ar_upper` hold for every contracted mode.
-/

open scoped BigOperators

namespace TensorRanksII

section Premises

/-- **Named premise** (Derksen's descent inequality; [Der22, Theorem 2.5, Corollary 3.7,
Proposition 4.9], `main.tex` lines 89, 313). For every order-`d` tensor `T` over `F`,
`SR_F(T) ≤ (d/2) SR_{F̄}(T)`, stated in integers as `2 SR_F(T) ≤ d SR_{F̄}(T)`, for `d ≥ 2` (at `d = 1`
the inequality fails for every nonzero vector, so the premise is guarded by `2 ≤ d`). Derksen proves
this over every perfect field, in particular over every finite field. -/
def H_Derksen_descent (F : Type*) [Field F] (d : ℕ) : Prop :=
  2 ≤ d → ∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J),
    2 * sliceRank T ≤ d * sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T)

/-- **Named premise** (geometric rank; [KMZ23, Theorem 4.1], `main.tex` lines 86, 89). A function
`GR` on order-`d` tensors over `F` with the two properties of the geometric rank
`GR(T) = codim Z_T` used in Theorem 1.2: `GR(T) ≥ 1` for `T ≠ 0` (as `Z_T` is then a proper
subvariety), and `GR(T) ≤ SR_{F̄}(T)`. The geometric rank itself is not formalized; every theorem
below that takes `G : GeomRankD F d` holds for every such function. Only `d ≥ 1` is meaningful (for
`d = 0` no such function exists); every use below has `d ≥ 3`. -/
structure GeomRankD (F : Type*) [Field F] (d : ℕ) where
  /-- The rank function (intended: the geometric rank `GR(T)` of `[KMZ23]`). -/
  GR : ∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)], TensorD F J → ℕ
  /-- `GR(T) ≥ 1` for every nonzero `T`. -/
  one_le_GR : ∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    (T : TensorD F J), T ≠ 0 → 1 ≤ GR T
  /-- `GR(T) ≤ SR_{F̄}(T)` ([KMZ23, Theorem 4.1]). -/
  GR_le_sliceRank : ∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
    (T : TensorD F J), GR T ≤ sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T)

/-- **Named premise** (Baily–Lampert; [BL25, Theorem 2.5(2)], `main.tex` lines 89, 315): over the
finite field `F`, `AR_F(T) ≤ (d - 1) GR(T)` for every order-`d` tensor `T` and every contracted
mode. -/
def H_BailyLampert (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (G : GeomRankD F d) : Prop :=
  ∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (r0 : Fin d)
    (T : TensorD F J), analyticRank r0 T ≤ ((d : ℝ) - 1) * (G.GR T : ℝ)

end Premises

section Helpers

variable {d : ℕ} {J : Fin d → Type*} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)]
variable {F : Type*} [Field F]

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
/-- The zero tensor has slice rank `0`. -/
lemma sliceRank_zero : sliceRank (0 : TensorD F J) = 0 := by
  have h : HasSliceDecomp (0 : TensorD F J) 0 :=
    ⟨fun _ => 0, fun _ l => Fin.elim0 l, fun _ l => Fin.elim0 l, by simp,
      fun _ l => Fin.elim0 l, fun i => by simp⟩
  exact Nat.le_zero.mp (sliceRank_le_of_decomp h)

/-- A tensor of slice rank `0` is zero. -/
lemma eq_zero_of_sliceRank_eq_zero [NeZero d] {T : TensorD F J} (h : sliceRank T = 0) : T = 0 := by
  obtain ⟨k, v, W, hk, -, hT⟩ := hasSliceDecomp_sliceRank T
  rw [h] at hk
  funext i
  rw [hT i]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hkr : k r = 0 := (Finset.sum_eq_zero_iff.mp hk) r (Finset.mem_univ r)
  exact Finset.sum_eq_zero fun l _ => absurd l.2 (by omega)

/-- A nonzero tensor has positive slice rank. -/
lemma sliceRank_pos [NeZero d] {T : TensorD F J} (hT : T ≠ 0) : 0 < sliceRank T :=
  Nat.pos_of_ne_zero fun h => hT (eq_zero_of_sliceRank_eq_zero h)

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
/-- Base change along a field embedding preserves nonvanishing. -/
lemma baseChange_ne_zero {E : Type*} [Field E] (φ : F →+* E) {T : TensorD F J} (hT : T ≠ 0) :
    baseChange φ T ≠ 0 := by
  intro h
  apply hT
  funext i
  have hi := congrFun h i
  simp only [baseChange, Pi.zero_apply, map_eq_zero] at hi
  exact hi

omit [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] in
/-- A tensor with positive slice rank is nonzero. -/
lemma ne_zero_of_sliceRank_pos {T : TensorD F J} (h : 0 < sliceRank T) : T ≠ 0 := by
  rintro rfl
  rw [sliceRank_zero] at h
  exact lt_irrefl 0 h

end Helpers

section LogBounds

/-- `log C_{d,n} ≤ 3 d² n`, so `log_q C_{d,n} = O_d(n)` (`main.tex` line 315). -/
lemma log_Cdn_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    Real.log (Cdn d n : ℝ) ≤ 3 * (d : ℝ) ^ 2 * n := by
  have hsub : (d - 2) * n + 1 ≤ d * n := by
    have h2 : (d - 2) * n + 2 * n = d * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd]
    omega
  have hC : Cdn d n ≤ (2 * n + 1) ^ d * d ^ (d * n) := by
    unfold Cdn
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      ((Nat.pow_le_pow_left (Nat.div_le_self d 2) _).trans (Nat.pow_le_pow_right (by omega) hsub))
  have hCpos : (0 : ℝ) < (Cdn d n : ℝ) := by exact_mod_cast one_le_Cdn hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hCr : (Cdn d n : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) ^ d * (d : ℝ) ^ (d * n) := by
    exact_mod_cast hC
  have h1 := Real.log_le_log hCpos hCr
  rw [Real.log_mul (pow_ne_zero _ (by positivity)) (pow_ne_zero _ hdpos.ne'), Real.log_pow,
    Real.log_pow] at h1
  have h2 : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) by positivity)
    push_cast at this ⊢
    linarith
  have h3 : Real.log (d : ℝ) ≤ d := by
    have := Real.log_le_sub_one_of_pos hdpos
    linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  push_cast at h1
  have e1 : (d : ℝ) * Real.log (2 * n + 1) ≤ d * (2 * n) := by
    have := mul_le_mul_of_nonneg_left h2 hdpos.le
    push_cast at this
    exact this
  have e2 : ((d : ℝ) * n) * Real.log d ≤ ((d : ℝ) * n) * d :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e3 : 0 ≤ (d : ℝ) * n * (d - 1) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- `log q ≥ 1/2` for every finite field of size `q ≥ 2`. -/
lemma half_le_log_card (F : Type*) [Field F] [Fintype F] :
    (1 / 2 : ℝ) ≤ Real.log (Fintype.card F : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < (Fintype.card F : ℝ) by linarith)
  have hinv : (Fintype.card F : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hq2
  linarith

end LogBounds

section ARGeneral

variable {E L : Type*} [Field E] [Fintype E] [DecidableEq E] [Field L] [Fintype L] [DecidableEq L]
  [Algebra E L]

/-- `(eq:ord-d-AR)` for the coefficient tensor `T_{n,d;L,τ}` over `E`, for any finite field
extension `L / E` of degree `dn` (`|L| = |E|^{dn}`) and any `τ ∈ Gal(L / E)`:
`AR_E(T_{n,d;L,τ}) ≥ dn(dn + 1) - log C_{d,n} / log |E|` (`main.tex` line 305). -/
theorem simplexD_AR_ge {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) (τ : L ≃ₐ[E] L)
    (bL : Module.Basis (Fin (d * n)) E L) (hcardL : Fintype.card L = Fintype.card E ^ (d * n)) :
    ((d * n * (d * n + 1) : ℕ) : ℝ) - Real.log (Cdn d n : ℝ) / Real.log (Fintype.card E : ℝ) ≤
      analyticRank ⟨d - 1, by omega⟩ (simplexD d n (by omega) τ bL) := by
  have hZle := prop_order_d_count_tensor (E := E) (L := L) hd hn τ bL
  have hZpos := zeroSet_card_pos (by omega : 2 ≤ d) (⟨d - 1, by omega⟩ : Fin d)
    (simplexD d n (by omega) τ bL)
  set R := odRin (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩ with hR
  set Z := (zeroSet ⟨d - 1, by omega⟩ (simplexD d n (by omega) τ bL)).card with hZ
  have hcardsub := card_subtype_ne_last (⟨d - 1, by omega⟩ : Fin d)
  have hN : (∑ s : {s : Fin d // s ≠ ⟨d - 1, by omega⟩}, Fintype.card
      (ArcIdx (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) (fun _ : Fin d => 2 * n)
        (d * n) s.1)) = d * n * (d * n + 1) + ((d - 2) * n - 1 + R) * (d * n) := by
    have h1 : ∀ s : {s : Fin d // s ≠ ⟨d - 1, by omega⟩}, Fintype.card
        (ArcIdx (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) (fun _ : Fin d => 2 * n)
          (d * n) s.1) = (2 * n + Fintype.card {μ : FamMon (fun _ : Fin d => 2 * n) (d * n)
            ⟨d - 1, by omega⟩ // fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩ μ s.1 = 0})
            * (d * n) := fun s => by
      simp only [ArcIdx, Coord, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
        Finset.card_univ, Fintype.card_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun s _ => h1 s, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, hcardsub, smul_eq_mul]
    have hkey := order_d_exponent_identity (R := R) hd hn
    rw [show ∑ s : {s : Fin d // s ≠ ⟨d - 1, by omega⟩}, Fintype.card {μ : FamMon
        (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩ //
          fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩ μ s.1 = 0} = R from rfl]
    rw [hkey]
    ring
  have hq2 : (2 : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := E)
  have hlogE_pos : 0 < Real.log (Fintype.card E : ℝ) := Real.log_pos (by linarith)
  have hlogL : Real.log (Fintype.card L : ℝ) = ((d * n : ℕ) : ℝ) * Real.log (Fintype.card E : ℝ) := by
    rw [hcardL, Nat.cast_pow, Real.log_pow]
  have hC1 : (1 : ℝ) ≤ (Cdn d n : ℝ) := by exact_mod_cast one_le_Cdn (by omega : 2 ≤ d)
  have hLpos : (0 : ℝ) < (Fintype.card L : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZr : (Z : ℝ) ≤ (Cdn d n : ℝ) * (Fintype.card L : ℝ) ^ ((d - 2) * n - 1 + R) := by
    exact_mod_cast hZle
  have hlogZ : Real.log (Z : ℝ) ≤ Real.log (Cdn d n : ℝ) +
      (((d - 2) * n - 1 + R : ℕ) : ℝ) * Real.log (Fintype.card L : ℝ) := by
    have h := Real.log_le_log (by exact_mod_cast hZpos) hZr
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h
    exact h
  unfold analyticRank
  rw [hN]
  push_cast
  rw [hlogL] at hlogZ
  have hdiv : Real.log (Z : ℝ) / Real.log (Fintype.card E : ℝ) ≤
      Real.log (Cdn d n : ℝ) / Real.log (Fintype.card E : ℝ) +
        (((d - 2) * n - 1 + R : ℕ) : ℝ) * ((d * n : ℕ) : ℝ) := by
    rw [div_le_iff₀ hlogE_pos, add_mul, div_mul_cancel₀ _ hlogE_pos.ne']
    nlinarith
  push_cast at hdiv ⊢
  linarith

end ARGeneral

section Theorem12

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- **Theorem 1.2(2)**, `(eq:ord-d-AR)` at `m = 1` (`main.tex` line 315): over `F_q` itself,
`AR_{F_q}(T_{n,d}) ≥ dn(dn + 1) - log C_{d,n} / log q`, with no named premises. -/
theorem simplexDFF_AR_ge_base (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    ((d * n * (d * n + 1) : ℕ) : ℝ) - Real.log (Cdn d n : ℝ) / Real.log (Fintype.card F : ℝ) ≤
      analyticRank ⟨d - 1, by omega⟩ (simplexDFF F p d n hd hn) := by
  have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
  let L := FiniteField.Extension F p (d * n)
  let : Fintype L := Fintype.ofFinite L
  let : DecidableEq L := Classical.decEq L
  have hcardL : Fintype.card L = Fintype.card F ^ (d * n) := by
    rw [Fintype.card_eq_nat_card (α := L), FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  exact simplexD_AR_ge hd hn (FiniteField.Extension.frob F p (d * n)) (extBasis F p (d * n)) hcardL

omit [DecidableEq F] in
/-- `T_{n,d} ≠ 0`. -/
theorem simplexDFF_ne_zero (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) : simplexDFF F p d n hd hn ≠ 0 := by
  apply ne_zero_of_sliceRank_pos
  rw [simplexDFF_sliceRank_exact]
  have := dn_ge_three hd hn
  exact Nat.mul_pos (by omega) (by omega)

omit [DecidableEq F] in
/-- `SR_{F̄_q}(T_{n,d}) ≥ 1`. -/
theorem simplexDFF_sliceRank_algClosed_pos (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    0 < sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexDFF F p d n hd hn)) := by
  have : NeZero d := ⟨by omega⟩
  exact sliceRank_pos (baseChange_ne_zero _ (simplexDFF_ne_zero F p d n hd hn))

omit [DecidableEq F] in
/-- **Theorem 1.2(1)** over `F_q`, lower bound (`main.tex` lines 141, 313), for `K = F_{q^{dn}}` and `σ` the
`q`-Frobenius (general `(K, σ, basis)`: `simplexGen_sliceRank_algClosed_ge`): assuming Derksen's descent
inequality, `2n(dn + 1) ≤ SR_{F̄_q}(T_{n,d})`. -/
theorem simplexDFF_sliceRank_algClosed_ge (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n)
    (hDer : H_Derksen_descent F d) :
    2 * n * (d * n + 1) ≤
      sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexDFF F p d n hd hn)) := by
  have h := hDer (by omega) (simplexDFF F p d n hd hn)
  rw [simplexDFF_sliceRank_exact] at h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < d by omega)
  calc d * (2 * n * (d * n + 1)) = 2 * (d * n * (d * n + 1)) := by ring
    _ ≤ _ := h

/-- Elementary bound behind `c_d = d/2`: if `0 < s ≤ dn(2n + 1)` and `n > d/ε`, then
`dn(dn + 1) / s > d/2 - ε`. -/
lemma ratio_SR_gt {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hnε : (d : ℝ) < ε * n) {s : ℝ} (hs : 0 < s) (hsY : s ≤ ((d * n * (2 * n + 1) : ℕ) : ℝ)) :
    (d : ℝ) / 2 - ε < ((d * n * (d * n + 1) : ℕ) : ℝ) / s := by
  rw [lt_div_iff₀ hs]
  push_cast at hsY ⊢
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : (0 : ℝ) < (d : ℝ) * n * ((d : ℝ) * n + 1) := by positivity
  by_cases hc : (d : ℝ) / 2 - ε ≤ 0
  · linarith [mul_le_mul_of_nonneg_right hc hs.le]
  · push Not at hc
    have h1 : ((d : ℝ) / 2 - ε) * s ≤ ((d : ℝ) / 2 - ε) * ((d : ℝ) * n * (2 * n + 1)) :=
      mul_le_mul_of_nonneg_left hsY hc.le
    have h2 : ((d : ℝ) / 2 - ε) * ((d : ℝ) * n * (2 * n + 1)) < (d : ℝ) * n * ((d : ℝ) * n + 1) := by
      have hdn : (0 : ℝ) < (d : ℝ) * n := by positivity
      have h3 : (d : ℝ) / 2 - ε * (2 * n + 1) < 1 := by linarith
      linarith [mul_pos hdn (sub_pos.mpr h3)]
    linarith

omit [DecidableEq F] in
/-- **Theorem 1.2(1)**, the family `T_{n,d}` approaches `d/2` (`main.tex` lines 141–146, 313), with no
named premises: for every `ε > 0`, `SR_{F_q}(T_{n,d}) / SR_{F̄_q}(T_{n,d}) > d/2 - ε` for all large `n`
(the proof uses `SR_{F_q} = dn(dn + 1)` and `SR_{F̄_q} ≤ dn(2n + 1)`). -/
theorem simplexDFF_SR_ratio (d : ℕ) (hd : 3 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N ≤ n →
      (d : ℝ) / 2 - ε < (sliceRank (simplexDFF F p d n hd hn) : ℝ) /
        (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexDFF F p d n hd hn)) : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) / ε)
  refine ⟨N, fun n hn hNn => ?_⟩
  rw [simplexDFF_sliceRank_exact]
  have hpos := simplexDFF_sliceRank_algClosed_pos F p d n hd hn
  have hle := simplexDFF_sliceRank_algClosed_le F p d n hd hn
  have hnε : (d : ℝ) < ε * n := by
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hNn
    have h2 := (div_lt_iff₀ hε).mp hN
    linarith [mul_le_mul_of_nonneg_left h1 hε.le]
  exact ratio_SR_gt hd hn hε hnε (by exact_mod_cast hpos) (by exact_mod_cast hle)

omit [Fintype F] [DecidableEq F] in
/-- **Theorem 1.2(1)**, `c_d(F_q) ≤ d/2` (`main.tex` lines 143–146, 313), assuming Derksen's descent
inequality: `SR_F(T) / SR_{F̄}(T) ≤ d/2` for every nonzero order-`d` tensor `T` over `F`. -/
theorem cd_upper (d : ℕ) (hd : 2 ≤ d) (hDer : H_Derksen_descent F d)
    {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J)
    (hT : T ≠ 0) :
    (sliceRank T : ℝ) / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) ≤
      (d : ℝ) / 2 := by
  have : NeZero d := ⟨by omega⟩
  have hpos := sliceRank_pos (baseChange_ne_zero (algebraMap F (AlgebraicClosure F)) hT)
  have hposr : (0 : ℝ) < (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) := by
    exact_mod_cast hpos
  rw [div_le_iff₀ hposr]
  have h := hDer hd T
  have hr : (2 : ℝ) * (sliceRank T : ℝ) ≤
      (d : ℝ) * (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) := by
    exact_mod_cast h
  linarith

omit [Fintype F] [DecidableEq F] in
/-- `SR_F(T) / SR_{F̄}(T) ≥ 1` for every nonzero tensor `T`. -/
lemma one_le_sliceRank_ratio {d : ℕ} [NeZero d] {J : Fin d → Type} [∀ r, Fintype (J r)]
    [∀ r, DecidableEq (J r)] (T : TensorD F J) (hT : T ≠ 0) :
    (1 : ℝ) ≤ (sliceRank T : ℝ) / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) := by
  have hpos := sliceRank_pos (baseChange_ne_zero (algebraMap F (AlgebraicClosure F)) hT)
  have hposr : (0 : ℝ) < (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) := by
    exact_mod_cast hpos
  rw [one_le_div hposr]
  exact_mod_cast sliceRank_baseChange_le _ T

omit [DecidableEq F] in
/-- **Theorem 1.2(1)**, `c_d(F_q) ≥ d/2` for every `d ≥ 2` (`main.tex` lines 143–146, 313), with no
named premises: for every `ε > 0` there is a nonzero order-`d` tensor `T` over `F` with
`SR_F(T) / SR_{F̄}(T) > d/2 - ε` (for `d ≥ 3` the tensor `T_{n,d}` with `n` large; for `d = 2` any
nonzero tensor, as `SR_{F̄} ≤ SR_F`). -/
theorem cd_lower (d : ℕ) (hd : 2 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r)) (_ : ∀ r, DecidableEq (J r))
      (T : TensorD F J), T ≠ 0 ∧
        (d : ℝ) / 2 - ε <
          (sliceRank T : ℝ) / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) := by
  intro ε hε
  rcases Nat.lt_or_ge d 3 with h2 | h3
  · -- `d = 2`: the `1 × 1` tensor with entry `1`
    have hd2 : d = 2 := by omega
    have : NeZero d := ⟨by omega⟩
    have hT : (fun _ => (1 : F) : TensorD F (fun _ : Fin d => Fin 1)) ≠ 0 := fun h =>
      one_ne_zero (congrFun h (fun _ => 0))
    have hdr : (d : ℝ) = 2 := by exact_mod_cast hd2
    refine ⟨fun _ => Fin 1, fun _ => inferInstance, fun _ => inferInstance, _, hT,
      lt_of_lt_of_le ?_ (one_le_sliceRank_ratio F _ hT)⟩
    rw [hdr]
    linarith
  · have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
    obtain ⟨N, hN⟩ := simplexDFF_SR_ratio F (ringChar F) d h3 ε hε
    exact ⟨_, fun _ => inferInstance, fun _ => inferInstance,
      simplexDFF F (ringChar F) d (N + 1) h3 (by omega),
      simplexDFF_ne_zero F (ringChar F) d (N + 1) h3 (by omega), hN (N + 1) (by omega) (by omega)⟩

omit [DecidableEq F] in
/-- **Theorem 1.2(1)**: `c_d(F_q) = d/2` for every `d ≥ 2` (`main.tex` lines 143–146, 313), assuming
Derksen's descent inequality. The supremum `c_d(F_q) = sup_{T ≠ 0} SR_{F_q}(T) / SR_{F̄_q}(T)` over
order-`d` tensors is stated as its two defining properties. -/
theorem cd_eq_half (d : ℕ) (hd : 2 ≤ d) (hDer : H_Derksen_descent F d) :
    (∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J), T ≠ 0 →
      (sliceRank T : ℝ) / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) ≤
        (d : ℝ) / 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r)) (_ : ∀ r, DecidableEq (J r))
      (T : TensorD F J), T ≠ 0 ∧
        (d : ℝ) / 2 - ε <
          (sliceRank T : ℝ) / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ)) :=
  ⟨fun T hT => cd_upper F d hd hDer T hT, cd_lower F d hd⟩

/-- Elementary bound behind `sup AR / SR_{F̄} = d/2`: if `n ≥ 6`, `ε n > 7d`, `0 < s ≤ dn(2n + 1)` and
`A ≥ dn(dn + 1) - log C_{d,n} / log q`, then `A / s > d/2 - ε`. -/
lemma ratio_AR_gt {d n : ℕ} (hd : 3 ≤ d) (hn6 : 6 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hnε : 7 * (d : ℝ) < ε * n) {lq : ℝ} (hlq : 1 / 2 ≤ lq) {A s : ℝ}
    (hA : ((d * n * (d * n + 1) : ℕ) : ℝ) - Real.log (Cdn d n : ℝ) / lq ≤ A)
    (hs : 0 < s) (hsY : s ≤ ((d * n * (2 * n + 1) : ℕ) : ℝ)) :
    (d : ℝ) / 2 - ε < A / s := by
  have hlqpos : 0 < lq := by linarith
  have hC := log_Cdn_le (by omega : 2 ≤ d) (by omega : 1 ≤ n)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn6r : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hdn : (0 : ℝ) < (d : ℝ) * n := by positivity
  -- `log C_{d,n} / log q ≤ 6 d² n`
  have hl : Real.log (Cdn d n : ℝ) / lq ≤ 6 * (d : ℝ) ^ 2 * n := by
    rw [div_le_iff₀ hlqpos]
    have : 0 ≤ (d : ℝ) ^ 2 * n := by positivity
    linarith [mul_nonneg this (sub_nonneg.mpr hlq)]
  push_cast at hA hsY
  set X := (d : ℝ) * n * ((d : ℝ) * n + 1) - Real.log (Cdn d n : ℝ) / lq with hXdef
  have hXA : X ≤ A := hA
  have hX0 : 0 < X := by
    have h1 : (d : ℝ) * n * ((d : ℝ) * n + 1) - 6 * (d : ℝ) ^ 2 * n =
        (d : ℝ) * n * ((d : ℝ) * n + 1 - 6 * d) := by ring
    have h2 : 0 < (d : ℝ) * n + 1 - 6 * d := by
      linarith [mul_le_mul_of_nonneg_left hn6r hdpos.le]
    have h3 := mul_pos hdn h2
    linarith
  have hXY : ((d : ℝ) / 2 - ε) * ((d : ℝ) * n * (2 * n + 1)) < X := by
    have h1 : X - ((d : ℝ) / 2 - ε) * ((d : ℝ) * n * (2 * n + 1)) ≥
        (d : ℝ) * n * (2 * ε * n - 13 / 2 * d) := by
      have hε' : 0 ≤ ε * ((d : ℝ) * n) := by positivity
      linarith
    have h2 : 0 < (d : ℝ) * n * (2 * ε * n - 13 / 2 * d) := mul_pos hdn (by linarith)
    linarith
  rw [lt_div_iff₀ hs]
  by_cases hc : (d : ℝ) / 2 - ε ≤ 0
  · linarith [mul_le_mul_of_nonneg_right hc hs.le]
  · push Not at hc
    have h1 : ((d : ℝ) / 2 - ε) * s ≤ ((d : ℝ) / 2 - ε) * ((d : ℝ) * n * (2 * n + 1)) :=
      mul_le_mul_of_nonneg_left hsY hc.le
    linarith

/-- The core estimate for `AR_{F_q}(T_{n,d})`: for every `ε > 0` there is `N` such that for `n ≥ N`
and every `0 < s ≤ dn(2n + 1)`, `AR_{F_q}(T_{n,d}) / s > d/2 - ε` (no named premises). -/
theorem simplexDFF_AR_div_gt (d : ℕ) (hd : 3 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N ≤ n → ∀ s : ℝ, 0 < s →
      s ≤ ((d * n * (2 * n + 1) : ℕ) : ℝ) →
        (d : ℝ) / 2 - ε < analyticRank ⟨d - 1, by omega⟩ (simplexDFF F p d n hd hn) / s := by
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (7 * (d : ℝ) / ε)
  refine ⟨N0 + 6, fun n hn hNn s hs hsY => ?_⟩
  have hnε : 7 * (d : ℝ) < ε * n := by
    have h1 : (N0 : ℝ) + 6 ≤ n := by exact_mod_cast hNn
    have h2 := (div_lt_iff₀ hε).mp hN0
    linarith [mul_le_mul_of_nonneg_left h1 hε.le]
  exact ratio_AR_gt hd (by omega) hε hnε (half_le_log_card F)
    (simplexDFF_AR_ge_base F p d n hd hn) hs hsY

/-- **Theorem 1.2(2)**, the family `T_{n,d}` approaches `d/2` in `AR_{F_q} / SR_{F̄_q}`
(`main.tex` lines 160, 315), with no named premises. -/
theorem simplexDFF_AR_ratio (d : ℕ) (hd : 3 ≤ d) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n), N ≤ n →
      (d : ℝ) / 2 - ε < analyticRank ⟨d - 1, by omega⟩ (simplexDFF F p d n hd hn) /
        (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexDFF F p d n hd hn)) : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := simplexDFF_AR_div_gt F p d hd ε hε
  refine ⟨N, fun n hn hNn => hN n hn hNn _ ?_ ?_⟩
  · exact_mod_cast simplexDFF_sliceRank_algClosed_pos F p d n hd hn
  · exact_mod_cast simplexDFF_sliceRank_algClosed_le F p d n hd hn

/-- `AR_F(T) / SR_{F̄}(T) ≤ d/2` for every nonzero order-`d` tensor (`d ≥ 2`) and every contracted
mode `r0`, from Lovett's inequality (proved) and Derksen's descent inequality (named premise)
(`main.tex` line 315). -/
theorem ar_upper (d : ℕ) (hd : 2 ≤ d) (hDer : H_Derksen_descent F d)
    {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (r0 : Fin d)
    (T : TensorD F J) (hT : T ≠ 0) :
    analyticRank r0 T / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) ≤
      (d : ℝ) / 2 := by
  have : NeZero d := ⟨by omega⟩
  have hpos := sliceRank_pos (baseChange_ne_zero (algebraMap F (AlgebraicClosure F)) hT)
  have hposr : (0 : ℝ) < (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) := by
    exact_mod_cast hpos
  calc analyticRank r0 T / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ)
      ≤ (sliceRank T : ℝ) / (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) :=
        div_le_div_of_nonneg_right (analyticRank_le_sliceRank hd r0 T) hposr.le
    _ ≤ (d : ℝ) / 2 := cd_upper F d hd hDer T hT

/-- **Theorem 1.2(2)**: `sup_{T ≠ 0} AR_{F_q}(T) / SR_{F̄_q}(T) = d/2` for `d ≥ 3` (`main.tex` lines 160,
315), assuming Derksen's descent inequality; the supremum is stated as its two defining properties
(analytic rank contracting the last mode). -/
theorem sup_AR_SR_eq_half (d : ℕ) (hd : 3 ≤ d) (hDer : H_Derksen_descent F d) :
    (∀ {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (T : TensorD F J), T ≠ 0 →
      analyticRank ⟨d - 1, by omega⟩ T /
        (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ) ≤ (d : ℝ) / 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r)) (_ : ∀ r, DecidableEq (J r))
      (T : TensorD F J), T ≠ 0 ∧
        (d : ℝ) / 2 - ε < analyticRank ⟨d - 1, by omega⟩ T /
          (sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) T) : ℝ)) := by
  refine ⟨fun T hT => ar_upper F d (by omega) hDer _ T hT, fun ε hε => ?_⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨N, hN⟩ := simplexDFF_AR_ratio F (ringChar F) d hd ε hε
  exact ⟨_, fun _ => inferInstance, fun _ => inferInstance,
    simplexDFF F (ringChar F) d (N + 1) hd (by omega),
    simplexDFF_ne_zero F (ringChar F) d (N + 1) hd (by omega), hN (N + 1) (by omega) (by omega)⟩

omit [DecidableEq F] in
/-- **Theorem 1.2(2)** (`main.tex` line 149): `1 ≤ GR(T_{n,d}) ≤ dn(2n + 1)`, for every rank function
`G` with the cited properties of geometric rank. -/
theorem simplexDFF_GR_bounds (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) (G : GeomRankD F d) :
    1 ≤ G.GR (simplexDFF F p d n hd hn) ∧ G.GR (simplexDFF F p d n hd hn) ≤ d * n * (2 * n + 1) :=
  ⟨G.one_le_GR _ (simplexDFF_ne_zero F p d n hd hn),
    (G.GR_le_sliceRank _).trans (simplexDFF_sliceRank_algClosed_le F p d n hd hn)⟩

omit [DecidableEq F] in
/-- **Theorem 1.2(2)**, the oscillation amplitude (`main.tex` lines 155–158, 315):
`(dn(dn + 1) - GR(T_{n,d})) / GR(T_{n,d}) ≥ (d - 2)n / (2n + 1)`, for every rank function `G` with the
cited properties of geometric rank. Here `dn(dn + 1) = limsup_m AR_{F_{q^m}}(T_{n,d})` is proved
(`simplexDFF_AR_le`, `simplexDFF_AR_limsup`); the identification `liminf_m AR_{F_{q^m}}(T) = GR(T)`
(Lang–Weil, `main.tex` line 315) is cited and **not** formalized. -/
theorem simplexDFF_amplitude (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) (G : GeomRankD F d) :
    (((d : ℝ) - 2) * n) / (2 * n + 1) ≤
      (((d * n * (d * n + 1) : ℕ) : ℝ) - (G.GR (simplexDFF F p d n hd hn) : ℝ)) /
        (G.GR (simplexDFF F p d n hd hn) : ℝ) := by
  obtain ⟨h1, h2⟩ := simplexDFF_GR_bounds F p d n hd hn G
  set g := G.GR (simplexDFF F p d n hd hn) with hg
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast h1
  have hgY : (g : ℝ) ≤ ((d * n * (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast h2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdr : (3 : ℝ) ≤ d := by exact_mod_cast hd
  push_cast at hgY ⊢
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have hk : (0 : ℝ) ≤ (d : ℝ) * n + 1 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hgY hk
  linarith

/-- **Theorem 1.2(2)**, `C_d(q) ≥ d/2` (`main.tex` lines 160, 315): for every `ε > 0` there is a
nonzero order-`d` tensor `T` over `F_q` with `AR_{F_q}(T) / GR(T) > d/2 - ε`, for every rank function
`G` with the cited properties of geometric rank (here `T = T_{n,d}` with `n` large). -/
theorem Cdq_lower (d : ℕ) (hd : 3 ≤ d) (G : GeomRankD F d) :
    ∀ ε : ℝ, 0 < ε → ∃ (J : Fin d → Type) (_ : ∀ r, Fintype (J r)) (_ : ∀ r, DecidableEq (J r))
      (T : TensorD F J), T ≠ 0 ∧
        (d : ℝ) / 2 - ε < analyticRank ⟨d - 1, by omega⟩ T / (G.GR T : ℝ) := by
  intro ε hε
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  obtain ⟨N, hN⟩ := simplexDFF_AR_div_gt F (ringChar F) d hd ε hε
  obtain ⟨h1, h2⟩ := simplexDFF_GR_bounds F (ringChar F) d (N + 1) hd (by omega) G
  exact ⟨_, fun _ => inferInstance, fun _ => inferInstance,
    simplexDFF F (ringChar F) d (N + 1) hd (by omega),
    simplexDFF_ne_zero F (ringChar F) d (N + 1) hd (by omega),
    hN (N + 1) (by omega) (by omega) _ (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1)
      (by exact_mod_cast h2)⟩

/-- **Theorem 1.2(2)**, `C_d(q) ≤ d - 1` (`main.tex` lines 160, 315): this is exactly the cited
Baily–Lampert bound `H_BailyLampert`, divided by `GR(T) ≥ 1`. -/
theorem Cdq_upper (d : ℕ) (G : GeomRankD F d) (hBL : H_BailyLampert F d G)
    {J : Fin d → Type} [∀ r, Fintype (J r)] [∀ r, DecidableEq (J r)] (r0 : Fin d)
    (T : TensorD F J) (hT : T ≠ 0) :
    analyticRank r0 T / (G.GR T : ℝ) ≤ (d : ℝ) - 1 := by
  have hg : (0 : ℝ) < (G.GR T : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (G.one_le_GR T hT)
  rw [div_le_iff₀ hg]
  exact hBL r0 T

end Theorem12

end TensorRanksII
