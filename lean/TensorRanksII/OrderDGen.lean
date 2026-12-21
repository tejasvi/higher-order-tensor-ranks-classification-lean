/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Theorem12

/-!
# Theorem 1.2(1) over `F_q` for every cyclic `(K / F_q, σ)` and every basis (`main.tex` lines 139–142)

Theorem 1.2(1) is stated for every cyclic Galois extension `K / F` of degree `dn` with a generator
`σ`. Over a finite field `F = F_q` every degree-`dn` extension `K` is isomorphic to `F_{q^{dn}}`,
and every `σ ∈ Gal(K / F_q)` is a power of the `q`-Frobenius. This file removes the restriction of
`TensorRanksII.OrderDFF` to `σ = Frobenius` and the basis `extBasis`.

* `simplexD_transport`: `T_{n,d}` built from `(K, σ, bK)` equals `T_{n,d}` built from
  `(K', φσφ⁻¹, φ ∘ bK)` for every `F`-algebra isomorphism `φ : K ≃ K'`.
* `simplexExt_baseChange`, `simplexExt_AR_coprime`: for `K = F_{q^{dn}}`, every `σ ∈ Gal(K / F_q)`
  and every basis, `(T_{n,d})_{F_{q^m}} = T_{n,d;L,τ}` and
  `AR_{F_{q^m}}(T_{n,d}) ≥ dn(dn + 1) - log C_{d,n} / (m log q)` for `gcd(m, dn) = 1`.
* `simplexGen_sliceRank_exact`: **Theorem 1.2(1)**, `SR_{F_q}(T_{n,d}) = dn(dn + 1)` for every
  degree-`dn` extension `K / F_q`, every `σ ∈ Gal(K / F_q)` and every `F_q`-basis of `K` (no named
  premises; `σ` need not be a generator for this equality).
* `simplexGen_AR_coprime`: `(eq:ord-d-AR)` in the same generality.
* `simplexGen_sliceRank_algClosed_le`: **Lemma 2.1(1)**, slice-rank part: `SR_{F̄_q}(T_{n,d}) ≤ dn(2n + 1)`
  when `σ` generates `Gal(K / F_q)` (no named premises).
* `simplexGen_sliceRank_algClosed_ge`: `2n(dn + 1) ≤ SR_{F̄_q}(T_{n,d})`, assuming Derksen's descent
  inequality `H_Derksen_descent`.
-/

open scoped BigOperators

namespace TensorRanksII

section Transport

variable {F : Type*} [Field F]

/-- Transport of `T_{n,d}` along an `F`-algebra isomorphism `φ : K ≃ K'`. -/
theorem simplexD_transport {K K' : Type*} [Field K] [Algebra F K] [Field K'] [Algebra F K']
    (d n : ℕ) (hd : 1 ≤ d) (φ : K ≃ₐ[F] K') (σ : K ≃ₐ[F] K) (bK : Module.Basis (Fin (d * n)) F K) :
    simplexD d n hd σ bK = simplexD d n hd (AlgEquiv.autCongr φ σ) (bK.map φ.toLinearEquiv) := by
  have hconj : ∀ (ψ : K ≃ₐ[F] K) (a : K), (AlgEquiv.autCongr φ ψ) (φ a) = φ (ψ a) := by
    intro ψ a
    show φ (ψ (φ.symm (φ a))) = φ (ψ a)
    rw [φ.symm_apply_apply]
  have h := arcTensor_baseChange (E := F) (L := K')
    (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩) (fun _ => 2 * n) σ
    (AlgEquiv.autCongr φ σ) (φ : K →+* K')
    (fun k a => by
      rw [← map_zpow (AlgEquiv.autCongr φ) σ k]
      exact hconj (σ ^ k) a)
    (fun a => by
      rw [Algebra.algebraMap_self_apply]
      exact Algebra.trace_eq_of_algEquiv φ a)
    bK (bK.map φ.toLinearEquiv) (fun t => by simp)
  have hid : ∀ T : TensorD F (fun r : Fin d => ArcIdx (fidx (fun _ : Fin d => 2 * n) (d * n)
      ⟨d - 1, by omega⟩) (fun _ : Fin d => 2 * n) (d * n) r), baseChange (algebraMap F F) T = T :=
    fun T => funext fun i => Algebra.algebraMap_self_apply (T i)
  rw [hid] at h
  exact h

end Transport

section General

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [DecidableEq F] in
/-- `(T_{n,d})_{F_{q^m}} = T_{n,d;L,τ}` for `gcd(m, dn) = 1`, for `K = F_{q^{dn}}`, every
`σ ∈ Gal(K / F_q)` and every `F_q`-basis `bK` of `K` (`main.tex` line 305). -/
theorem simplexExt_baseChange (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) [NeZero (d * n)] (m : ℕ)
    [NeZero m] (hcop : Nat.Coprime m (d * n))
    (σ : FiniteField.Extension F p (d * n) ≃ₐ[F] FiniteField.Extension F p (d * n))
    (bK : Module.Basis (Fin (d * n)) F (FiniteField.Extension F p (d * n))) :
    let E := FiniteField.Extension F p m
    have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    let L := FiniteField.Extension E p (d * n)
    ∃ (τ : L ≃ₐ[E] L) (bL : Module.Basis (Fin (d * n)) E L),
      baseChange (algebraMap F E) (simplexD d n (by omega) σ bK) = simplexD d n (by omega) τ bL := by
  obtain ⟨ι, τ, bL, h1, h2, h3⟩ :=
    coprime_setup F p (d * n) m (by have := dn_ge_three hd hn; omega) hcop bK
  obtain ⟨e, -, he⟩ := FiniteField.Extension.exists_frob_pow_eq F p (d * n) σ
  subst he
  refine ⟨τ ^ e, bL, arcTensor_baseChange _ _ _ (τ ^ e) ι ?_ h2 _ bL h3⟩
  intro k a
  rw [← zpow_natCast τ e, ← zpow_mul, ← zpow_natCast (FiniteField.Extension.frob F p (d * n)) e,
    ← zpow_mul]
  exact h1 _ a

omit [DecidableEq F] in
/-- `(eq:ord-d-AR)` for `K = F_{q^{dn}}`, every `σ ∈ Gal(K / F_q)` and every basis: for `gcd(m, dn) = 1`,
`AR_{F_{q^m}}(T_{n,d}) ≥ dn(dn + 1) - log C_{d,n} / (m log q)` (`main.tex` lines 149–151, 305). -/
theorem simplexExt_AR_coprime (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) [NeZero (d * n)] (m : ℕ)
    [NeZero m] (hcop : Nat.Coprime m (d * n))
    (σ : FiniteField.Extension F p (d * n) ≃ₐ[F] FiniteField.Extension F p (d * n))
    (bK : Module.Basis (Fin (d * n)) F (FiniteField.Extension F p (d * n)))
    [Fintype (FiniteField.Extension F p m)] [DecidableEq (FiniteField.Extension F p m)] :
    ((d * n * (d * n + 1) : ℕ) : ℝ) -
        Real.log (Cdn d n : ℝ) / ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ≤
      analyticRank ⟨d - 1, by omega⟩
        (baseChange (algebraMap F (FiniteField.Extension F p m)) (simplexD d n (by omega) σ bK)) := by
  let E := FiniteField.Extension F p m
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let L := FiniteField.Extension E p (d * n)
  let : Fintype L := Fintype.ofFinite L
  let : DecidableEq L := Classical.decEq L
  obtain ⟨τ, bL, hbc⟩ := simplexExt_baseChange F p d n hd hn m hcop σ bK
  rw [hbc]
  have hcardE : Fintype.card E = Fintype.card F ^ m := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hcardL : Fintype.card L = Fintype.card E ^ (d * n) := by
    rw [Fintype.card_eq_nat_card (α := L), FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have h := simplexD_AR_ge (E := E) (L := L) hd hn τ bL hcardL
  have hlogE : Real.log (Fintype.card E : ℝ) = (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [hcardE, Nat.cast_pow, Real.log_pow]
  rw [hlogE] at h
  exact h

omit [DecidableEq F] in
/-- `SR_{F_q}(T_{n,d}) = dn(dn + 1)` for `K = F_{q^{dn}}`, every `σ ∈ Gal(K / F_q)` and every basis. -/
theorem simplexExt_sliceRank_exact (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) [NeZero (d * n)]
    (σ : FiniteField.Extension F p (d * n) ≃ₐ[F] FiniteField.Extension F p (d * n))
    (bK : Module.Basis (Fin (d * n)) F (FiniteField.Extension F p (d * n))) :
    sliceRank (simplexD d n (by omega) σ bK) = d * n * (d * n + 1) := by
  classical
  have hdn := dn_ge_three hd hn
  refine le_antisymm (simplexD_sliceRank_le (by omega) hn _ _) ?_
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by exact_mod_cast hq2)
  obtain ⟨t, ht⟩ := exists_nat_gt (Real.log (Cdn d n : ℝ) / Real.log (Fintype.card F : ℝ))
  have hcop : Nat.Coprime (d * n * t + 1) (d * n) := by
    have h1 : Nat.Coprime (1 + t * (d * n)) (d * n) :=
      (Nat.coprime_add_mul_right_left 1 (d * n) t).mpr (Nat.coprime_one_left _)
    rwa [show 1 + t * (d * n) = d * n * t + 1 by ring] at h1
  have : NeZero (d * n * t + 1) := ⟨by omega⟩
  let E := FiniteField.Extension F p (d * n * t + 1)
  let : Fintype E := Fintype.ofFinite E
  let : DecidableEq E := Classical.decEq E
  have hAR := simplexExt_AR_coprime F p d n hd hn (d * n * t + 1) hcop σ bK
  have : NeZero d := ⟨by omega⟩
  have hSRbc : sliceRank (baseChange (algebraMap F E) (simplexD d n (by omega) σ bK)) ≤
      sliceRank (simplexD d n (by omega) σ bK) := sliceRank_baseChange_le _ _
  have hLov := analyticRank_le_sliceRank (by omega : 2 ≤ d) ⟨d - 1, by omega⟩
    (baseChange (algebraMap F E) (simplexD d n (by omega) σ bK))
  have htm : (t : ℝ) ≤ ((d * n * t + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ_of_le (Nat.le_mul_of_pos_left t (by omega))
  have hmpos : (0 : ℝ) < ((d * n * t + 1 : ℕ) : ℝ) := by positivity
  have herr : Real.log (Cdn d n : ℝ) /
      (((d * n * t + 1 : ℕ) : ℝ) * Real.log (Fintype.card F : ℝ)) < 1 := by
    rw [div_lt_one (mul_pos hmpos hlogq)]
    have := (div_lt_iff₀ hlogq).mp (lt_of_lt_of_le ht htm)
    linarith
  have hbc_r : (sliceRank (baseChange (algebraMap F E) (simplexD d n (by omega) σ bK)) : ℝ) ≤
      (sliceRank (simplexD d n (by omega) σ bK) : ℝ) := by exact_mod_cast hSRbc
  have hlt : ((d * n * (d * n + 1) : ℕ) : ℝ) <
      (sliceRank (simplexD d n (by omega) σ bK) : ℝ) + 1 := by
    linarith
  have hlt' : d * n * (d * n + 1) < sliceRank (simplexD d n (by omega) σ bK) + 1 := by
    exact_mod_cast hlt
  omega

omit [DecidableEq F] in
/-- **Theorem 1.2(1)** over `F_q` in full generality (`main.tex` lines 139–142, 305–313): for every
field extension `K / F_q` of degree `dn`, every `σ ∈ Gal(K / F_q)` and every `F_q`-basis `bK` of `K`,
`SR_{F_q}(T_{n,d}) = dn(dn + 1)`, with no named premises. -/
theorem simplexGen_sliceRank_exact {K : Type*} [Field K] [Algebra F K] (d n : ℕ) (hd : 3 ≤ d)
    (hn : 1 ≤ n) (hdim : Module.finrank F K = d * n) (σ : K ≃ₐ[F] K)
    (bK : Module.Basis (Fin (d * n)) F K) :
    sliceRank (simplexD d n (by omega) σ bK) = d * n * (d * n + 1) := by
  have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  rw [simplexD_transport d n (by omega)
    (FiniteField.algEquivExtension F (ringChar F) (d * n) K hdim) σ bK]
  exact simplexExt_sliceRank_exact F (ringChar F) d n hd hn _ _

omit [DecidableEq F] in
/-- **Theorem 1.2(2)**, `(eq:ord-d-AR)`, in full generality: for every field extension `K / F_q` of
degree `dn`, every `σ ∈ Gal(K / F_q)`, every basis and every `m ≥ 1` with `gcd(m, dn) = 1`,
`AR_{F_{q^m}}(T_{n,d}) ≥ dn(dn + 1) - log C_{d,n} / (m log q)`, with no named premises. -/
theorem simplexGen_AR_coprime {K : Type*} [Field K] [Algebra F K] (d n : ℕ) (hd : 3 ≤ d)
    (hn : 1 ≤ n) (hdim : Module.finrank F K = d * n) (σ : K ≃ₐ[F] K)
    (bK : Module.Basis (Fin (d * n)) F K) (m : ℕ) [NeZero m] (hcop : Nat.Coprime m (d * n))
    [Fintype (FiniteField.Extension F p m)] [DecidableEq (FiniteField.Extension F p m)] :
    ((d * n * (d * n + 1) : ℕ) : ℝ) -
        Real.log (Cdn d n : ℝ) / ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ≤
      analyticRank ⟨d - 1, by omega⟩
        (baseChange (algebraMap F (FiniteField.Extension F p m)) (simplexD d n (by omega) σ bK)) := by
  have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
  rw [simplexD_transport d n (by omega) (FiniteField.algEquivExtension F p (d * n) K hdim) σ bK]
  exact simplexExt_AR_coprime F p d n hd hn m hcop _ _

omit [DecidableEq F] in
/-- **Lemma 2.1(1)**, slice-rank part, over `F̄_q` in full generality (`main.tex` line 262): for every
field extension `K / F_q` of degree `dn`, every generator `σ` of `Gal(K / F_q)` and every basis,
`SR_{F̄_q}(T_{n,d}) ≤ dn(2n + 1)`, with no named premises. -/
theorem simplexGen_sliceRank_algClosed_le {K : Type*} [Field K] [Algebra F K] (d n : ℕ)
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hdim : Module.finrank F K = d * n) (σ : K ≃ₐ[F] K)
    (hσ : ∀ g : K ≃ₐ[F] K, ∃ i : Fin (d * n), g = σ ^ i.val)
    (bK : Module.Basis (Fin (d * n)) F K) :
    sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexD d n (by omega) σ bK)) ≤
      d * n * (2 * n + 1) := by
  have hdn := dn_ge_three hd hn
  have : NeZero d := ⟨by omega⟩
  have : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have : Finite K := Module.finite_of_finite F
  exact simplexD_baseChange_sliceRank_le (by omega) hdim σ hσ IsAlgClosed.lift bK

omit [DecidableEq F] in
/-- **Theorem 1.2(1)**, lower bound over `F̄_q` in full generality (`main.tex` lines 141, 313):
assuming Derksen's descent inequality, `2n(dn + 1) ≤ SR_{F̄_q}(T_{n,d})` for every degree-`dn`
extension `K / F_q`, every `σ ∈ Gal(K / F_q)` and every basis. -/
theorem simplexGen_sliceRank_algClosed_ge {K : Type*} [Field K] [Algebra F K] (d n : ℕ)
    (hd : 3 ≤ d) (hn : 1 ≤ n) (hdim : Module.finrank F K = d * n) (σ : K ≃ₐ[F] K)
    (bK : Module.Basis (Fin (d * n)) F K) (hDer : H_Derksen_descent F d) :
    2 * n * (d * n + 1) ≤
      sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexD d n (by omega) σ bK)) := by
  have h := hDer (by omega) (simplexD d n (by omega) σ bK)
  rw [simplexGen_sliceRank_exact F d n hd hn hdim σ bK] at h
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < d by omega)
  calc d * (2 * n * (d * n + 1)) = 2 * (d * n * (d * n + 1)) := by ring
    _ ≤ _ := h

end General

end TensorRanksII
