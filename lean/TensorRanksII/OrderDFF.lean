/-
Copyright (c) 2026 Tejasvi Singh Tomar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TensorRanksII.Prop22
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Theorem 1.2 over finite fields (`main.tex` lines 137–160, 304–315)

For a finite field `F = F_q`, `d ≥ 3` and `n ≥ 1`, let `K = F_{q^{dn}}`, `σ(a) = a^q`, and let
`T_{n,d} = simplexDFF F p d n` be the order-`d` cyclic-arc simplex tensor over `F`.

* `coprime_setup`, `simplexDFF_baseChange`: for every `m ≥ 1` with `gcd(m, dn) = 1`,
  `(T_{n,d})_{F_{q^m}} = T_{n,d;L,τ}` with `L = F_{q^{dnm}}` and some `τ ∈ Gal(L / F_{q^m})`
  (`main.tex` line 305).
* `simplexDFF_AR_coprime`: **Theorem 1.2(2)**, `AR_{F_{q^m}}(T_{n,d}) ≥ dn(dn + 1) - log C_{d,n} / (m log q)`
  for every `m ≥ 1` coprime to `dn` (`(eq:ord-d-AR)`), with no named premises.
* `simplexDFF_sliceRank_exact`: **Theorem 1.2(1)**, `SR_{F_q}(T_{n,d}) = dn(dn + 1)`, with no named
  premises (Lovett's inequality is proved in `TensorRanksII.Defs`).
* `simplexDFF_AR_le`, `simplexDFF_AR_limsup`: `AR_{F_{q^m}}(T_{n,d}) ≤ dn(dn + 1)` for every `m ≥ 1`,
  and `AR_{F_{q^m}}(T_{n,d}) → dn(dn + 1)` along `gcd(m, dn) = 1`
  (so `limsup_m AR_{F_{q^m}}(T_{n,d}) = dn(dn + 1)`).
* `simplexDFF_sliceRank_algClosed_le`: **Lemma 2.1(1)** over `F̄_q`, `SR_{F̄_q}(T_{n,d}) ≤ dn(2n + 1)`.
-/

open scoped BigOperators

namespace TensorRanksII

section Coprime

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Canonical `F`-basis of `F_{q^{L0}}`. -/
noncomputable def extBasis (L0 : ℕ) [NeZero L0] :
    Module.Basis (Fin L0) F (FiniteField.Extension F p L0) :=
  Module.finBasisOfFinrankEq F _ (FiniteField.finrank_extension F p L0)

private lemma exists_coprime_mul_eq_one_add {m d : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime m d) :
    ∃ r t : ℕ, m * r = 1 + t * d ∧ Nat.Coprime r d := by
  have : NeZero d := ⟨by omega⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime m hcop
  let r : ℕ := (u⁻¹ : (ZMod d)ˣ).val.val
  have hmr_mod : (m * r : ℕ) ≡ 1 [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hm_u : (m : ZMod d) = (u : ZMod d) := rfl
    have hr_u : (r : ZMod d) = ((u⁻¹ : (ZMod d)ˣ) : ZMod d) := ZMod.natCast_zmod_val _
    rw [hm_u, hr_u]
    exact Units.mul_inv u
  have hmod1 : (m * r) % d = 1 := by
    rw [Nat.ModEq] at hmr_mod
    rw [hmr_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv : m * r = 1 + (m * r / d) * d := by
    have := Nat.div_add_mod (m * r) d
    rw [hmod1] at this
    linarith
  have hrcop : Nat.Coprime r d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd r d ∣ m * r := dvd_mul_of_dvd_right (Nat.gcd_dvd_left r d) m
    have hg2 : Nat.gcd r d ∣ (m * r / d) * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r d) _
    have hg3 : Nat.gcd r d ∣ 1 := by
      have : (m * r) - (m * r / d) * d = 1 := by omega
      rw [← this]
      exact Nat.dvd_sub hg1 hg2
    exact Nat.dvd_one.mp hg3
  exact ⟨r, m * r / d, hdiv, hrcop⟩

omit [DecidableEq F] in
/-- **Coprime finite-field base change** (`main.tex` line 305): for `gcd(m, L0) = 1`, with
`K = F_{q^{L0}}`, `E = F_{q^m}` and `L = F_{(q^m)^{L0}}`, and for every `F`-basis `bK` of `K`, there
are a ring map `ι : K → L`, an element `τ ∈ Gal(L / E)` and an `E`-basis `bL` of `L` such that
`ι ∘ σ^k = τ^k ∘ ι` for the `q`-Frobenius `σ`, `Tr_{L/E} ∘ ι = Tr_{K/F}` and `bL = ι ∘ bK`. -/
theorem coprime_setup (L0 m : ℕ) (hL0 : 2 ≤ L0) [NeZero L0] [NeZero m] (hcop : Nat.Coprime m L0)
    (bK : Module.Basis (Fin L0) F (FiniteField.Extension F p L0)) :
    let K := FiniteField.Extension F p L0
    let E := FiniteField.Extension F p m
    have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    let L := FiniteField.Extension E p L0
    ∃ (ι : K →+* L) (τ : L ≃ₐ[E] L) (bL : Module.Basis (Fin L0) E L),
      (∀ (k : ℤ) (a : K), (τ ^ k) (ι a) = ι ((FiniteField.Extension.frob F p L0 ^ k) a)) ∧
      (∀ a : K, Algebra.trace E L (ι a) = algebraMap F E (Algebra.trace F K a)) ∧
      (∀ t, bL t = ι (bK t)) := by
  let K := FiniteField.Extension F p L0
  let E := FiniteField.Extension F p m
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let L := FiniteField.Extension E p L0
  let : Fintype K := Fintype.ofFinite K
  let : Fintype E := Fintype.ofFinite E
  let : Fintype L := Fintype.ofFinite L
  let : Algebra F L := ((algebraMap E L).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F E := Module.Finite.of_finite
  have : FiniteDimensional E L := Module.Finite.of_finite
  have : FiniteDimensional F L := Module.Finite.of_finite
  -- Obtain F-algebra embedding ι : K →ₐ[F] L via finrank divisibility
  have hdvd : Module.finrank F K ∣ Module.finrank F L := by
    rw [← Module.finrank_mul_finrank F E L, FiniteField.finrank_extension F p L0,
      FiniteField.finrank_extension F p m, FiniteField.finrank_extension E p L0]
    exact dvd_mul_left L0 m
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := F) (K := K) (L := L) hdvd
  -- Construct τ = frob_E^r ∈ Gal(L / E) with m * r = 1 + t * L0
  obtain ⟨r, t, hmr, hrcop⟩ := exists_coprime_mul_eq_one_add (m := m) (d := L0) hL0 hcop
  let σ : K ≃ₐ[F] K := FiniteField.Extension.frob F p L0
  let φE : L ≃ₐ[E] L := FiniteField.Extension.frob E p L0
  let τ : L ≃ₐ[E] L := φE ^ r
  -- Key property 1: τ (ι a) = ι (σ a) for all a : K
  have hpow_K : ∀ (a : K) (s : ℕ), a ^ (Nat.card F ^ (1 + s * L0)) = a ^ Nat.card F := by
    intro a s
    induction s with
    | zero => simp
    | succ s ih =>
      have hcardK : Fintype.card K = Nat.card F ^ L0 := by
        rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension]
      have haK : a ^ (Nat.card F ^ L0) = a := by
        rw [← hcardK]; exact FiniteField.pow_card a
      have hexp : 1 + (s + 1) * L0 = (1 + s * L0) + L0 := by ring
      rw [hexp, pow_add, pow_mul, ih]
      calc (a ^ Nat.card F) ^ (Nat.card F ^ L0)
          = a ^ (Nat.card F * Nat.card F ^ L0) := (pow_mul a _ _).symm
        _ = a ^ (Nat.card F ^ L0 * Nat.card F) := by congr 1; exact mul_comm _ _
        _ = (a ^ (Nat.card F ^ L0)) ^ Nat.card F := pow_mul a _ _
        _ = a ^ Nat.card F := by rw [haK]
  have hτ_ι : ∀ a : K, τ (ι a) = ι (σ a) := fun a => by
    change (φE ^ r) (ι a) = ι (σ a)
    rw [FiniteField.Extension.frob_iterate_apply, FiniteField.natCard_extension, ← pow_mul, hmr,
      ← map_pow, hpow_K a t]
    rw [FiniteField.Extension.frob_apply, map_pow]
  have hτ_zpow_ι : ∀ (k : ℤ) (a : K), (τ ^ k) (ι a) = ι ((σ ^ k) a) := by
    have hnat : ∀ (k : ℕ) (a : K), (τ ^ k) (ι a) = ι ((σ ^ k) a) := by
      intro k
      induction k with
      | zero => intro a; simp
      | succ k ih =>
        intro a
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hτ_ι]
    intro k a
    cases k with
    | ofNat k => exact hnat k a
    | negSucc k =>
      simp only [zpow_negSucc]
      have h1 : (τ ^ (k + 1)) (ι (((σ ^ (k + 1))⁻¹) a)) = ι a := by
        rw [hnat (k + 1)]
        congr 1
        rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
      have h2 := congrArg (fun x => ((τ ^ (k + 1))⁻¹) x) h1
      have hL : ((τ ^ (k + 1))⁻¹) ((τ ^ (k + 1)) (ι (((σ ^ (k + 1))⁻¹) a))) =
          ι (((σ ^ (k + 1))⁻¹) a) := by
        rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
      rw [hL] at h2
      exact h2.symm
  -- Key property 2: Algebra.trace E L (ι a) = algebraMap F E (Algebra.trace F K a)
  have hcard_galE : Fintype.card (L ≃ₐ[E] L) = L0 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank E L,
      FiniteField.finrank_extension E p L0]
  have hcard_galF : Fintype.card (K ≃ₐ[F] K) = L0 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F K,
      FiniteField.finrank_extension F p L0]
  have hbij_F : Function.Bijective (fun j : Fin L0 => σ ^ j.val) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun g => ?_, by rw [Fintype.card_fin, hcard_galF]⟩
    obtain ⟨j, hj, hgj⟩ := FiniteField.Extension.exists_frob_pow_eq F p L0 g
    exact ⟨⟨j, hj⟩, hgj⟩
  have hφE_pow : φE ^ L0 = 1 := by
    ext x
    rw [FiniteField.Extension.frob_iterate_apply]
    have hcardL : Fintype.card L = Nat.card E ^ L0 := by
      rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension]
    rw [← hcardL]
    exact FiniteField.pow_card x
  have hbij_E : Function.Bijective (fun j : Fin L0 => τ ^ j.val) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun g => ?_, by rw [Fintype.card_fin, hcard_galE]⟩
    obtain ⟨i, hi, hgi⟩ := FiniteField.Extension.exists_frob_pow_eq E p L0 g
    -- Choose j = (m * i) % L0: then r * j ≡ r * m * i ≡ i (mod L0)
    let j : Fin L0 := ⟨(m * i) % L0, Nat.mod_lt _ (by omega)⟩
    refine ⟨j, ?_⟩
    have hmod : (r * j.val) % L0 = i := by
      have h1 : r * j.val ≡ r * (m * i) [MOD L0] :=
        Nat.ModEq.mul_left r (Nat.mod_modEq (m * i) L0)
      have h2 : r * (m * i) = (m * r) * i := by ring
      rw [h2, hmr] at h1
      have h3 : (1 + t * L0) * i ≡ 1 * i [MOD L0] := by
        have : (1 + t * L0) * i = i + (t * i) * L0 := by ring
        rw [this, one_mul, Nat.ModEq, Nat.add_mul_mod_self_right]
      have h4 := h1.trans h3
      rw [one_mul, Nat.ModEq, Nat.mod_eq_of_lt hi] at h4
      exact h4
    have hpow_eq : τ ^ j.val = φE ^ i := by
      change (φE ^ r) ^ j.val = φE ^ i
      rw [← pow_mul]
      have hdiv : r * j.val = i + L0 * (r * j.val / L0) := by
        have := Nat.div_add_mod (r * j.val) L0; omega
      calc φE ^ (r * j.val)
          = φE ^ (i + L0 * (r * j.val / L0)) := congrArg (φE ^ ·) hdiv
        _ = φE ^ i * (φE ^ L0) ^ (r * j.val / L0) := by rw [pow_add, pow_mul]
        _ = φE ^ i := by rw [hφE_pow, one_pow, mul_one]
    exact hpow_eq.trans hgi
  have htrace_ι : ∀ a : K, Algebra.trace E L (ι a) = algebraMap F E (Algebra.trace F K a) := fun a => by
    apply (algebraMap E L).injective
    rw [_root_.trace_eq_sum_automorphisms (K := E) (L := L) (ι a)]
    rw [← Fintype.sum_bijective (fun j : Fin L0 => τ ^ j.val) hbij_E
      (fun j => (τ ^ j.val) (ι a)) (fun g => g (ι a)) (fun _ => rfl)]
    have hsum_eq : ∑ j : Fin L0, (τ ^ j.val) (ι a) = ι (∑ j : Fin L0, (σ ^ j.val) a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa [zpow_natCast] using hτ_zpow_ι (j.val : ℤ) a
    rw [hsum_eq]
    rw [Fintype.sum_bijective (fun j : Fin L0 => σ ^ j.val) hbij_F
      (fun j => (σ ^ j.val) a) (fun g => g a) (fun _ => rfl)]
    rw [← _root_.trace_eq_sum_automorphisms (K := F) (L := K) a, ι.commutes]
    exact IsScalarTower.algebraMap_apply F E L (Algebra.trace F K a)
  -- Key property 3: ι ∘ b_ff is an E-basis of L via nondegeneracy of the trace matrix
  let bF := bK
  have hli : LinearIndependent E (fun i : Fin L0 => ι (bF i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
    have : Algebra.IsSeparable F K := inferInstance
    let M : Matrix (Fin L0) (Fin L0) F := (Algebra.traceForm F K).toMatrix bF
    have hM_det : M.det ≠ 0 := det_traceForm_ne_zero bF
    let ME : Matrix (Fin L0) (Fin L0) E := (algebraMap F E).mapMatrix M
    have hME_det : ME.det ≠ 0 := by
      rw [← RingHom.map_det]
      exact map_ne_zero_iff _ (algebraMap F E).injective |>.mpr hM_det
    have hmul0 : ME.mulVec c = 0 := by
      ext j
      have h0 : Algebra.trace E L ((∑ i : Fin L0, c i • ι (bF i)) * ι (bF j)) = 0 := by
        rw [hc, zero_mul, map_zero]
      rw [Finset.sum_mul, map_sum] at h0
      change (∑ i : Fin L0, ME j i * c i) = 0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ME, M, RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [Algebra.traceForm_toMatrix, smul_mul_assoc, map_smul, smul_eq_mul, ← map_mul ι (bF i) (bF j),
        htrace_ι, mul_comm (bF j) (bF i), mul_comm]
    have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hME_det hmul0
    intro i; exact congrFun hc0 i
  let bE : Module.Basis (Fin L0) E L :=
    basisOfLinearIndependentOfCardEqFinrank hli
      (by rw [Fintype.card_fin, FiniteField.finrank_extension E p L0])
  have hbE_apply : ∀ i : Fin L0, bE i = ι (bF i) := fun i => by
    simp [bE]
  exact ⟨ι.toRingHom, τ, bE, hτ_zpow_ι, htrace_ι, hbE_apply⟩

end Coprime

section Theorem12

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]
variable (p : ℕ) [Fact p.Prime] [CharP F p]

lemma dn_ge_three {d n : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) : 3 ≤ d * n :=
  le_trans hd (Nat.le_mul_of_pos_right d hn)

/-- The order-`d` cyclic-arc simplex tensor `T_{n,d}` over `F = F_q`, built from
`K = F_{q^{dn}}` and `σ(a) = a^q` (`main.tex` line 305). -/
noncomputable def simplexDFF (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    TensorD F (fun r : Fin d => ArcIdx (fidx (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩)
      (fun _ : Fin d => 2 * n) (d * n) r) :=
  have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
  simplexD d n (by omega) (FiniteField.Extension.frob F p (d * n)) (extBasis F p (d * n))

omit [DecidableEq F] in
/-- `(T_{n,d})_{F_{q^m}} = T_{n,d;L,τ}` for `gcd(m, dn) = 1` (`main.tex` line 305). -/
theorem simplexDFF_baseChange (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) (m : ℕ) [NeZero m]
    (hcop : Nat.Coprime m (d * n)) :
    have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
    let E := FiniteField.Extension F p m
    have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
    let L := FiniteField.Extension E p (d * n)
    ∃ (τ : L ≃ₐ[E] L) (bL : Module.Basis (Fin (d * n)) E L),
      baseChange (algebraMap F E) (simplexDFF F p d n hd hn) = simplexD d n (by omega) τ bL := by
  have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
  obtain ⟨ι, τ, bL, h1, h2, h3⟩ :=
    coprime_setup F p (d * n) m (by have := dn_ge_three hd hn; omega) hcop (extBasis F p (d * n))
  exact ⟨τ, bL, arcTensor_baseChange _ _ _ τ ι h1 h2 _ bL h3⟩

lemma one_le_Cdn {d n : ℕ} (hd : 2 ≤ d) : 1 ≤ Cdn d n := by
  have h2 : 1 ≤ d / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
  unfold Cdn
  exact Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)))

lemma order_d_exponent_identity {d n R : ℕ} (hd : 3 ≤ d) (hn : 1 ≤ n) :
    (d - 1) * (2 * n) + R = d * n + 1 + ((d - 2) * n - 1 + R) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have h1 : d' + 2 - 1 = d' + 1 := by omega
  have h2 : d' + 2 - 2 = d' := by omega
  rw [h1, h2]
  have hA : 1 ≤ d' * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have e1 : (d' + 1) * (2 * n) = 2 * (d' * n) + 2 * n := by ring
  have e2 : (d' + 2) * n = d' * n + 2 * n := by ring
  rw [e1, e2]
  generalize d' * n = A at hA ⊢
  omega

omit [DecidableEq F] in
/-- **Theorem 1.2(2)**, `(eq:ord-d-AR)` (`main.tex` lines 149–151, 305–308): for every `m ≥ 1` with
`gcd(m, dn) = 1`, `AR_{F_{q^m}}(T_{n,d}) ≥ dn(dn + 1) - log C_{d,n} / (m log q)`. -/
theorem simplexDFF_AR_coprime (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) (m : ℕ) [NeZero m]
    (hcop : Nat.Coprime m (d * n))
    [Fintype (FiniteField.Extension F p m)] [DecidableEq (FiniteField.Extension F p m)] :
    ((d * n * (d * n + 1) : ℕ) : ℝ) -
        Real.log (Cdn d n : ℝ) / ((m : ℝ) * Real.log (Fintype.card F : ℝ)) ≤
      analyticRank ⟨d - 1, by omega⟩
        (baseChange (algebraMap F (FiniteField.Extension F p m)) (simplexDFF F p d n hd hn)) := by
  classical
  have hdn := dn_ge_three hd hn
  have : NeZero (d * n) := ⟨by omega⟩
  let E := FiniteField.Extension F p m
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  let L := FiniteField.Extension E p (d * n)
  let : Fintype L := Fintype.ofFinite L
  let : DecidableEq L := Classical.decEq L
  obtain ⟨τ, bL, hbc⟩ := simplexDFF_baseChange F p d n hd hn m hcop
  rw [hbc]
  have hZle := prop_order_d_count_tensor (E := E) (L := L) hd hn τ bL
  have hZpos := zeroSet_card_pos (by omega : 2 ≤ d) (⟨d - 1, by omega⟩ : Fin d)
    (simplexD d n (by omega) τ bL)
  set R := odRin (fun _ : Fin d => 2 * n) (d * n) ⟨d - 1, by omega⟩ with hR
  set Z := (zeroSet ⟨d - 1, by omega⟩ (simplexD d n (by omega) τ bL)).card with hZ
  have hcardE : Fintype.card E = Fintype.card F ^ m := by
    rw [Fintype.card_eq_nat_card, FiniteField.natCard_extension, Nat.card_eq_fintype_card]
  have hcardL : Fintype.card L = Fintype.card E ^ (d * n) := by
    rw [Fintype.card_eq_nat_card (α := L), FiniteField.natCard_extension, Nat.card_eq_fintype_card]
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
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by linarith)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hlogE : Real.log (Fintype.card E : ℝ) = (m : ℝ) * Real.log (Fintype.card F : ℝ) := by
    rw [hcardE, Nat.cast_pow, Real.log_pow]
  have hlogE_pos : 0 < Real.log (Fintype.card E : ℝ) := by rw [hlogE]; positivity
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
  rw [← hlogE]
  push_cast at hdiv ⊢
  linarith

omit [DecidableEq F] in
/-- **Theorem 1.2(1)** over `F_q` (`main.tex` lines 141, 309–313) for `K = F_{q^{dn}}`, `σ` the
`q`-Frobenius and the basis `extBasis`: `SR_{F_q}(T_{n,d}) = dn(dn + 1)`, with no named premises.
`simplexGen_sliceRank_exact` (module `TensorRanksII.OrderDGen`) extends this to every degree-`dn` extension
`K / F_q`, every `σ ∈ Gal(K / F_q)` and every basis. -/
theorem simplexDFF_sliceRank_exact (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    sliceRank (simplexDFF F p d n hd hn) = d * n * (d * n + 1) := by
  have hdn := dn_ge_three hd hn
  have : NeZero (d * n) := ⟨by omega⟩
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
  have hAR := simplexDFF_AR_coprime F p d n hd hn (d * n * t + 1) hcop
  have : NeZero d := ⟨by omega⟩
  have hSRbc : sliceRank (baseChange (algebraMap F E) (simplexDFF F p d n hd hn)) ≤
      sliceRank (simplexDFF F p d n hd hn) := sliceRank_baseChange_le _ _
  have hLov := analyticRank_le_sliceRank (by omega : 2 ≤ d) ⟨d - 1, by omega⟩
    (baseChange (algebraMap F E) (simplexDFF F p d n hd hn))
  have htm : (t : ℝ) ≤ ((d * n * t + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ_of_le (Nat.le_mul_of_pos_left t (by omega))
  have hmpos : (0 : ℝ) < ((d * n * t + 1 : ℕ) : ℝ) := by positivity
  have herr : Real.log (Cdn d n : ℝ) /
      (((d * n * t + 1 : ℕ) : ℝ) * Real.log (Fintype.card F : ℝ)) < 1 := by
    rw [div_lt_one (mul_pos hmpos hlogq)]
    have := (div_lt_iff₀ hlogq).mp (lt_of_lt_of_le ht htm)
    linarith
  have hbc_r : (sliceRank (baseChange (algebraMap F E) (simplexDFF F p d n hd hn)) : ℝ) ≤
      (sliceRank (simplexDFF F p d n hd hn) : ℝ) := by exact_mod_cast hSRbc
  have hlt : ((d * n * (d * n + 1) : ℕ) : ℝ) < (sliceRank (simplexDFF F p d n hd hn) : ℝ) + 1 := by
    linarith
  have hlt' : d * n * (d * n + 1) < sliceRank (simplexDFF F p d n hd hn) + 1 := by exact_mod_cast hlt
  omega

omit [DecidableEq F] in
/-- `AR_{F_{q^m}}(T_{n,d}) ≤ dn(dn + 1)` for every `m ≥ 1` (`main.tex` line 315). -/
theorem simplexDFF_AR_le (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) (m : ℕ) [NeZero m]
    [Fintype (FiniteField.Extension F p m)] [DecidableEq (FiniteField.Extension F p m)] :
    analyticRank ⟨d - 1, by omega⟩
        (baseChange (algebraMap F (FiniteField.Extension F p m)) (simplexDFF F p d n hd hn)) ≤
      ((d * n * (d * n + 1) : ℕ) : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  calc _ ≤ (sliceRank (baseChange (algebraMap F (FiniteField.Extension F p m))
        (simplexDFF F p d n hd hn)) : ℝ) := analyticRank_le_sliceRank (by omega) _ _
    _ ≤ (sliceRank (simplexDFF F p d n hd hn) : ℝ) := by
        exact_mod_cast sliceRank_baseChange_le _ _
    _ = _ := by rw [simplexDFF_sliceRank_exact]

omit [DecidableEq F] in
/-- **Theorem 1.2(2)**, the limit superior (`main.tex` lines 154, 315): `AR_{F_{q^m}}(T_{n,d})` tends
to `dn(dn + 1)` along `gcd(m, dn) = 1`; together with `simplexDFF_AR_le` this gives
`limsup_m AR_{F_{q^m}}(T_{n,d}) = dn(dn + 1)`. -/
theorem simplexDFF_AR_limsup (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (m : ℕ) [NeZero m]
      [Fintype (FiniteField.Extension F p m)] [DecidableEq (FiniteField.Extension F p m)],
      M ≤ m → Nat.Coprime m (d * n) →
        ((d * n * (d * n + 1) : ℕ) : ℝ) - ε < analyticRank ⟨d - 1, by omega⟩
          (baseChange (algebraMap F (FiniteField.Extension F p m)) (simplexDFF F p d n hd hn)) := by
  intro ε hε
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlogq : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos (by exact_mod_cast hq2)
  have hC : 0 ≤ Real.log (Cdn d n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast one_le_Cdn (by omega : 2 ≤ d))
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log (Cdn d n : ℝ) / (ε * Real.log (Fintype.card F : ℝ)))
  refine ⟨M + 1, fun m _ _ _ hm hcop => ?_⟩
  have hAR := simplexDFF_AR_coprime F p d n hd hn m hcop
  have hmM : (M : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have herr : Real.log (Cdn d n : ℝ) / ((m : ℝ) * Real.log (Fintype.card F : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hmpos hlogq)]
    have h1 := (div_lt_iff₀ (mul_pos hε hlogq)).mp hM
    nlinarith
  linarith

omit [DecidableEq F] in
/-- **Lemma 2.1(1)** over `F̄_q`, slice-rank part (`main.tex` line 262): `SR_{F̄_q}(T_{n,d}) ≤ dn(2n + 1)`
(`K = F_{q^{dn}}`, `σ` the `q`-Frobenius). -/
theorem simplexDFF_sliceRank_algClosed_le (d n : ℕ) (hd : 3 ≤ d) (hn : 1 ≤ n) :
    sliceRank (baseChange (algebraMap F (AlgebraicClosure F)) (simplexDFF F p d n hd hn)) ≤
      d * n * (2 * n + 1) := by
  have : NeZero (d * n) := ⟨by have := dn_ge_three hd hn; omega⟩
  have : NeZero d := ⟨by omega⟩
  refine simplexD_baseChange_sliceRank_le (by omega) (FiniteField.finrank_extension F p (d * n)) _
    ?_ IsAlgClosed.lift _
  intro g
  obtain ⟨i, hi, hgi⟩ := FiniteField.Extension.exists_frob_pow_eq F p (d * n) g
  exact ⟨⟨i, hi⟩, hgi.symm⟩

end Theorem12

end TensorRanksII
